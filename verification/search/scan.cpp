// Search only. All output must be checked separately with exact certificates.
// Build on Linux: c++ -std=c++17 -O3 -march=native scan.cpp -lgmp -pthread -o scan
// Windows/MSVC: cl /std:c++17 /O2 /EHsc scan.cpp  (specify GMP_DLL at run time)
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <mutex>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>
#ifdef _MSC_VER
#define NOMINMAX
#include <windows.h>
// Interface to the 64-bit GMP C DLL shipped with Git for Windows.
struct mpz { int alloc, size; unsigned long long *limbs; };
using mpz_t = mpz[1];
using ul = unsigned long;
HMODULE dll;
#define GMP_FUNS(X) \
  X(void,init,mpz*) X(void,clear,mpz*) \
  X(int,set_str,mpz*,const char*,int) X(char*,get_str,char*,int,const mpz*) \
  X(void,set_ui,mpz*,ul) X(void,set,mpz*,const mpz*) X(int,cmp,const mpz*,const mpz*) \
  X(void,add_ui,mpz*,const mpz*,ul) X(void,mul_ui,mpz*,const mpz*,ul) \
  X(void,addmul_ui,mpz*,const mpz*,ul) X(void,mul,mpz*,const mpz*,const mpz*) \
  X(void,divexact_ui,mpz*,const mpz*,ul) X(ul,fdiv_ui,const mpz*,ul) \
  X(int,probab_prime_p,const mpz*,int)
#define F(ret,n,...) ret (*mpz_##n)(__VA_ARGS__);
GMP_FUNS(F)
#undef F
void load_gmp() {
    const auto name = _wgetenv(L"GMP_DLL");
    if(!name || !(dll=LoadLibraryW(name))) throw std::runtime_error("Set GMP_DLL to a 64-bit GMP DLL path");
    const int* bits = reinterpret_cast<const int*>(GetProcAddress(dll,"__gmp_bits_per_limb"));
    if(!bits || *bits!=64) throw std::runtime_error("GMP ABI");
#define F(ret,n,...) mpz_##n = reinterpret_cast<decltype(mpz_##n)>(GetProcAddress(dll,"__gmpz_" #n)); if(!mpz_##n) throw std::runtime_error("Missing " #n);
    GMP_FUNS(F)
#undef F
}
#else
#include <gmp.h>
void load_gmp() {}
#endif
using namespace std;
using u64=uint64_t;
using u32=uint32_t;
struct Z {
    mpz_t v;
    Z(){mpz_init(v);}
    ~Z(){mpz_clear(v);}
    Z(const Z&)=delete;
    Z& operator=(const Z&)=delete;
    void parse(const string&s){if(s.size()>160 || mpz_set_str(v,s.c_str(),10)) throw runtime_error("integer");}
    string str()const{char buf[480];return mpz_get_str(buf,10,v);}
};
struct Rule {u32 p, residue;};
u32 inv(u32 a,u32 p) {
    u32 r=1;
    for(u32 e=p-2;e;e>>=1) {
        if(e&1)r=u64(r)*a%p;
        a=u64(a)*a%p;
    }
    return r;
}
constexpr u32 B=1u<<18;
constexpr unsigned MAXK=48;
struct Small { u32 count, f[8]; };
struct Scan {
    Z A,D;
    vector<u32> bases,order;
    vector<Rule> exclude;
    vector<vector<Rule>> options;
    u64 begin, end;
    atomic<u64> next{0},done{0},survived{0},tested{0};
    atomic<bool> finished{false};
    mutex lock;
    unsigned best=0;
    chrono::steady_clock::time_point start=chrono::steady_clock::now();
    double elapsed(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
    void init(const string& row, u64 from, u64 to, unsigned cap) {
        stringstream in(row); string a,d;
        in>>a>>d; A.parse(a);D.parse(d);
        for(unsigned m;in>>m;)bases.push_back(m);
        if(bases.size()<2||bases.size()>MAXK || from>=to || to>UINT64_MAX/2)throw runtime_error("range");
        order.resize(bases.size()); iota(order.begin(),order.end(),0);
        stable_sort(order.begin(),order.end(),[&](unsigned i,unsigned j){return bases[i]<bases[j];});
        begin=from; end=to; next=from;
        u32 lim=max(cap,2*bases[order.back()]);
        if(lim>10000000 || bases[order[0]]==0) throw runtime_error("cap");
        vector<bool> composite(lim+1);vector<u32> primes;
        for(u32 p=2;p<=lim;p++)if(!composite[p]){
            primes.push_back(p);
            if(p<=lim/p)for(u32 y=p*p;y<=lim;y+=p)composite[y]=true;
        }
        options.resize(bases.size());
        for(unsigned j:order){
            u32 m=bases[j];
            Z c,l; mpz_add_ui(c.v,A.v,j);
            if(mpz_fdiv_ui(c.v,m)||mpz_fdiv_ui(D.v,m))throw runtime_error("bad progression");
            mpz_divexact_ui(c.v,c.v,m); mpz_divexact_ui(l.v,D.v,m);
            for(u32 p:primes){
                if(p>max(cap,2*m))break;
                u32 r=mpz_fdiv_ui(l.v,p),s=mpz_fdiv_ui(c.v,p);
                if(!r){if(!s)throw runtime_error("fixed divisor");continue;}
                Rule f{p,u32(u64(p-s)*inv(r,p)%p)};
                (p<=2*m?exclude:options[j]).push_back(f);
            }
        }
        sort(exclude.begin(),exclude.end(),[](Rule x,Rule y){return x.p<y.p;});
        cout<<"# progression "<<row<<" from="<<from<<" to="<<to<<" cap="<<cap<<" rules="<<exclude.size()<<endl;
    }
    void work() {
        vector<int16_t> live(B);
        vector<u32> active, keep;
        vector<Small> fs;
        Z n,y,b,tmp,base;
        u64 last=0;
        auto off=[](Rule f,u64 u){u32 r=u%f.p;return f.residue+(f.residue<r?f.p:0)-r;};
        while(!finished.load(memory_order_relaxed)){
            u64 t=next.fetch_add(B);
            if(t>=end)break;
            const u32 len=u32(min(end-t,u64(B)));
            fill_n(live.begin(),len,int16_t(-1));
            for(Rule f:exclude)for(u32 h=off(f,t);h<len;h+=f.p)live[h]=-2;
            active.clear();
            for(u32 i=0;i<len;i++)if(live[i]==-1)active.push_back(i);
            if(active.size()>32767)throw runtime_error("too few restrictions");
            survived+=active.size();
            tmp.parse(to_string(t));mpz_mul(base.v,D.v,tmp.v);mpz_addmul_ui(base.v,A.v,1);
            u64 probes=0;
            unsigned hit=0;
            for(unsigned j:order){
                if(active.empty())break;
                fs.resize(active.size());
                for(unsigned z=0;z<active.size();z++){
                    fs[z].count=0; live[active[z]]=int16_t(z);
                }
                const auto& G=options[j];
                if(active.size()>=5){
                    for(Rule f:G)for(u32 h=off(f,t);h<len;h+=f.p) {
                        int i=live[h];if(i<0)continue;
                        Small& a=fs[i];if(a.count<8)a.f[a.count++]=f.p;
                    }
                }else{
                    for(unsigned z=0;z<active.size();z++){
                        u64 pos=t+active[z];Small& a=fs[z];
                        for(Rule f:G)if(pos%f.p==f.residue && a.count<8)a.f[a.count++]=f.p;
                    }
                }
                keep.clear();probes+=active.size();
                const u32 m=bases[j];
                for(unsigned z=0;z<active.size();z++){
                    u32 h=active[z];live[h]=-2;
                    mpz_add_ui(n.v,base.v,j);mpz_addmul_ui(n.v,D.v,h);
                    mpz_divexact_ui(y.v,n.v,m); mpz_set_ui(b.v,2*m);
                    bool good=true;auto &a=fs[z];
                    for(unsigned i=0;i<a.count;i++){
                        u32 p=a.f[i];mpz_set_ui(tmp.v,p);
                        if(mpz_cmp(tmp.v,b.v)<=0){good=false;break;}
                        mpz_divexact_ui(y.v,y.v,p);
                        mpz_mul_ui(b.v,b.v,p);
                    }
                    if(good && mpz_cmp(y.v,b.v)>0 && mpz_probab_prime_p(y.v,8)>0) keep.push_back(h);
                }
                keep.swap(active);
                if(!active.empty()){
                    ++hit;last=t+active.front();
                }
            }
            tested+=probes;
            u64 total=(done+=len);
            if(hit>=6 || (total>>29)!=((total-len)>>29)) {
                lock_guard<mutex> g(lock);
                if(hit>best){
                    best=hit;
                    cout<<"# best="<<best<<" t="<<last<<" seconds="<<elapsed()<<endl;
                }
                if((total>>29)!=((total-len)>>29))cout<<"# tested="<<total<<" rough="<<survived<<" probes="<<tested<<" best="<<best<<" seconds="<<elapsed()<<endl;
                if(!active.empty() && !finished.exchange(true)){
                    u32 h=active.front();
                    mpz_set(n.v,base.v);mpz_addmul_ui(n.v,D.v,h);
                    cout<<"# FOUND t="<<t+h<<" seconds="<<elapsed()<<endl;
                    cout<<n.str()<<endl;
                    for(unsigned j=0;j<bases.size();++j){
                        u32 m=bases[j];
                        cout<<m;mpz_add_ui(y.v,n.v,j);mpz_divexact_ui(y.v,y.v,m);
                        for(Rule f:options[j])if((t+h)%f.p==f.residue){
                            cout<<" "<<f.p;mpz_divexact_ui(y.v,y.v,f.p);
                        }
                        cout<<" "<<y.str()<<endl;
                    }
                }
            }
        }
    }
};
int main(int argc,char**argv){
    if(argc!=7){cerr<<"scan <progressions.txt> <line:1-based> <start> <end> <sieve-bound> <threads>\n";return 2;}
    load_gmp();
    string row; ifstream f(argv[1]);int line=stoi(argv[2]);
    for(int i=0;i<line;i++)if(!getline(f,row))return 2;
    Scan s; s.init(row,stoull(argv[3]),stoull(argv[4]),stoul(argv[5]));
    vector<thread> workers;
    for(int i=0;i<stoi(argv[6]);i++)workers.emplace_back(&Scan::work,&s);
    for(auto& t:workers)t.join();
    cout<<"# finished count="<<s.done<<" best="<<s.best<<" seconds="<<s.elapsed()<<endl;
    return s.finished?0:1;
}
