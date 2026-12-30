// Search only. All output must be checked separately with exact certificates.
// Build on Linux: c++ -std=c++17 -O3 -march=native scan_tail.cpp -lgmp -pthread -o scan
// Windows/MSVC: cl /std:c++17 /arch:AVX2 /O2 /EHsc scan_tail.cpp  (specify GMP_DLL at run time)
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
  X(void,divexact,mpz*,const mpz*,const mpz*) X(void,divexact_ui,mpz*,const mpz*,ul) X(ul,fdiv_ui,const mpz*,ul) \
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

#include <immintrin.h>
#include <array>
#include <map>
#include <cstdlib>
#ifndef _MSC_VER
#include <climits>
#endif
static unsigned lsb(u64 v) {
#ifdef _MSC_VER
    unsigned long i; _BitScanForward64(&i,v);return i;
#else
    return __builtin_ctzll(v);
#endif
}
static constexpr u32 BL=1u<<17, WORDS=BL/64;
static constexpr u64 EPOCH=1ull<<30;
// Filter sparse survivors individually.  If L=floor((2^64-1)/p)
// then floor(t*L/2^64) is either floor(t/p) or one smaller for 0<=t<2^64.
// Store the residue table twice so either representative gives the same bit.
struct Gate {
    u64 L;u32 p,off;
    bool reject(u64 t, const u64* bits) const {
#ifdef _MSC_VER
        u32 q=u32(__umulh(t,L));
#else
        u32 q=u32((__uint128_t(t)*L)>>64);
#endif
        u32 r=u32(t)-p*q;
        return (bits[off+(r>>6)]>>(r&63))&1;
    }
};
struct Pattern {
    unsigned p;
    vector<u64> masks;
    Pattern(unsigned P,const vector<unsigned>& bad):p(P){
        vector<bool> ok(p,true);
        for(u32 v:bad)ok[v]=false;
        if(p==2)p=1;
        for(u32 i=0;i<p;i++){
            u64 v=0;
            for(int h=0;h<64;h++)v|=u64(ok[(i*64+h)%ok.size()])<<h;
            masks.push_back(v);
        }
    }
    void sieve(u64* bits,u64 t)const {
        u32 pos=u32((t>>6)%p);
        unsigned i=0;
        if(pos!=0){
            for(;pos<p && i<WORDS;pos++)bits[i++]&=masks[pos];
        }
        const u64* data=masks.data();
        for(;i+p<=WORDS;i+=p){
            for(unsigned j=0;j<p;j++)bits[i+j]&=data[j];
        }
        for(u32 j=0;i<WORDS;i++,j++)bits[i]&=data[j];
    }
};
// Each lane tests divisibility of low + origin + j*step by a prime p.
// The entire sum fits in uint32. For odd p with inverse q mod 2^32,
// p | x iff q*x mod 2^32 <= floor((2^32-1)/p).
struct alignas(32) Lanes {
    u32 inv[8], origin[8], step[8], bound[8];
    unsigned mask(__m256i index,__m256i pos) const {
        auto load=[](const u32* x){return _mm256_load_si256((const __m256i*)x);};
        auto v=_mm256_add_epi32(load(origin),_mm256_mullo_epi32(load(step),index));
        v=_mm256_add_epi32(v,_mm256_mullo_epi32(load(inv),pos));
        auto b=load(bound);
        auto hit=_mm256_cmpeq_epi32(v,_mm256_min_epu32(v,b));
        return _mm256_movemask_ps(_mm256_castsi256_ps(hit));
    }
};
struct Packed {u32 p,base,delta;};
struct Prime {
    u32 p,origin,step;
    void init(u32 P,u32 A,u32 D,u64 epoch){
        p=P;step=inv(D,p);
        origin=u32(((epoch%p)+u64(A)*step)%p);
    }
};
struct Context {
    Z A,D;
    vector<u32> ms,order;
    vector<string> original;
    Z large[42],twice[42];bool huge[42]{};
    vector<Pattern> dense;
    vector<Gate> gates;vector<u64> rejectbits;
    vector<Prime> primes;
    vector<Lanes> lanes;
    vector<unsigned> start,finish;
    unsigned core=0,nstages=0,limit=0,best=0;
    u64 begin,end,epoch,stop;
    atomic<u64> next{0},count{0},rough{0},tries{0},late{0},nearby{0};
    atomic<bool> halt{false};
    atomic<unsigned>hits{0};
    mutex guard;
    chrono::steady_clock::time_point born=chrono::steady_clock::now();
    double secs()const{return chrono::duration<double>(chrono::steady_clock::now()-born).count();}
    void setup(const string& row,u64 from,u64 to,u32 cap,u32 want){
        string a,d; stringstream s(row);s>>a>>d;A.parse(a);D.parse(d);
        for(string in;s>>in;){
            auto j=ms.size();if(j>=40)throw runtime_error("too many bases");
            large[j].parse(in);mpz_mul_ui(twice[j].v,large[j].v,2);
            original.push_back(in);
            if(in.size()>6 || stoul(in)>100000){huge[j]=true;ms.push_back(2048);}
            else ms.push_back(stoul(in));
        }
        if(ms.size()<2||ms.size()>40||from>=to||to>UINT64_MAX/2)throw runtime_error("range");
        order.resize(ms.size());iota(order.begin(),order.end(),0);
        stable_sort(order.begin(),order.end(),[&](u32 i,u32 j){if(huge[i]!=huge[j])return huge[i]; return ms[i]<ms[j];});
        begin=from;end=to;epoch=from/EPOCH*EPOCH;limit=want;
        u32 mx=2*(*max_element(ms.begin(),ms.end()));
        if(cap<mx||cap<65536||cap>70000000||EPOCH+u64(cap)*(ms.size()+1)>UINT32_MAX)throw runtime_error("cap");
        vector<bool> composite(cap+1);vector<u32> P;
        for(u32 p=2;p<=cap;p++)if(!composite[p]){
            P.push_back(p);if(p<=cap/p)for(u32 v=p*p;v<=cap;v+=p)composite[v]=true;
        }
        map<u32,vector<u32>> bad;
        for(u32 j:order){
            u32 m=ms[j]; Z c,l;
            mpz_add_ui(c.v,A.v,j);
            if(huge[j]){
                Z tmp;
                mpz_divexact(c.v,c.v,large[j].v);mpz_mul(tmp.v,c.v,large[j].v);
                mpz_add_ui(l.v,A.v,j);if(mpz_cmp(tmp.v,l.v))throw runtime_error("bad large base");
                mpz_divexact(l.v,D.v,large[j].v);mpz_mul(tmp.v,l.v,large[j].v);
                if(mpz_cmp(tmp.v,D.v))throw runtime_error("bad large D");
            }else{
                if(!m||mpz_fdiv_ui(c.v,m)||mpz_fdiv_ui(D.v,m))throw runtime_error("base");
                mpz_divexact_ui(c.v,c.v,m);mpz_divexact_ui(l.v,D.v,m);
            }
            for(auto p:P){
                if(p>mx)break;
                u32 r=mpz_fdiv_ui(l.v,p),h=mpz_fdiv_ui(c.v,p);
                if(!r){if(!h)throw runtime_error("fixed prime factor");continue;}
                if(p<=2*m)bad[p].push_back(u32(u64(p-h)*inv(r,p)%p));
            }
        }
        u32 threshold=607;
        if(auto x=getenv("DENSE_LIMIT"))threshold=u32(stoul(x));
        for(auto &e:bad){
            const auto p=e.first;
            if(p<=threshold)dense.emplace_back(p,e.second);
            else {
                u32 off=u32(rejectbits.size());
                gates.push_back({UINT64_MAX/p,p,off});
                rejectbits.resize(off+(2*p+63)/64,0);
                for(auto r:e.second)for(auto a:{r,r+p})rejectbits[off+a/64]|=u64(1)<<(a&63);
            }
        }
        for(auto p:P){
            u32 r=mpz_fdiv_ui(D.v,p);if(!r)continue;
            if(p==2)throw runtime_error("D must be even");
            Prime q;q.init(p,mpz_fdiv_ui(A.v,p),r,epoch);primes.push_back(q);
        }
        // Pad the last vector with a harmless copy. Disregard all padded lanes.
        u32 real=u32(primes.size());
        lanes.resize((real+7)/8);
        for(u32 i=0;i<lanes.size()*8;i++){
            auto &a=lanes[i/8];u32 j=i%8;
            auto &pr=primes[min(i,real-1)];u32 p=pr.p,x=p;
            for(int k=0;k<5;k++)x*=2-p*x;
            a.inv[j]=x;a.step[j]=x*pr.step;a.origin[j]=x*pr.origin;a.bound[j]=UINT32_MAX/p;
        }
        auto below=[&](u32 p){return unsigned(upper_bound(primes.begin(),primes.end(),p,
            [](u32 a,const Prime& b){return a<b.p;})-primes.begin());};
        core=(below(65536)+7)/8;
        for(u32 m:ms)start.push_back(below(2*m)/8);
        const u32 caps[]={65536,115000,320000,900000,2600000,6000000,12000000,24000000,48000000,70000000};
        for(unsigned i=0;i<ms.size();i++)finish.push_back((below(min(cap,caps[min(i,9u)]))+7)/8);
        cout<<"# "<<row<<" from="<<from<<" to="<<to<<" cap="<<cap<<" ready="<<secs()<<"s"<<endl;
    }
    void advance(){
        epoch+=EPOCH;
        for(unsigned i=0;i<primes.size();i++){
            auto &pr=primes[i];pr.origin=u32((pr.origin+EPOCH)%pr.p);
            auto &a=lanes[i/8];a.origin[i%8]=pr.origin*a.inv[i%8];
        }
    }
    void sift(u64* buf,u64 t,u32 len){
        fill_n(buf,WORDS,~u64(0));
        for(auto &p:dense)p.sieve(buf,t);
        if(t<begin){
            auto v=unsigned(begin-t);
            fill_n(buf,v>>6,u64(0));buf[v>>6]&=~u64(0)<<(v&63);
        }
        if(len&63)buf[len>>6]&=(1ull<<(len&63))-1;
    }
    int check(u64 t,unsigned j,unsigned phase,Z& n,Z& y,Z& b,Z& tmp,vector<u32>* factors=nullptr){
        u32 m=ms[j];
        mpz_add_ui(y.v,n.v,j);
        if(huge[j]){
            mpz_divexact(y.v,y.v,large[j].v);
            return mpz_cmp(y.v,twice[j].v)>0&&mpz_probab_prime_p(y.v,8)>0;
        }
        mpz_divexact_ui(y.v,y.v,m);mpz_set_ui(b.v,2*m);
        auto idx=_mm256_set1_epi32(int(j)),pos=_mm256_set1_epi32(int(t-epoch));
        auto strip=[&](u32 lo,u32 hi){
            int hits=0;
            for(u32 i=lo;i<hi;i++){
                unsigned mask=lanes[i].mask(idx,pos);
                while(mask){
                    u32 u=8*i+lsb(mask);mask&=mask-1;
                    if(u>=primes.size())continue;
                    u32 p=primes[u].p;
                    if(p<=2*m)throw runtime_error("sieve inconsistency");
                    mpz_set_ui(tmp.v,p);
                    if(mpz_cmp(tmp.v,b.v)<=0)return -1;
                    if(mpz_fdiv_ui(y.v,p))throw runtime_error("bad factor");
                    mpz_divexact_ui(y.v,y.v,p);if(!mpz_fdiv_ui(y.v,p))return -1;
                    mpz_mul_ui(b.v,b.v,p);hits++;
                    if(factors)factors->push_back(p);
                }
            }
            return hits;
        };
        if(strip(start[j],core)<0||mpz_cmp(y.v,b.v)<=0)return -1;
        if(mpz_probab_prime_p(y.v,8)>0)return true;
        if(finish[phase]>core){
            int more=strip(core,finish[phase]);
            if(more<0||mpz_cmp(y.v,b.v)<=0)return -1;
            if(more&&mpz_probab_prime_p(y.v,8)>0)return 1;
        }
        // If the remaining composite has two or more factors, its product
        // must exceed b * max(b, sieve_bound)^2. Keep undecided cases.
        u32 l=primes[min(primes.size(),size_t(finish[phase])*8)-1].p;
        mpz_set_ui(tmp.v,l);
        if(mpz_cmp(tmp.v,b.v)<0)mpz_set(tmp.v,b.v);
        mpz_mul(tmp.v,tmp.v,tmp.v);mpz_mul(tmp.v,tmp.v,b.v);
        return mpz_cmp(y.v,tmp.v)>0?0:-1;
    }
    void work(){
        vector<u64> buf(WORDS);
        Z base,n,y,b,tmp;
        unsigned got=0;
        while(!halt.load(memory_order_relaxed)){
            u64 t=next.fetch_add(BL);
            if(t>=stop)break;
            auto len=unsigned(min(stop-t,u64(BL)));
            sift(buf.data(),t,len);
            tmp.parse(to_string(t));mpz_mul(base.v,D.v,tmp.v);mpz_addmul_ui(base.v,A.v,1);
            u64 surv=0,tests=0,after=0;
            for(unsigned h=0;h<((len+63)/64);h++){
                auto w=buf[h];
                while(w){
                    unsigned z=h*64+lsb(w);w&=w-1;
                    bool banned=false;
                    for(auto& g:gates)if(g.reject(t+z,rejectbits.data())){banned=true;break;}
                    if(banned)continue;
                    ++surv;
                    mpz_set(n.v,base.v);mpz_addmul_ui(n.v,D.v,z);
                    unsigned phase=0,misses=0; u64 missed=0;
                    for(;phase<order.size();phase++){
                        ++tests;
                        if(phase>3)++after;
                        auto ok=check(t+z,order[phase],phase,n,y,b,tmp);
                        if(ok!=1){
                            unsigned allow=phase<3?0:(phase<6?1:(phase<8?2:(phase<10?3:(phase<12?4:5))));
                            if(ms.size()==16)allow=phase<2?0:(phase<5?2:(phase<7?3:(phase<10?4:(phase<12?6:(phase<14?7:8)))));
                            if(ms.size()>=17)allow=phase<3?0:(phase<6?3:(phase<9?4:(phase<11?5:(phase<13?7:(phase<15?8:10)))));
                            if(ms.size()>=18 && phase>=16)allow=unsigned(ms.size()-7);
                            if(ok<0 || huge[order[phase]] || misses>=allow)break;
                            ++misses;missed|=1ull<<order[phase];
                        }
                    }
                    if(phase==order.size()){
                        lock_guard<mutex> lock(guard);
                        if(misses){
                            nearby++;
                            cout<<"# NEAR "<<misses<<" t="<<t+z<<" N="<<n.str()<<" bitset="<<missed<<" sec="<<secs()<<endl;
                        }else{
                            best=unsigned(ms.size()); cout<<"# FOUND t="<<t+z<<" seconds="<<secs()<<endl<<n.str()<<endl;
                            for(unsigned j=0;j<ms.size();j++){
                                unsigned s=unsigned(find(order.begin(),order.end(),j)-order.begin());
                                vector<u32> factors;
                                if(check(t+z,j,s,n,y,b,tmp,&factors)!=1)throw runtime_error("not repeatable");
                                cout<<original[j];for(auto p:factors)cout<<" "<<p;
                                cout<<" "<<y.str()<<endl;
                            }
                            if(++hits>=limit){halt=true;return;}
                        }
                    }
                    unsigned run=phase-misses;
                    if(run>got){
                        got=run;
                        lock_guard<mutex> lock(guard);
                        if(run>best){best=run;cout<<"# best="<<best<<" t="<<t+z<<" sec="<<secs()<<endl;}
                    }
                }
            }
            rough+=surv;tries+=tests;late+=after;count+=len;
        }
    }
    void run(unsigned threads){
        while(epoch<end&&!halt){
            next=max(epoch,(begin/BL)*BL);
            stop=min(epoch+EPOCH,end);
            vector<thread> pool;
            for(unsigned i=0;i<threads;i++)pool.emplace_back(&Context::work,this);
            for(auto& th:pool)th.join();
            cout<<"# next="<<min(stop,next.load())<<" count="<<count<<" rough="<<rough<<" tests="<<tries<<" late="<<late
                <<" best="<<best<<" exact="<<hits<<" near="<<nearby<<" sec="<<secs()<<endl;
            if(stop==end||halt)break;
            advance();
        }
    }
};
int main(int argc,char**argv){
    if(argc!=8){cerr<<"scan_tail <file> <row> <begin> <end> <prime-limit> <threads> <max-hits>\n";return 2;}
    load_gmp();
    string row;ifstream f(argv[1]);int line=stoi(argv[2]);
    for(int i=0;i<line;i++)if(!getline(f,row))return 2;
    Context s;
    s.setup(row,stoull(argv[3]),stoull(argv[4]),stoul(argv[5]),stoul(argv[7]));
    s.run(stoul(argv[6]));return 0;
}
