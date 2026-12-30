// Find CRT-compatible sets of jump bases. Negative entries are hypothetical.
// Input via stdin: whitespace-separated positive known and negative new bases.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
#include <functional>
using namespace std;
using ull=uint64_t;
const int K=40;
using row=array<int,K>;
struct Entry {int val; bool extra; ull mask; long double w;};
struct Domain {vector<Entry> choices;int minCost=2;long double cheap=1e100L;};
struct Step {int p;vector<row> prof;vector<int> cost;};
int k,budget,mode,lim;
long long leaves=0,tests=0,found=0;
vector<int> ps,M;
vector<Step> steps;
vector<Domain> dom;
map<int,int> ids;
row where{},val{};
long double best=1e100L;
map<vector<int>,pair<long double,row>> out;
int vp(int n,int p){if(!n)return 100000000;int f=1;while(n%p==0)n/=p,f*=p;return f;}
void report(long double w){
    vector<int> e;
    for(int i=0;i<k;i++)if(val[i]<0)e.push_back(-val[i]);
    sort(e.begin(),e.end());
    if(!mode) e.clear();
    auto& prev=out[e];
    if(!prev.first||w<prev.first){
        prev={w,val};
        if(!mode)best=w;
        if((!mode||found<3)&&w<=best){
            cerr<<"best d="<<double(w);
            for(int i=0;i<k;i++)cerr<<" "<<val[i];
            cerr<<endl;
        }
    }
    found++;
}
void place(const row& parts,int len,int room,ull used,long double w){
    ++tests;
    if(len==0){report(w);return;}
    int b=-1,sz=1000000,need=0; long double low=w;
    for(int j=0;j<len;j++){
        const auto &d=dom[parts[where[j]]];
        int n=0,c=2;long double mn=1e100L;
        for(auto &a:d.choices)if(a.extra<=room && !(used&a.mask)){
            ++n;c=min(c,int(a.extra));mn=min(mn,a.w);
            if(n>=sz&&c==0)break;
        }
        if(!n)return;
        if(n<sz)b=j,sz=n;
        need+=c;if(need>room)return;
        low*=mn;if(low>=best && !mode)return;
    }
    swap(where[b],where[len-1]);int i=where[len-1];
    for(auto &a:dom[parts[i]].choices){
        if(a.extra>room || (used&a.mask))continue;
        val[i]=a.val;
        place(parts,len-1,room-a.extra,used|a.mask,w*a.w);
    }
    swap(where[b],where[len-1]);
}
void profile(int l,const row& p,long double w){
    if(l==int(steps.size())){
        ++leaves;place(p,k,budget,0,w);return;
    }
    auto &d=steps[l]; row z{};
    for(auto &r:d.prof){
        int mx=1,needed=0;
        for(int i=0;i<k;i++){
            z[i]=p[i]*r[i];
            if(z[i]>lim||d.cost[z[i]]>1|| (needed+=d.cost[z[i]])>budget)goto skip;
            mx=max(mx,r[i]);
        }
        profile(l+1,z,w*mx);
        skip:;
    }
}
int main(int argc,char **argv){
    k=atoi(argv[1]);budget=atoi(argv[2]);mode=atoi(argv[3]);lim=0;
    if(k>K)return 1;
    int m;while(cin>>m){M.push_back(m);lim=max(lim,abs(m));}
    for(int p=2;p<=k;p++)if(all_of(ps.begin(),ps.end(),[p](int q){return p%q!=0;}))ps.push_back(p);
    vector<int> partial(M.size(),1);
    for(int p:ps){
        int W=1;Step st;st.p=p;st.cost.assign(lim+1,2);
        for(int j=0;j<int(M.size());j++){
            int q=vp(abs(M[j]),p);W=max(W,q);
            partial[j]*=q;int a=partial[j];
            st.cost[a]=min(st.cost[a],int(M[j]<0));
        }
        set<row> uniq;
        for(int n=1;n<=p*W;n++){
            row r{};bool ok=true;
            for(int i=0;i<k;i++)if((r[i]=vp(n+i,p))>W){ok=false;break;}
            if(ok)uniq.insert(r);
        }
        st.prof.assign(uniq.begin(),uniq.end());
        steps.push_back(move(st));
    }
    dom.resize(lim+1);
    for(int j=0;j<int(M.size());j++){
        int base=partial[j],x=abs(M[j])/base;
        ull mask=0;
        for(int p=k+1;p<=x;p++)if(x%p==0){
            if(!ids.count(p)){int i=int(ids.size());if(i>=64){cerr<<"too many large primes: "<<p<<endl;return 2;}ids[p]=i;}
            mask|=1ull<<ids[p];
            while(x%p==0)x/=p;
        }
        Domain&d=dom[base];
        d.choices.push_back({M[j],M[j]<0,mask,(long double)(abs(M[j])/base)});
    }
    for(auto &d:dom) {
        sort(d.choices.begin(),d.choices.end(),[](const Entry&a,const Entry&b){return a.w<b.w;});
        vector<Entry> v;
        for(auto &t:d.choices)if(none_of(v.begin(),v.end(),[&](const Entry &a){return !a.extra&&(a.mask&t.mask)==a.mask;}))v.push_back(t);
        d.choices=move(v);
    }
    row r{};r.fill(1);iota(where.begin(),where.end(),0);
    profile(0,r,1.0L);
    cerr<<"profiles "<<leaves<<" calls "<<tests<<" found "<<found<<" cases "<<out.size()<<endl;
    for(auto &it:out){
        auto &r=it.second.second;
        for(int i=0;i<k;i++)cout<<abs(r[i])<<" ";
        cout<<"#";for(int a:it.first)cout<<" "<<a;cout<<"\n";
    }
}
