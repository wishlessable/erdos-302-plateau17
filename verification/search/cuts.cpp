// Optional accelerator for cover.py. It only proposes groups of edges.
// The exact verifier imposes the multiplicity and integer conditions.
#include <algorithm>
#include <array>
#include <queue>
#include <utility>
#include <vector>
#include <map>
#include <cmath>
using namespace std;
#ifdef _MSC_VER
#define EXPORT __declspec(dllexport)
#else
#define EXPORT __attribute__((visibility("default")))
#endif
struct Arc{int v,i;double c;};
struct State {
    double w;int vertex,parity;
    bool operator<(const State& b)const{
        if(w!=b.w)return w>b.w;
        return vertex==b.vertex?parity>b.parity:vertex>b.vertex;
    }
};
struct Path {int arc=-1,parent=-1,hops=0;double cost=1.;};
extern "C" EXPORT int separate(
    int n,int m,const int* offsets,const int* verts,const double* x,int maxcount,int* result,int maxhop) {
    vector<vector<Arc>> adj(n+1);
    for(int i=0;i<m;i++){
        int a=offsets[i],b=offsets[i+1];
        if(b<a+2)continue;
        double v=-1.;
        for(int j=a;j<b;j++)v+=2*x[verts[j]];
        for(int j=a;j<b;j++)for(int k=j+1;k<b;k++){
            int u=verts[j],w=verts[k];double z=max(0.,v-x[u]-x[w]);
            if(z>=.999999)continue;
            adj[u].push_back({w,i,z});adj[w].push_back({u,i,z});
        }
    }
    for(auto &v:adj){
        sort(v.begin(),v.end(),[](const Arc&a,const Arc&b){
            if(a.v!=b.v)return a.v<b.v;
            return a.c==b.c?a.i<b.i:a.c<b.c;
        });
        v.erase(unique(v.begin(),v.end(),[](const Arc&a,const Arc&b){return a.v==b.v;}),v.end());
    }
    vector<Path> path(2*n+2);vector<int> touched;
    priority_queue<State> heap;
    map<vector<int>,double> found;
    vector<int> ids;ids.reserve(2*maxhop+1);
    for(int s=1;s<=n;s++){
        if(x[s]<1e-6||x[s]>.999999||adj[s].size()<2)continue;
        touched.clear();int src=2*s;
        path[src]={-1,-1,0,0.};touched.push_back(src);
        heap.push({0.,s,0});
        while(!heap.empty()){
            auto head=heap.top();heap.pop();
            int u=2*head.vertex+head.parity;auto& a=path[u];
            if(head.w>a.cost+1.e-8||a.hops>=maxhop)continue;
            for(auto &r:adj[head.vertex]){
                if(r.v<s||a.arc==r.i)continue;
                double nd=head.w+r.c;
                if(nd>=.999999)continue;
                int v=2*r.v+head.parity;
                if(nd+path[v].cost<.999999&&r.i!=path[v].arc){
                    ids.clear();
                    for(int t=u;t!=src;t=path[t].parent)ids.push_back(path[t].arc);
                    ids.push_back(r.i);
                    for(int t=v;t!=src;t=path[t].parent)ids.push_back(path[t].arc);
                    sort(ids.begin(),ids.end());
                    if(ids.size()>=3&&adjacent_find(ids.begin(),ids.end())==ids.end())
                        found.emplace(ids,nd+path[v].cost);
                }
                v^=1;
                if(nd<.5-1e-8&&nd+1.e-8<path[v].cost){
                    if(path[v].cost>=1)touched.push_back(v);
                    path[v]={r.i,u,a.hops+1,nd};
                    heap.push({nd,r.v,1-head.parity});
                }
            }
        }
        for(auto v:touched)path[v]=Path();
    }
    vector<pair<double,vector<int>>> sortcuts;
    for(auto &f:found)sortcuts.emplace_back(f.second,f.first);
    sort(sortcuts.begin(),sortcuts.end(),[](const auto&a,const auto&b){
        if(a.first!=b.first)return a.first<b.first;
        if(a.second.size()!=b.second.size())return a.second.size()<b.second.size();
        return a.second<b.second;
    });
    int count=0;
    for(auto &c:sortcuts){
        if(count++==maxcount)break;
        *result++=int(c.second.size());
        for(int i:c.second)*result++=i;
    }
    return min(count,maxcount);
}
