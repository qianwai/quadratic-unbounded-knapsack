#pragma once
#include <bits/stdc++.h>

namespace lexknap {
using namespace std;
using ll=long long;
constexpr ll NONE=-(1LL<<61);

// p[0] unused, p[i]==NONE if absent. Returns (profit, largest chosen weight).
// If t is reachable, repeatedly subtract f[t].second to recover the solution.
inline vector<pair<ll,int>> solve(const vector<ll>& p,int T) {
    int U=max(0,min(T,int(p.size())-1)), R=int(sqrt(3.0*U))+1;
    vector<int> a(2*U+1),d(U+1);
    vector<vector<int>> g(U+1);
    for(int i=1;i<=U;++i) if(p[i]!=NONE) {
        for(int j:g[0]) {
            int &k=a[i+j];
            if(!k || p[i]+p[j]>=p[k]+p[i+j-k]) k=i;
        }
        g[0].push_back(i);
    }
    for(int s=1;s<=2*U;++s) if(int i=a[s]) ++d[i],++d[s-i];
    for(int s=1;s<=2*U;++s) if(int i=a[s]) {
        int j=s-i;
        if(tie(d[i],i)>tie(d[j],j)) swap(i,j);
        g[i].push_back(j);
    }
    vector<pair<ll,int>> f(T+1,{NONE,0});
    vector<int> jump(T+1),big(T+1);
    f[0]={};
    for(int s=0;s<T;++s) if(f[s].first!=NONE) {
        ll v=f[s].first;
        int i=f[s].second;
        auto add=[&](int w) {
            if(s+w<=T) f[s+w]=max(f[s+w],pair{v+p[w],max(i,w)});
        };
        int y=s-i; // jump skips one type, big skips runs shorter than R
        jump[s]=f[y].second==i ? jump[y] : y;
        big[s]=s-jump[s]>=1LL*R*i ? s : big[jump[s]];
        bool small=s<3LL*R*U, distinct=small;
        for(int x=small?s:big[s];x;x=small?jump[x]:big[jump[x]]) {
            int w=f[x].second;
            add(w);
            if(x-jump[x]>w) distinct=false;
        }
        if(distinct) for(int w:g[i]) add(w);
    }
    return f;
}
} // namespace lexknap
