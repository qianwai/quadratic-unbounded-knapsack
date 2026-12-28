#pragma once
#include <bits/stdc++.h>

namespace tripleknap {
using namespace std;
using ll=long long;
using VI=vector<int>;
constexpr ll NONE=-(1LL<<61);

// Optional best[s]: larger endpoint of the winning pair, 0 for no edge.
// If supplied, this is the work AFTER a single max-plus convolution.
inline vector<pair<ll,int>> solve(const vector<ll>& p,int T,VI best={}) {
    int U=max(0,min(T,int(p.size())-1)), R=1;
    while (1LL*R*R*R<=4LL*U) ++R;
    VI items;
    for(int i=1;i<=U;++i) if(p[i]!=NONE) items.push_back(i);
    if (best.empty()) {
        best.resize(2*U+1);
        for (int i:items) for (int j:items) {
            if (j>=i || i+j>T) break;
            int &k=best[i+j];
            if (!k || p[i]+p[j]>=p[k]+p[i+j-k]) k=i;
        }
    }
    // Edges are uniquely indexed by their endpoint sum.
    auto orient=[&](const VI& a) {
        VI d(U+1);
        vector<VI> out(U+1);
        for (int s=1;s<=2*U;++s) if (int i=a[s]) ++d[i],++d[s-i];
        for (int s=1;s<=2*U;++s) if (int i=a[s]) {
            int j=s-i;
            if (tie(d[i],i)>tie(d[j],j)) swap(i,j);
            out[i].push_back(j);
        }
        return out;
    };
    auto g=orient(best);
    using Pick=array<ll,4>;
    int limit=int(min(3LL*U,1LL*T));
    vector<Pick> win(limit+1,{NONE,0,0,0});
    // Every triangle occurs exactly once at its smallest-ranked vertex.
    for (int i:items) for (int j:g[i]) for (int k:g[i]) {
        if (k>=j || best[j+k]!=j || i+j>T-k) continue;
        int s=i+j+k;
        auto &v=win[s];
        int a=max(i,j),c=min(i,k);
        v=max(v,Pick{p[i]+p[j]+p[k],a,s-a-c,c});
    }
    vector<VI> ext(2*U+1);
    for (auto [v,a,b,c]:win) if (v!=NONE) {
        ext[a+b].push_back(int(c));
        ext[a+c].push_back(int(b));
        ext[b+c].push_back(int(a));
    }
    VI heavy=best;
    for (int s=1;s<=2*U;++s) if (int(ext[s].size())<=R) heavy[s]=0;
    auto dense=orient(heavy);
    vector<pair<ll,int>> f(T+1,{NONE,0});
    VI jump(T+1),big(T+1);
    f[0]={};
    for (int i:items) f[i]={p[i],i};
    for (int s=1;s<T;++s) if (f[s].first!=NONE) {
        ll v=f[s].first;
        int i=f[s].second, y=s-i;
        jump[s]=f[y].second==i ? jump[y] : y;
        big[s]=s-jump[s]>=1LL*R*i ? s : big[jump[s]];
        auto add=[&](int w) {
            if (s+w<=T) f[s+w]=max(f[s+w],pair{v+p[w],max(i,w)});
        };
        if (s>=4LL*R*U) {
            for(int x=big[s];x;x=big[jump[x]]) add(f[x].second);
            continue;
        }
        bool distinct=true;
        for(int x=s;x;x=jump[x]) {
            int w=f[x].second;
            add(w);
            if(x-jump[x]>w) distinct=false;
        }
        if (!distinct) continue;
        if (!y) { for (int w:g[i]) add(w); continue; }
        int e=0;
        for (int x=s;x && !e;x=jump[x]) for (int z=jump[x];z;z=jump[z]) {
            int r=f[x].second+f[z].second;
            if (!heavy[r]) { e=r; break; }
        }
        for (int w:e ? ext[e] : dense[i]) add(w);
    }
    return f;
}
} // namespace tripleknap
