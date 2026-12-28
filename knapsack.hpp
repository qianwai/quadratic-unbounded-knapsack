#pragma once
#include <algorithm>
#include <cmath>
#include <utility>
#include <vector>

namespace knap {
using ll = long long;
using VI = std::vector<int>;
struct Info { int count=0, a=0, b=0; bool distinct=true; };
constexpr ll NONE = -(1LL<<61);

// p[0] unused; p[w]==NONE if weight w is absent.
// All feasible profits strictly in (NONE,-NONE), 0<=T<=1e9.
// Exact optimum at each weight 0..T. take[x] traces one solution if supplied.
inline std::vector<ll> solve(const std::vector<ll>& p,int T,VI* take=nullptr,
                             bool periodic=true) {
    int U=std::max(0,std::min(T,int(p.size())-1));
    while (U && p[U]==NONE) --U;
    int b=0;
    for (int i=1;i<=U;++i) if (p[i]!=NONE)
        if (!b || __int128(p[i])*b>__int128(p[b])*i) b=i;
    if (take) take->assign(T+1,0);
    std::vector<ll> f(T+1,NONE);
    f[0]=0;
    if (!b) return f;
    if (periodic && b==1) {
        for (int s=1;s<=T;++s) f[s]=s*p[1];
        if (take) std::fill(take->begin()+1,take->end(),1);
        return f;
    }
    VI items, best(2*U+1), deg(U+1);
    std::vector<VI> to(U+1);
    // Discard items matched by one lighter item plus copies of b.
    std::vector<ll> base(b,NONE);
    base[0]=0;
    for (int i=1;i<=U;++i) {
        if (periodic) {
            ll &v=base[i%b];
            if (v!=NONE) v+=p[b];
            if (v>=p[i]) continue;
            v=p[i];
        } else if (p[i]==NONE) continue;
        for (int j:items) {
            if (i+j>T) break;
            int &k=best[i+j];
            if (!k || p[i]+p[j]>=p[k]+p[i+j-k]) k=i;
        }
        items.push_back(i);
    }
    for (int s=1;s<=2*U;++s) if (int i=best[s]) ++deg[i],++deg[s-i];
    for (int s=1;s<=2*U;++s) if (int i=best[s]) {
        int j=s-i;
        if (std::pair{deg[i],i}>std::pair{deg[j],j}) std::swap(i,j);
        to[i].push_back(j);
    }
    int mask=1, last=0, R=int(std::sqrt(3.0*U))+1;
    while (mask<2*U) mask=2*mask+1;
    auto window=std::size_t(mask)+1;
    VI first(window);
    std::vector<VI> bag(window);
    std::vector<Info> meta(window);
    to[0].swap(items);
    for (int s=0;s<=T;++s) {
        // If an optimum using b exists, no extension can require this
        // state as a subsolution of an optimum that cannot use b.
        if (periodic && s>=b) {
            ll z=f[s-b]==NONE ? NONE : f[s-b]+p[b];
            if (f[s]<=z) {
                f[s]=z;
                if (take && z!=NONE) (*take)[s]=b;
                if (s-last<U) continue;
                for (int x=s+1;x<=T;++x) if (f[x-b]!=NONE) {
                    f[x]=f[x-b]+p[b];
                    if (take) (*take)[x]=b;
                }
                break;
            }
        }
        last=s;
        if (f[s]==NONE) continue;
        int i=first[s&mask];
        if (take) (*take)[s]=i;
        auto add=[&](int w) {
            int t=s+w;
            if (t>T) return;
            ll v=f[s]+p[w];
            int j=std::max(i,w);
            if (v>f[t] || (v==f[t] && j>first[t&mask]))
                f[t]=v, first[t&mask]=j;
        };
        if (!s) { for (int w:to[0]) add(w); continue; }
        // In the canonical word only the largest weight gains one copy.
        int y=(s-i)&mask;
        Info z=meta[y];
        z.count=first[y]==i ? z.count+1 : 1;
        if (z.count==R) z.b=z.a, z.a=i;
        if (z.count>1) z.distinct=false;
        meta[s&mask]=z;
        if (s>=3LL*R*U) {
            if (z.a) add(z.a);
            if (z.b) add(z.b);
        } else {
            auto &cur=bag[s&mask];
            cur=bag[y];
            if (z.count==1) cur.push_back(i);
            for (int w:cur) add(w);
            if (z.distinct) for (int w:to[i]) add(w);
        }
    }
    return f;
}
} // namespace knap
