#pragma once
#include <bits/stdc++.h>

namespace adaptive3 {
using namespace std;
using ll=long long;
using VI=vector<int>;
constexpr ll NONE=-(1LL<<61);

// Exact knapsack with online filtering and lists of optimal triples.
// The independently computed adaptiveknap::solve has the same tie-breaking.
inline vector<pair<ll,int>> solve(const vector<ll>& p,int T) {
    int U=max(0,min(T,int(p.size())-1));
    vector<VI> g,ext,dense;
    vector<char> heavy,hot;
    VI items,high,cnt(T+1),top(T+1);
    vector<pair<ll,int>> f(T+1,{NONE,0});
    f[0]={};
    for(int s=1;s<=T;++s) {
        if(s<=U && p[s]>f[s].first) f[s]={p[s],s};
        int i=f[s].second;
        if(!i || s==T) continue;
        auto add=[&](int w) {
            if(s+w<=T) f[s+w]=max(f[s+w],pair{f[s].first+p[w],max(i,w)});
        };
        cnt[s]=f[s-i].second==i ? cnt[s-i]+1 : 1;
        int j=top[s-i*cnt[s]];
        top[s]=cnt[s]>=cnt[j] ? s : j;
        int m=cnt[top[s]], a=0, b=0;
        for(int x=top[s];x && cnt[x]>=m-1;x=top[x-a*cnt[x]]) {
            b=a; a=f[x].second;
            add(a);
        }
        if(m>1) continue;
        // a and b are the two smallest, i is the largest.
        if(s==i) {
            if(i>=int(g.size())) {
                int n=min(U,2*i);
                g.resize(n+1); dense.resize(n+1); hot.resize(n+1);
                ext.resize(2*n+1); heavy.resize(2*n+1);
            }
            for(int w:items) {
                if(s+w>T) break;
                add(w);
            }
            items.push_back(i);
        } else if(s==a+i) {
            g[a].push_back(i); g[i].push_back(a);
            for(int w:g[a].size()<g[i].size() ? g[a] : g[i]) add(w);
        } else {
            auto promote=[&](int u,int v,int w) {
                int e=u+v;
                if(heavy[e]) return;
                ext[e].push_back(w);
                ll d=ext[e].size();
                if(d*d*d<s) return;
                heavy[e]=1;
                for(int z:{u,v}) if(!hot[z]) {
                    dense[z].push_back(e-z);
                    d=dense[z].size();
                    if(d*d*d>=s) hot[z]=1, high.push_back(z);
                }
            };
            if(s-i==a+b) {
                promote(a,b,i);
                promote(a,i,b);
                promote(b,i,a);
            }
            for(int w:!heavy[a+b] ? ext[a+b] : hot[a] ? high : dense[a]) add(w);
        }
    }
    return f;
}
} // namespace adaptive3
