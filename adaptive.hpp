#pragma once
#include <bits/stdc++.h>

namespace adaptiveknap {
using namespace std;
using ll=long long;
constexpr ll NONE=-(1LL<<61);

// Positive weights, exact fill; equal-value decomposable items are removed.
// f[x] stores the optimum and a weight to subtract while reconstructing.
inline vector<pair<ll,int>> solve(const vector<ll>& p,int T) {
    int U=max(0,min(T,int(p.size())-1));
    vector<vector<int>> g;
    vector<char> hot;
    vector<int> items,high,cnt(T+1),top(T+1);
    vector<pair<ll,int>> f(T+1,{NONE,0});
    f[0]={};
    for(int s=1;s<=T;++s) {
        if(s<=U && p[s]>f[s].first) f[s]={p[s],s};
        int i=f[s].second, lo=i;
        if(!i || s==T) continue;
        auto add=[&](int w) {
            if(s+w<=T) f[s+w]=max(f[s+w],pair{f[s].first+p[w],max(i,w)});
        };
        cnt[s]=f[s-i].second==i ? cnt[s-i]+1 : 1;
        int j=top[s-i*cnt[s]];
        top[s]=cnt[s]>=cnt[j] ? s : j;
        int m=cnt[top[s]];
        for(int x=top[s];x && cnt[x]>=m-1;x=top[x-lo*cnt[x]]) {
            lo=f[x].second;
            add(lo);
        }
        if(m>1) continue;
        if(s==i) {
            if(i>=int(g.size())) g.resize(2*i+1),hot.resize(2*i+1);
            for(int w:items) {
                if(s+w>T) break;
                add(w);
            }
            items.push_back(i);
        } else {
            if(s==i+lo) for(int w:{i,lo}) if(!hot[w]) {
                g[w].push_back(s-w);
                ll d=g[w].size();
                if(d*d>=s) hot[w]=1, high.push_back(w);
            }
            for(int w:hot[lo] ? high : g[lo]) add(w);
        }
    }
    return f;
}
} // namespace adaptiveknap
