// AtCoder Next DP Contest N. GNU C++17. O(n^2+Q) time.
#include <bits/stdc++.h>
using namespace std;
using ll=long long;

vector<pair<ll,int>> solve(const vector<ll>& p,int T,int b) {
    int U=int(p.size())-1;
    vector<vector<int>> g;
    vector<char> hot;
    vector<int> items,high,cnt(T+1),top(T+1);
    vector<pair<ll,int>> f(T+1,{-1,0});
    f[0]={};
    for(int s=1;s<=T;++s) {
        if(s<=U && p[s]>f[s].first) f[s]={p[s],s};
        if(s>=b && f[s].first<=f[s-b].first+p[b]) {
            f[s]={f[s-b].first+p[b],b};
            continue;
        }
        int i=f[s].second, lo=i;
        if(s==T) break;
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

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int n,q,b=1;
    cin>>n>>q;
    vector<ll> p(n+1);
    for(int i=1;i<=n;++i) {
        cin>>p[i];
        if(p[i]*b>p[b]*i) b=i;
    }
    auto f=solve(p,n,b);
    int V=n;
    while(f[V].second!=V) --V;
    int B=max(n,(b-1)*V);
    if(B>n) f=solve(p,B,b);
    while(q--) {
        int x;
        cin>>x;
        int k=x>B ? (x-B+b-1)/b : 0;
        cout<<f[x-k*b].first+k*p[b]<<'\n';
    }
}
