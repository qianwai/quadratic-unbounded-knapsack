// Offline, bounded-memory version for AtCoder Next DP Contest N (GNU C++17).
#include <bits/stdc++.h>
using namespace std;
using ll = long long;
struct Info { int cnt=0,a=0,b=0; bool distinct=true; };

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int n,Q;
    if (!(cin>>n>>Q)) return 0;
    vector<ll> p(n+1), ans(Q);
    int b=1;
    for (int i=1;i<=n;i++) {
        cin>>p[i];
        if (p[i]*b>p[b]*i) b=i;
    }
    int T=(b-1)*n;
    vector<vector<pair<int,int>>> ask(b);
    for (int i=0,x;i<Q;++i) {
        cin>>x;
        int k=x>T ? (x-T+b-1)/b : 0;
        x-=k*b;
        ans[i]=k*p[b];
        ask[x/n].emplace_back(x,i);
    }
    vector<int> best(2*n+1), deg(n+1);
    vector<vector<int>> to(n+1);
    for (int i=1;i<=n;++i) for (int j=1;j<i && i+j<=T;++j) {
        int &k=best[i+j];
        if (!k || p[i]+p[j]>=p[k]+p[i+j-k]) k=i;
    }
    for (int s=1;s<=2*n;++s) if (int i=best[s]) ++deg[i],++deg[s-i];
    for (int s=1;s<=2*n;++s) if (int i=best[s]) {
        int j=s-i;
        if (tie(deg[i],i)>tie(deg[j],j)) swap(i,j);
        to[i].push_back(j);
    }
    int m=1, R=int(sqrt(3.0*n))+1, bad=0;
    while (m<2*n) m=2*m+1;
    vector<pair<ll,int>> f(m+1);
    vector<Info> info(m+1);
    vector<vector<int>> bag(m+1);
    for (int s=0;s<=T;++s) {
        ll v=f[s&m].first;
        int i=f[s&m].second;
        bool skip=s>=b && v<=f[(s-b)&m].first+p[b];
        if (skip) f[s&m].first=f[(s-b)&m].first+p[b];
        else bad=s;
        bool finish=(s==T || s-bad>=n);
        if (finish || (s+1)%n==0) {
            for (int block=s/n;block<=(finish?T/n:s/n);++block)
                for (auto [x,id]:ask[block]) {
                    int k=x>s ? (x-s+b-1)/b : 0;
                    ans[id]+=f[(x-k*b)&m].first+k*p[b];
                }
            if (finish) break;
        }
        f[(s+n)&m]={};
        if (skip) continue;
        auto add=[&](int w) {
            auto &dst=f[(s+w)&m];
            dst=max(dst,pair{v+p[w],max(i,w)});
        };
        if (!s) { for (int w=1;w<=n;++w) add(w); continue; }
        int y=(s-i)&m;
        auto z=info[y];
        z.cnt=f[y].second==i ? z.cnt+1 : 1;
        if (z.cnt==R) z.b=z.a, z.a=i;
        if (z.cnt>1) z.distinct=false;
        info[s&m]=z;
        if (s>=3LL*R*n) {
            if (z.a) add(z.a);
            if (z.b) add(z.b);
        } else {
            auto &cur=bag[s&m];
            cur=bag[y];
            if (z.cnt==1) cur.push_back(i);
            for (int w:cur) add(w);
            if (z.distinct) for (int w:to[i]) add(w);
        }
    }
    for (ll x:ans) cout<<x<<'\n';
}
