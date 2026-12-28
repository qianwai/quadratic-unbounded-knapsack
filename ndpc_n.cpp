// AtCoder Next DP Contest N. Complete program, GNU C++17.
#include <bits/stdc++.h>
using namespace std;
using ll = long long;
struct Info { int cnt=0,a=0,b=0; bool distinct=true; };

// p[1..n] are all present, nonnegative. f[s] is the exact-fill optimum.
vector<ll> solve(const vector<ll>& p, int T, int b) {
    if (!T) return {0};
    int n = int(p.size())-1;
    vector<int> best(2*n+1), deg(n+1);
    vector<vector<int>> to(n+1);
    for (int i=1; i<=n; ++i) for (int j=1; j<i; ++j) {
        int &k = best[i+j];
        if (!k || p[i]+p[j] >= p[k]+p[i+j-k]) k=i;
    }
    for (int s=1; s<=2*n; ++s) if (int i=best[s]) ++deg[i], ++deg[s-i];
    for (int s=1; s<=2*n; ++s) if (int i=best[s]) {
        int j=s-i;
        if (tie(deg[i],i) > tie(deg[j],j)) swap(i,j);
        to[i].push_back(j);
    }
    int m=1, R=int(sqrt(3.0*n))+1;
    while (m<2*n) m=2*m+1;
    vector<ll> f(T+1,-1);
    vector<int> first(m+1);
    vector<Info> info(m+1);
    vector<vector<int>> bag(m+1);
    f[0]=0;
    for (int s=0; s<=T; ++s) {
        if (s>=b && f[s]<=f[s-b]+p[b]) {
            f[s]=f[s-b]+p[b];
            continue;
        }
        int i=first[s&m];
        auto add=[&](int w) {
            int t=s+w, j=max(i,w);
            if (t>T) return;
            ll v=f[s]+p[w];
            if (v>f[t] || (v==f[t] && j>first[t&m])) f[t]=v, first[t&m]=j;
        };
        if (!s) { for (int w=1; w<=n; ++w) add(w); continue; }
        int y=(s-i)&m;
        auto z=info[y];
        z.cnt=first[y]==i ? z.cnt+1 : 1;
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
    return f;
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int n,Q;
    if (!(cin>>n>>Q)) return 0;
    vector<ll> p(n+1);
    int b=1;
    for (int i=1; i<=n; ++i) {
        cin>>p[i];
        if (p[i]*b>p[b]*i) b=i;
    }
    int T=(b-1)*n;
    auto f=solve(p,T,b);
    while (Q--) {
        int x;
        cin>>x;
        int k=x>T ? (x-T+b-1)/b : 0;
        cout<<f[x-k*b]+k*p[b]<<'\n';
    }
}
