#include "knapsack.hpp"
#include "lex.hpp"
#include "triples.hpp"
#include <chrono>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <string>

using namespace std;
using namespace knap;
using VL=vector<ll>;
constexpr ll neg=NONE;
mt19937_64 gen(927001);
int reps=3;

VI ranked(const VL& p) {
    VI a;
    for(int i=1;i<int(p.size());++i) if(p[i]!=neg) a.push_back(i);
    sort(a.begin(),a.end(),[&](int i,int j){
        __int128 u=__int128(p[i])*j,v=__int128(p[j])*i;
        return u==v ? i<j : u>v;
    });
    return a;
}
// factor=2: the Chan-He exact-fill form. factor=1: ZenReKkyo's bound.
VL harmonic(const VL& p,int T,bool period,int factor=2) {
    int U=int(p.size())-1;
    auto a=ranked(p);
    VL dp(T+1,neg);
    int last=0,b=a[0],k=int(a.size());
    ll area=1LL*factor*U*U;
    dp[0]=0;
    for(int j=1;j<=T;++j) {
        while(k>1 && 1LL*(k-1)*j>=area) --k;
        ll z=neg;
        if (p[1]!=neg && j>=U) {
            for(int i=0;i<k;++i) z=max(z,dp[j-a[i]]+p[a[i]]);
        } else for(int i=0;i<k;++i) {
                int w=a[i];
                if(w<=j && dp[j-w]!=neg) z=max(z,dp[j-w]+p[w]);
            }
        dp[j]=z;
        if (period) {
            if(j<b || z!=(dp[j-b]==neg?neg:dp[j-b]+p[b])) last=j;
            if(j-last>=U) {
                for(int x=j+1;x<=T;++x) if(dp[x-b]!=neg) dp[x]=dp[x-b]+p[b];
                break;
            }
        }
    }
    return dp;
}
// Same local dominance test as the graph solver, but use forward
// efficiency-order relaxations.  t>=s+1 => ceil(U^2/t)<=ceil(U^2/(s+1)).
VL push_ranked(const VL& p,int T) {
    int U=int(p.size())-1;
    auto a=ranked(p);
    VL f(T+1,neg);
    f[0]=0;
    int last=0,b=a[0],k=int(a.size());
    for(int s=0;s<=T;++s) {
        if(s>=b) {
            ll z=f[s-b]==neg ? neg : f[s-b]+p[b];
            if(f[s]<=z) {
                f[s]=z;
                if(s-last<U) continue;
                for(int t=s+1;t<=T;++t) if(f[t-b]!=neg) f[t]=f[t-b]+p[b];
                break;
            }
        }
        last=s;
        if(f[s]==neg) continue;
        while(k>1 && 1LL*(k-1)*(s+1)>=1LL*U*U) --k;
        if(s<=T-U) {
            for(int i=1;i<k;++i) {
                int w=a[i];
                f[s+w]=max(f[s+w],f[s]+p[w]);
            }
        } else for(int i=1;i<k;++i) {
            int w=a[i];
            if(s+w<=T) f[s+w]=max(f[s+w],f[s]+p[w]);
        }
    }
    return f;
}
VL naive(const VL& p,int T) {
    VL f(T+1,neg);
    f[0]=0;
    for(int w=1;w<int(p.size());++w) if (p[w]!=neg) {
        if(p[1]!=neg) {
            for(int x=w;x<=T;++x) f[x]=max(f[x],f[x-w]+p[w]);
        } else for(int x=w;x<=T;++x)
            if(f[x-w]!=neg) f[x]=max(f[x],f[x-w]+p[w]);
    }
    return f;
}
template<class Fn> double ms(Fn fn,const VL& ref) {
    vector<double> measurements;
    for(int k=0;k<reps;++k) {
        auto t0=chrono::steady_clock::now();
        auto z=fn();
        auto t1=chrono::steady_clock::now();
        if(z!=ref) {
            int j=int(mismatch(z.begin(),z.end(),ref.begin()).first-z.begin());
            cerr<<"WRONG at "<<j<<": "<<z[j]<<" vs "<<ref[j]<<'\n';
            exit(1);
        }
        measurements.push_back(chrono::duration<double,milli>(t1-t0).count());
    }
    sort(measurements.begin(),measurements.end());
    return measurements[measurements.size()/2];
}
bool compare_triangles=false;
bool report_counts=false;

// Count calls to add() in the short template from its finalized table.
// At a reachable state, jump visits each type exactly once. The count
// includes attempts discarded by the t<=T check and counts no I/O.
void candidates(const string& name,const VL& p,int T) {
    int u=int(p.size())-1,R=int(sqrt(3.0*u))+1;
    auto f=lexknap::solve(p,T);
    VI a,deg(u+1),out(u+1),best(2*u+1);
    ll pairs=0,scalar=0,rank=0;
    for(int i=1;i<=u;++i) if(p[i]!=neg) {
        for(int j:a) {
            int &k=best[i+j];
            if(!k || p[i]+p[j]>=p[k]+p[i+j-k]) k=i;
            ++pairs;
        }
        scalar+=T-i+1;
        a.push_back(i);
    }
    for(int s=1;s<=2*u;++s) if(int i=best[s]) ++deg[i],++deg[s-i];
    for(int s=1;s<=2*u;++s) if(int i=best[s]) {
        int j=s-i;
        if(tie(deg[i],i)>tie(deg[j],j)) swap(i,j);
        ++out[i];
    }
    VI jump(T+1);
    ll existing=0,new_type=a.size(),large=0;
    for(int s=0;s<T;++s) {
        rank+=min<ll>(a.size(),(1LL*u*u+s)/(s+1));
        if(!s || f[s].first==neg) continue;
        int i=f[s].second,y=s-i;
        jump[s]=(f[y].second==i ? jump[y] : y);
        bool small=s<3LL*R*u,distinct=small;
        for(int x=s;x;x=jump[x]) {
            int w=f[x].second,delta=x-jump[x];
            if(small) ++existing;
            else if(delta>=1LL*R*w) ++large;
            if(delta>w) distinct=false;
        }
        if(distinct) new_type+=out[i];
    }
    cout<<name<<','<<a.size()<<','<<u<<','<<T<<','<<pairs<<','<<new_type<<','
        <<existing<<','<<large<<','<<new_type+existing+large<<','<<rank<<','<<scalar<<endl;
}
template<class Fn> double ms_pairs(Fn fn,const VL& r) {
    vector<double> elapsed;
    for(int z=0;z<reps;++z) {
        auto start=chrono::steady_clock::now();
        auto answer=fn();
        elapsed.push_back(chrono::duration<double,milli>(chrono::steady_clock::now()-start).count());
        for(int t=0;t<int(r.size());++t) if(r[t]!=answer[t].first) {
            cerr<<"program mismatch t="<<t<<endl;
            exit(1);
        }
    }
    sort(elapsed.begin(),elapsed.end());
    return elapsed[elapsed.size()/2];
}
void run(string name,const VL& p,int T,bool extra=false) {
    int n=int(count_if(p.begin()+1,p.end(),[](ll val){return val!=neg;}));
    if(report_counts) { candidates(name,p,T); return; }
    if(compare_triangles) {
        auto r=knap::solve(p,T);
        cout<<name<<','<<n<<','<<p.size()-1<<','<<T<<',';
        cout<<ms_pairs([&]{return lexknap::solve(p,T);},r)<<',';
        cout<<ms_pairs([&]{return tripleknap::solve(p,T);},r)<<endl;
        return;
    }
    bool simple=extra || 1LL*n*T<=160000000;
    auto r=simple ? naive(p,T) : harmonic(p,T,false);
    if (name=="sparse_interval") {
        int u=int(p.size())-1;
        ll price=1LL*u*u+1;
        for(int t=1;t<=T;++t) {
            int q=(t+u-1)/u,d=q*u-t,a=d/q,z=d%q;
            ll value=d>q*(n-2) ? (q-1)*p[u] : price*t-1LL*q*a*a-1LL*z*(2*a+1);
            if(value!=r[t]) {
                cerr<<"closed-form mismatch t="<<t<<endl;
                exit(1);
            }
        }
    }
    int b=ranked(p)[0],active=0;
    for (int s=1;s<=T;++s)
        active+=r[s]!=neg && (s<b || r[s-b]==neg || r[s]!=r[s-b]+p[b]);
    cout<<name<<','<<n<<','<<p.size()-1<<','<<T<<','<<b<<','<<active<<',';
    cout<<ms([&]{return knap::solve(p,T,nullptr,false);},r)<<',';
    cout<<ms([&]{return knap::solve(p,T);},r)<<',';
    cout<<ms([&]{return harmonic(p,T,false);},r)<<',';
    cout<<ms([&]{return harmonic(p,T,true);},r)<<',';
    cout<<ms([&]{return harmonic(p,T,false,1);},r)<<',';
    cout<<ms([&]{return harmonic(p,T,true,1);},r)<<',';
    cout<<ms([&]{return push_ranked(p,T);},r)<<',';
    if (simple) cout<<ms([&]{return naive(p,T);},r);
    else cout<<"-";
    if(extra) cout<<','<<ms_pairs([&]{return lexknap::solve(p,T);},r);
    cout<<endl;
}
int main(int argc,char **argv) {
    if(argc>1) reps=atoi(argv[1]);
    cout<<fixed<<setprecision(3);
    compare_triangles=argc>2 && string(argv[2])=="triples";
    report_counts=argc>2 && string(argv[2])=="counts";
    bool sparse=argc>2 && (string(argv[2])=="sparse" || compare_triangles || report_counts);
    if(report_counts)
        cout<<"case,n,U,T,pairs,first_or_edges,repeat_small,repeat_large,add_calls,rank_checks,naive_steps\n";
    else if(compare_triangles) cout<<"case,n,U,T,short_ms,triples_ms\n";
    else cout<<"case,n,U,T,b,active,graph_ms,graph_pruned_ms,chan_he_ms,chan_he_period_ms,"
          "rho_ms,rho_period_ms,push_pruned_ms,naive_ms"<<(sparse?",short_ms":"")<<'\n';
    if (sparse) {
        mt19937 rng(7128);
        for(int m:{6,8,10}) {
            int n=m*m*m,u=m*n,T=n*n;
            ll price=1LL*u*u+1;
            VL p(u+1,neg);
            p[1]=0;
            for(int d=0;d<=n-2;++d) p[u-d]=price*(u-d)-1LL*d*d;
            run("sparse_interval",p,T,true);
            p.assign(u+1,neg);
            p[1]=0;
            p[u]=price*u;
            VI idx(u-2);
            iota(idx.begin(),idx.end(),2);
            shuffle(idx.begin(),idx.end(),rng);
            for(int j=0;j<n-2;++j) {
                int i=idx[j],d=u-i;
                p[i]=price*i-1LL*d*d-rng()%223;
            }
            run("sparse_random",p,T,true);
        }
        if(compare_triangles || report_counts) {
            int u=4000,T=4000000;
            VL p(u+1,neg);
            for(int i=1;i<=u;++i) p[i]=max(0,200000*i-(u-i)*(u-i));
            run("quadratic_loss",p,T);
            for(int i=1;i<=u;++i) p[i]=ll(rng()%10000);
            run("random",p,T);
            // A family with many winning pairs on one small set of
            // weights. The other types are undesirable but available.
            for(int i=1;i<=u;++i) p[i]=rng()%70==0?-1:-1000000;
            run("few_good_items",p,T);
        }
        return 0;
    }
    for(int u:{128,512,1500,3000}) {
        int T=u*u;
        VL p(u+1,neg);
        for(int i=1;i<=u;++i) p[i]=1+ll(gen()%1000000);
        run("random",p,T);
        for(int i=1;i<=u;++i) p[i]=i;
        run("equal_ratio",p,T);
        for(int i=1;i<=u;++i) p[i]=i*10000-ll(gen()%1000);
        run("close",p,T);
        for(int i=1;i<=u;++i) p[i]=i*2<u?neg:-1;
        run("large_coins",p,T);
        for(int i=1;i<=u;++i) p[i]=(i==u || i==u-1 || gen()%32==0)?-1:neg;
        run("sparse_coins",p,T);
        for(int i=1;i<=u;++i) p[i]=i>=u-1?i:neg;
        run("two_coins",p,T);
    }
    int u=4000,T=u*(u-1);
    VL p(u+1,neg);
    for(int i=1;i<=u;++i) p[i]=i*200000-1;
    run("all_weights_close",p,T);
    for(int i=1;i<=u;++i) p[i]=i*100000;
    p[u]+=600000000; p[u-1]+=599849999;
    run("long_transient",p,T);
    for(int i=1;i<=u;++i) p[i]=i*200000-ll(gen()%100000+1);
    p[u]=u*200000;
    run("dense_noise",p,T);
    for(int i=1;i<=u;++i) p[i]=max(0,200000*i-(u-i)*(u-i));
    run("quadratic_loss",p,T);
    fill(p.begin()+1,p.end(),0);
    p[u]=u*190000; p[u-1]=(u-1)*190000-20;
    for(int j=0;j<12;++j) {
        int d=1+(1<<j);
        p[u-d]=(u-d)*190000-(40*d-19);
    }
    run("binary_deficits",p,T);
    for(int i=1;i<=u;++i) p[i]=1+ll(gen()%100000);
    run("small_target",p,2*u);
}
