#include "lex.hpp"
#include "adaptive.hpp"
#include "adaptive3.hpp"
#include "knapsack.hpp"
using namespace std;
using ll=long long;
using VL=vector<ll>;
constexpr ll none=lexknap::NONE;
int reps=5;
mt19937 r(40217);

// For at-most capacities, all states start at zero; no test for unreachable.
// An optional filter keeps only items strictly better than any lighter one.
VL standard(const VL& p,int T,bool exact,bool filter=false) {
    VL f(T+1,exact?none:0);
    f[0]=0;
    ll best=0;
    for(int w=1;w<int(p.size());++w) if(p[w]!=none) {
        if(filter && p[w]<=best) continue;
        best=max(best,p[w]);
        if(exact && p[1]==none) {
            for(int x=w;x<=T;++x) if(f[x-w]!=none)
                f[x]=max(f[x],f[x-w]+p[w]);
        } else {
            for(int x=w;x<=T;++x) f[x]=max(f[x],f[x-w]+p[w]);
        }
    }
    return f;
}
template<class F> double time_it(F fn,const VL& ref) {
    vector<double> times;
    for(int rep=0;rep<reps;++rep) {
        auto t=chrono::steady_clock::now();
        auto ans=fn();
        times.push_back(chrono::duration<double,milli>(chrono::steady_clock::now()-t).count());
        for(int i=0;i<int(ref.size());++i) {
            ll got;
            if constexpr(is_same_v<decltype(ans),VL>) got=ans[i];
            else got=ans[i].first;
            if(got!=ref[i]) { cerr<<"failed i="<<i<<' '<<got<<" vs "<<ref[i]<<endl;exit(1); }
        }
    }
    sort(times.begin(),times.end());
    return times[times.size()/2];
}
void sample(string kind,VL p,int n,int T,bool exact,bool large=false) {
    int u=int(p.size())-1;
    auto orig=p;
    if(!exact) p[1]=max(0LL,p[1]);  // free unit filler
    VL ref;
    if(!large) ref=standard(orig,T,exact);
    else ref=standard(orig,T,false,true);
    int h=0,V=0,edges=0;
    ll pairs=0;
    {
        auto a=adaptiveknap::solve(p,T);
        vector<int> v;
        for(int i=1;i<=u;++i) if(a[i].second==i) v.push_back(i);
        h=int(v.size());
        if(h) V=v.back();
        for(int t=1;t<=T;++t) {
            int i=a[t].second;
            if(i && i!=t && t-i<i && a[t-i].second==t-i) ++edges;
        }
        int j=h-1;
        for(int i=0;i<h;++i) {
            while(j>=0 && v[i]+v[j]>T) --j;
            pairs+=max(0,j-i);
        }
    }
    cout<<kind<<','<<n<<','<<u<<','<<T<<','<<h<<','<<V<<','<<pairs<<','<<edges<<',';
    cout<<time_it([&]{return adaptiveknap::solve(p,T);},ref)<<',';
    cout<<time_it([&]{return adaptive3::solve(p,T);},ref)<<',';
    if(!large) cout<<time_it([&]{return lexknap::solve(p,T);},ref);
    cout<<',';
    if(!large) cout<<time_it([&]{return knap::solve(p,T);},ref);
    cout<<',';
    if(!large) cout<<time_it([&]{return standard(orig,T,exact);},ref);
    cout<<',';
    if(!exact) cout<<time_it([&]{return standard(orig,T,false,true);},ref);
    cout<<endl;
}
int main(int argc,char** argv) {
    if(argc>1) reps=atoi(argv[1]);
    cout<<fixed<<setprecision(3);
    cout<<"case,k,U,T,h,V,pairs,edges,adaptive_ms,adaptive3_ms,short_ms,pruned_ms,standard_ms,filter_ms\n";
    for(auto [k,u,T] : vector<tuple<int,int,int>>{
            {10,100000,100000},{100,100000,100000},{1000,100000,100000},
            {500,2000,100000},{2000,2000,100000},{1000,10000,1000000},
            {100000,100000,100000}}) {
        vector<int> weights(u-1);
        iota(weights.begin(),weights.end(),1);
        shuffle(weights.begin(),weights.end(),r);
        weights.resize(k-1);
        weights.push_back(u);
        VL p(u+1,none);
        for(int w:weights) p[w]=1+ll(r()%1000000);
        if(k==100000) {
            sample("random_at_most",p,k,T,false,true);
            continue;
        }
        sample("random_at_most",p,k,T,false);
        sample("random_exact",p,k,T,true);
        for(int w:weights) p[w]=10000LL*w-ll(r()%10000);
        sample("correlated_at_most",p,k,T,false);
        for(int w:weights) p[w]=-1;
        sample("fewest_coins",p,k,T,true);
    }
}
