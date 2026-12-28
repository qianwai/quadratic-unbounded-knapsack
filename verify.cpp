#include "knapsack.hpp"
#include "lex.hpp"
#include "adaptive.hpp"
#include "adaptive3.hpp"
#include "triples.hpp"
using namespace std;
using namespace knap;
using VL = vector<ll>;
mt19937_64 rng(20261228);
int rnd(int n) { return int(rng()%n); }
ll cases=0, states=0, brute_cases=0, multisets=0, ties=0, late=0;
ll conv_pairs=0, reduced_items=0;

[[noreturn]] void fail(const VL& p,int T,int x,const string& why) {
    cerr<<why<<" U="<<int(p.size())-1<<" T="<<T<<" x="<<x<<"\n";
    for(int i=1;i<int(p.size());++i)
        if(p[i]==NONE) cerr<<". "; else cerr<<p[i]<<' ';
    cerr<<"\n";
    exit(1);
}

// Test the optional single-convolution replacement for the pair graph.
// This deliberately includes pairs with the same weight, and negative prices.
VI convolved_pairs(const VL& p,int U) {
    const __int128 minus_inf=-(__int128(1)<<120);
    int B=U+1;
    vector<__int128> A(B,minus_inf),D(B,minus_inf),C(2*U+1,minus_inf);
    for(int i=1;i<=U;++i) if(p[i]!=NONE)
        A[i]=__int128(p[i])*B+i,D[i]=__int128(p[i])*B;
    for(int i=1;i<=U;++i) if(A[i]!=minus_inf)
        for(int j=1;j<=U;++j) if(D[j]!=minus_inf)
            C[i+j]=max(C[i+j],A[i]+D[j]);
    VI win(2*U+1);
    for(int s=1;s<=2*U;++s) if(C[s]!=minus_inf) {
        int i=int((C[s]%B+B)%B);
        if(i!=s-i) win[s]=i;
    }
    return win;
}

// Enumerate actual multisets, without using DP, including all tied optimizers.
void enumerate(const VL& p,int T,const vector<pair<ll,int>>& lex) {
    int U=max(0,min(T,int(p.size())-1));
    VI cnt(U+1), multiplicity(T+1);
    VL scores(T+1,NONE);
    vector<VI> winners(T+1);
    auto dfs = [&](auto&& self,int low,int x,ll z)->void {
        ++multisets;
        if(z>scores[x] || (z==scores[x] &&
                lexicographical_compare(winners[x].rbegin(),winners[x].rend(),cnt.rbegin(),cnt.rend())))
            winners[x]=cnt;
        if(z>scores[x]) scores[x]=z,multiplicity[x]=1;
        else if(z==scores[x]) ++multiplicity[x];
        for(int i=low;i<=U && x+i<=T;++i) if (p[i]!=NONE) {
            ++cnt[i];
            self(self,i,x+i,z+p[i]);
            --cnt[i];
        }
    };
    dfs(dfs,1,0,0);
    VI win=convolved_pairs(p,U);
    for(int x=0;x<=T;++x) {
        if(lex[x].first!=scores[x]) fail(p,T,x,"exhaustive score");
        if(multiplicity[x]>1) ++ties;
        if(!lex[x].second) continue;
        for(int y=x;y;y-=lex[y].second) ++cnt[lex[y].second];
        if(cnt!=winners[x]) fail(p,T,x,"lexicographic count vector");
        for(int i=1;i<=U;++i) if(cnt[i])
            for(int j=1;j<i;++j) if(cnt[j]) {
                if(win[i+j]!=i) fail(p,T,x,"convolution omitted a required edge");
                ++conv_pairs;
            }
        fill(cnt.begin(),cnt.end(),0);
    }
    ++brute_cases;
}

void test(const VL& p,int T,bool brute=false) {
    VI a,b,items;
    auto A=solve(p,T,&a,false), B=solve(p,T,&b);
    auto lex=lexknap::solve(p,T);
    auto adaptive=adaptiveknap::solve(p,T);
    if(adaptive3::solve(p,T)!=adaptive)
        fail(p,T,-1,"online triple lists");
    VI essential;
    int U=max(0,min(T,int(p.size())-1)),R=int(sqrt(3.0*U))+1;
    if(tripleknap::solve(p,T)!=lex) fail(p,T,-1,"triangle algorithm");
    if(brute && tripleknap::solve(p,T,convolved_pairs(p,U))!=lex)
        fail(p,T,-1,"triangle algorithm with convolution");
    VL ref(T+1,NONE);
    ref[0]=0;
    for(int i=1;i<int(p.size()) && i<=T;++i) if(p[i]!=NONE) items.push_back(i);
    for(int x=0;x<=T;++x) {
        pair<ll,int> target{x?NONE:0,0};
        for(int w:items) {
            if(w>x) break;
            if(ref[x-w]!=NONE) target=max(target,make_pair(ref[x-w]+p[w],w));
        }
        ref[x]=target.first;
        if(lex[x]!=target || a[x]!=target.second) fail(p,T,x,"lexicographic witness");
        pair<ll,int> reduced{x?NONE:0,0};
        for(int w:essential) if(ref[x-w]!=NONE)
            reduced=max(reduced,make_pair(ref[x-w]+p[w],w));
        if(x>0 && x<=U && p[x]>reduced.first) {
            reduced={p[x],x};
            essential.push_back(x);
            ++reduced_items;
        }
        if(reduced.first!=ref[x] || adaptive[x]!=reduced)
            fail(p,T,x,"suffix maxima and online graph");
        if(x>3LL*R*U && target.first!=NONE) ++late;
        if(A[x]!=ref[x] || B[x]!=ref[x]) fail(p,T,x,"profit");
        for(int i:{a[x],b[x]}) {
            if(!x || A[x]==NONE) {
                if(i) fail(p,T,x,"spurious predecessor");
            } else if(i<=0 || i>x || i>=int(p.size()) || p[i]==NONE ||
                      A[x-i]==NONE || A[x-i]+p[i]!=A[x]) fail(p,T,x,"predecessor");
        }
    }
    if(brute) enumerate(p,T,lex);
    ++cases;
    states+=T+1;
}
void gen(VL& p, int rem) {
    if (!rem) {test(p,100);return;}
    for(ll a:{NONE,-1LL,0LL,1LL,2LL}) {
        p.push_back(a);
        gen(p,rem-1);
        p.pop_back();
    }
}

int main(int argc,char**argv) {
    bool full=argc>1 && string(argv[1])=="full";
    test({},0,true); test({},21,true);
    VL p{NONE};
    for(int u=0;u<=(full?7:5);++u) gen(p,u);
    for(int t=0;t<(full?16000:1200);++t) {
        int u=1+rnd(t%25?48:180), mode=t%9;
        p.assign(u+1,NONE);
        for(int w=1;w<=u;++w) {
            if(!rnd(5) || (mode==6 && w%2) || (mode==7 && rnd(12))) continue;
            if(mode==0) p[w]=-1;
            else if(mode==1) p[w]=0;
            else if(mode==2) p[w]=w;
            else if(mode==3) p[w]=w+rnd(3);
            else if(mode==4) p[w]=rnd(2000000001)-1000000000;
            else if(mode==5) p[w]=w==1?100:-10;
            else p[w]=rnd(9)-4;
        }
        test(p,rnd(t%25?1200:5000));
    }
    for(int u:{1,2,3,7,11,32,61,97,250,511}) {
        for(int mode=0;mode<8;++mode) {
            p.assign(u+1,NONE);
            for (int i=1;i<=u;++i) {
                if(mode==0) p[i]=0;
                if(mode==1) p[i]=-1;
                if(mode==2) p[i]=i*(u-i);
                if(mode==3 && (i==u || i==u-1)) p[i]=i;
                if(mode==4 && (i&(i-1))==0) p[i]=-1;
                if(mode==5 && i%3!=2) p[i]=i+rnd(3);
                if(mode==6 && i%3==0) p[i]=i;
                if(mode==7 && i*2>=u) p[i]=i-1;
            }
            test(p,full?40000:3000);
        }
    }
    p.assign(750,NONE);
    for(int i=500;i<=749;++i) p[i]=(i%2?1:-1)*((1LL<<59)+i);
    test(p,1499);
    // At x=27 the only two 3-coin solutions are 6+8+13 and 5+10+12.
    // Both have squared sum 269. There are no 1- or 2-coin solutions.
    p.assign(14,NONE);
    for(int i:{5,6,8,10,12,13}) p[i]=-1;
    test(p,35,true);
    for(int t=0;t<(full?3500:200);++t) {
        int u=1+rnd(15);
        p.assign(u+1,NONE);
        for(int w=1;w<=u;++w) if(rnd(4))
            p[w]=t%3==0 ? rnd(3)-1 : -10000LL-(t%3==1?w*w:0);
        test(p,rnd(17)+17,true);
    }
    // Every pair of {1,2,4} has every multiple of ten below as a
    // winning third item. All three core edges exceed the cutoff.
    p.assign(411,NONE);
    p[1]=p[2]=p[4]=-1;
    for(int i=100;i<=410;i+=10) p[i]=-1;
    test(p,22000);
    p.assign(500,NONE);
    p[499]=p[498]=-1;
    test(p,100000);
    // X[501]=1+100+400. At s=500 the vertex 100 is already high,
    // but 1 is low. Generate via s=401 and edge (1,100) instead.
    p.assign(401,NONE);
    p[1]=p[100]=-1; p[400]=0;
    for(int i=190;i<=239;++i) p[i]=-1;
    test(p,501);
    // X[980]=100+180+700. Both small vertices are already high.
    p.assign(701,NONE);
    p[100]=p[180]=-1; p[700]=0;
    for(int i=300;i<=370;++i) p[i]=-1;
    test(p,980);
    // X[15507]=15500+1+2+4. All three small pairs are heavy.
    // The 40 neighbours in [100,490] make all three vertices hot.
    p.assign(15501,NONE);
    p[1]=p[2]=p[4]=-1;
    for(int i=100;i<=490;i+=10) p[i]=-1;
    for(int i=500;i<=15500;i+=500) p[i]=-1;
    p[15500]=0;
    test(p,15507);
    // Every decimal digit from 0 to 9 is a run length. Test ties
    // among modes and all possible suffix maximum patterns.
    p.assign(1001,NONE);
    for(int i:{1,10,100,1000}) p[i]=-1;
    test(p,9999);
    if(full) {
        // At 110*4000-1560 the preferred solution uses 50,30,30
        // copies. All three are heavy in the triple algorithm.
        p.assign(4001,NONE);
        p[4000]=p[3999]=p[3949]=-1;
        test(p,440000);
    }
    cout<<"PASS  instances="<<cases<<"  capacities="<<states<<"  seed=20261228\n";
    cout<<"Brute-force instances="<<brute_cases<<"  multisets="<<multisets
        <<"  tied_maxima="<<ties<<"\n";
    cout<<"Lexicographic checks beyond cutoff (reachable only)="<<late<<"\n";
    cout<<"Required edges checked against one max-plus convolution="<<conv_pairs<<"\n";
    cout<<"Essential weights checked against a separate DP="<<reduced_items<<"\n";
}
