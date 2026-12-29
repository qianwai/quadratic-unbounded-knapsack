// Exercise the unchanged solve body twice: native values, then affine traces.
// The only data flowing from a price to control flow are ll comparisons.
#include "../../adaptive.hpp"
#include <array>
#include <cassert>
#include <iostream>

namespace traced {
using namespace std;
constexpr int bound = 12;
using Z = long long;
constexpr Z none = adaptiveknap::NONE;
static_assert(none == -(1LL << 61));
static_assert(numeric_limits<int>::digits >= 31 && numeric_limits<Z>::digits >= 63);
struct Profit {
    Z sample, constant;
    array<int,bound> coeff{};
    Profit(Z n=0) : sample(n), constant(n) {}
    static Profit variable(int i, Z value) {
        Profit p;
        p.sample=value;
        p.coeff.at(i-1)=1;
        return p;
    }
    bool fixed() const { return coeff==array<int,bound>{}; }
    void print() const {
        cout << ' ' << constant;
        for (int i=0;i<bound;i++) if(coeff[i]) cout << ' ' << i+1 << ':' << coeff[i];
        cout << " ;";
    }
    friend Profit operator+(Profit x,const Profit& y) {
        // Checked symbolically even if this proposal ultimately loses.
        cout << 'A'; x.print(); y.print(); cout << '\n';
        x.sample+=y.sample;
        x.constant+=y.constant;
        for(int i=0;i<bound;i++) x.coeff[i]+=y.coeff[i];
        return x;
    }
    friend bool operator<(const Profit& x,const Profit& y) {
        bool result=x.sample<y.sample;
        cout << (result ? 'L' : 'G'); x.print(); y.print(); cout << '\n';
        return result;
    }
    friend bool operator>(const Profit& x,const Profit& y) { return y<x; }
    // d*d >= s on a list length depends solely on the current path.
    friend Profit operator*(const Profit& x,const Profit& y) {
        assert(x.fixed() && y.fixed());
        return x.sample*y.sample;
    }
    friend bool operator>=(const Profit& x,const Profit& y) {
        assert(x.fixed() && y.fixed());
        return x.sample>=y.sample;
    }
};
using ll=Profit;
const Profit NONE(none);
#include "solve.inc"
} // namespace traced

int main() {
    using namespace std;
    ios::sync_with_stdio(false);
    int T, U;
    while(cin >> T >> U) {
        assert(0<=U && U<=T && T<=traced::bound);
        vector<long long> p(U+1,adaptiveknap::NONE);
        vector<traced::Profit> q(U+1,traced::NONE);
        for(int i=1;i<=U;i++) {
            cin >> p[i];
            q[i]=traced::Profit::variable(i,p[i]);
        }
        auto f=adaptiveknap::solve(p,T);
        auto g=traced::solve(q,T);
        assert(f.size()==size_t(T+1) && f.size()==g.size());
        for(int s=0;s<=T;s++) {
            assert(f[s].first==g[s].first.sample && f[s].second==g[s].second);
            cout << 'F' << ' ' << g[s].second;
            g[s].first.print();
            cout << '\n';
        }
        cout << "END" << endl;
    }
}
