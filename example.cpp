#include "adaptive.hpp"

int main() {
    using namespace adaptiveknap;
    std::vector<ll> p = {NONE, NONE, 3, 5, 6};
    auto f = solve(p, 7);
    if (f[7].first == NONE) return 1;
    std::cout << f[7].first << '\n';
    for (int s = 7; s > 0; s -= f[s].second)
        std::cout << f[s].second << ' ';
    std::cout << '\n';
}
