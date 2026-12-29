// Independent finite checks of Pine.Rule, the boundary at twelve and the
// third stage at thirty. Input is JUST the final square, in row order.
// Scan every width triple, every exterior width at issue, every next width
// on a debt and every high continuation. No monotonicity or peak pruning.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Grid = std::vector<std::vector<int>>;
using Bill = std::array<int,5>; // high width, excess, next width, budget, debt
using Layer = std::set<Bill>;
struct High { int b, q, g; };
static_assert(std::numeric_limits<int>::max() >= 2147483647);

void require(bool test, const char* msg) {
    if (!test) throw std::runtime_error(msg);
}

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    require(argc == 2, "pass rank 12, 16 or 30");
    const int r = std::stoi(argv[1]);
    require(r == 12 || r == 16 || r == 30, "unexpected rank");
    const int t = r == 12 ? 10 : 9;
    const int d = (3*r-1)*t, m = r*t, n = 2*d, h = (3*t+1)/2;
    Grid W(n+1, std::vector<int>(n+1)), transposed = W;
    for (int a = 1; a <= n; ++a) for (int x = 1; x <= n; ++x) {
        int v;
        require(bool(std::cin >> v) && v >= -n && v <= n, "missing or out of range price");
        W[a][x] = transposed[x][a] = v;
        if (x > 1) require(0 <= v-W[a][x-1] && v-W[a][x-1] <= 1, "row");
        if (a > 1) require(0 <= W[a-1][x]-v && W[a-1][x]-v <= 1, "column");
    }
    std::cin >> std::ws;
    require(std::cin.eof(), "extra input");
    // The a,x,b loop classifies triples directly by the defining products.
    using Options = std::vector<High>;
    std::vector<std::vector<Options>> next(n+1, std::vector<Options>(n+1));
    std::int64_t lows = 0, highs = 0, trials = 0;
    int lowMax = -10*d, highMax = -10*d;
    for (int a = 1; a <= n; ++a) for (int x = 1; x <= n; ++x) {
        const int pay = W[a][x]-x+m;
        for (int b = 1; b <= n; ++b) {
            const int p = a+x+b-d;
            if (x <= r*p) {
                lowMax = std::max(lowMax, pay-W[x][b]);
                ++lows;
            } else if (x <= 2*r*p) {
                next[a][x].push_back({b,p,1+(x-1)/p});
                highMax = std::max(highMax, pay-W[x][b]);
                ++highs;
            }
        }
    }
    require(lowMax <= 0, "unpaid single low");
    std::cout << "r,t " << r << ' ' << t << " low/high triples " << lows << ' ' << highs
              << " max gains " << lowMax << ' ' << highMax << '\n';

    // X=(x,p,e), Y=(y,q,g). Spend any incoming tax on X together with
    // the right tax. The edge g=2r has an unavoidable further demand b.
    auto emit = [&](Layer& out, int x, int p, int e, int used, int y, High Y, int debt) {
        const auto [b,q,g] = Y;
        int leftCost = std::max(0, y-(2*r-e)*q);
        int rightCost = std::max(0, x-(2*r-g)*p);
        if (used+leftCost+x > e*p || rightCost+y > g*q) return;
        int rem = g*q-y-rightCost;
        if (g == 2*r && rem < b) return;
        require(debt > 0 && debt <= h, "debt cap");
        out.insert({y,q,b,rem,debt});
    };

    Layer level;
    for (int x = 1; x <= n; ++x) for (int y = 1; y <= n; ++y)
        for (High Y : next[x][y]) {
            int limit = W[y][Y.b]+x+y-2*m;
            for (int a = 1; a <= n; ++a) {
                int p = a+x+y-d;
                if (x > r*p) continue;
                int k = transposed[x][a]-limit;
                if (k > 0) emit(level, x, p, 1+(x-1)/p, 0, y, Y, k);
            }
        }

    int rim[174] = {};
    for (int depth = 1; depth <= 3 && !level.empty(); ++depth) {
        int maxDebt = 0, worstLow = -10*d, worstBrake = -10*d;
        Layer out;
        std::int64_t cases = 0;
        if (depth == 3) {
            require(r == 30 && level.count({358,8,423,2,1}) == 1, "third family");
            require(W[381][403] == 8 && W[31][368] == 113 &&
                    W[417][28] == -132 && W[358][423] == 22, "trace");
        }
        for (const auto& [a,u,x,R,k] : level) {
            int f = 1+(a-1)/u;
            require(r < f && f <= 2*r && 0 <= R && R <= f*u-a, "invalid record");
            maxDebt = std::max(k,maxDebt);
            if (r == 12 && x == 5 && f <= 19 && a >= 173 && a <= 186) {
                require(std::max(0,5-(24-f)) <= R, "rim contact");
                rim[346-a] = std::max(rim[346-a],k);
            }
            for (int y = 1; y <= n; ++y) {
                int p = a+x+y-d;
                if (x > r*p) continue;
                int e = 1+(x-1)/p;
                int used = std::max(0, a-(2*r-e)*u);
                if (std::max(0, x-(2*r-f)*p) > R || x+used > e*p) continue;
                ++cases;
                int balance = k+W[a][x]-x+m;
                worstLow = std::max(worstLow, balance-W[x][y]);
                if (depth == 3) {
                    int b0 = std::max(1,d-x-y+1+(y-1)/(2*r+1-e));
                    require(b0 <= n, "brake width");
                    worstBrake = std::max(worstBrake,balance-y+m-W[y][b0]);
                }
                for (High Y : next[x][y]) {
                    ++trials;
                    int j = balance-y+m-W[y][Y.b];
                    if (j > 0) emit(out,x,p,e,used,y,Y,j);
                }
            }
        }
        require(worstLow <= 0 && worstBrake <= 0, "unpaid debt or failed brake");
        std::cout << "exact D" << depth << ' ' << level.size() << " max debt " << maxDebt
                  << " compatible lows " << cases << " max unpaid " << worstLow;
        if (depth == 3) std::cout << " brake maximum " << worstBrake;
        std::cout << '\n';
        level.swap(out);
    }
    require(level.empty(), "further debt");
    std::cout << "high continuations scanned " << trials << '\n';
    if (r == 12) {
        for (int x = 160; x <= 173; ++x) {
            require(rim[x] == (x == 162 || x == 164), "rim maximum");
            int F = 115+W[346-x][5]+rim[x];
            require(F == 55+(5*(x-5)+3)/14-57, "aligned");
        }
        std::cout << "aligned on all 14 nodes\n";
    }
}
