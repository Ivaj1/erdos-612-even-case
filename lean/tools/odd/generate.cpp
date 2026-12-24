// Optional witness search for Odd/Data*.lean. The proof checks every
// transition, independently of the search shortcuts used here.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

struct Edge {
    int from, to, w, u;
};

// Six-bit alphabet starting at ASCII 48, skipping the Lean escape character.
static char encode(int x) {
    if (x < 0 || x >= 64) throw std::runtime_error("value outside alphabet");
    return static_cast<char>(48 + x + (x >= 44));
}

int main(int argc, char **argv) {
    if (argc != 4) {
        std::cerr << "usage: generate r t U\n";
        return EXIT_FAILURE;
    }
    const int r = std::stoi(argv[1]), t = std::stoi(argv[2]), U = std::stoi(argv[3]);
    if (r < 2 || r > 12 || t < 1 || t > 21 || U < 1 || U > 60)
        throw std::runtime_error("parameters outside the search range");

    const int k = 2*r, d = t*(3*r-1), h = 2*t;
    const int M = 2*(U+1) - h, R = d+U, N = R+1;
    std::vector<int> a(N*N*(U+2));
    auto index = [=](int c, int e) { return (c*N+e)*(U+2); };

    // Find the least possible previous excess u for each (c,e,w).
    // For given c,e, increasing w weakens the restrictions on u.
    // The sentinel U+1 has deficit zero.
    std::vector<Edge> edges;
    for (int c = 1; c < R; ++c) {
        for (int e = 1; c+e < R; ++e) {
            int u = U+1;
            for (int w = std::max({1, c+e-d+1, (e+k-1)/k}); w <= U; ++w) {
                auto possible = [&](int i) {
                    if (c > k*i || c+e >= d+i) return false;
                    if (i >= w) return c+e + ((e+w-1)/w)*(i-w) <= k*i;
                    return c+e + ((c+i-1)/i)*(w-i) <= k*w;
                };
                while (u > 1 && possible(u-1)) --u;
                edges.push_back({index(c,e), index(e,d+w-c-e), w, u});
            }
        }
    }

    int peak = 0, iterations = 0;
    bool changed = true;
    while (changed) {
        ++iterations;
        changed = false;
        // Suffix maxima allow a single lookup for all eligible predecessors.
        for (int c = 1; c < R; ++c) {
            for (int e = 1; c+e < R; ++e) {
                const int start = index(c,e);
                for (int i = start+U-1; i > start; --i)
                    a[i] = std::max(a[i], a[i+1]);
            }
        }
        for (const auto &[from, to, w, u] : edges) {
            const int debt = a[from+u] + h - 2*w;
            if (a[to+w] < debt) {
                a[to+w] = debt;
                peak = std::max(peak, debt);
                changed = true;
            }
        }
        if (peak > M) { std::cerr << "r=" << r << " t=" << t << " U=" << U << " over cap\n"; return 1; }
    }
    std::cerr << "r=" << r << " t=" << t << " U=" << U << " M=" << M
              << " peak=" << peak << " iterations=" << iterations << '\n';

    // Order within each line is c + N*e. Store (value, length - 1) pairs.
    std::cout << "noncomputable def table" << r << "_" << t
              << " : Table := oddCertificate% " << d << " " << k << " " << h << " " << U << " \"\n";
    for (int u = 1; u <= U; ++u) {
        int prev = 0, count = 0;
        for (int e = 0; e < N; ++e) {
            for (int c = 0; c < N; ++c) {
                const int value = a[index(c,e)+u];
                if (count && (prev != value || count == 64)) {
                    std::cout << encode(prev/2) << encode(count-1);
                    count = 0;
                }
                prev = value;
                ++count;
            }
        }
        std::cout << encode(prev/2) << encode(count-1) << '\n';
    }
    std::cout << "\"\n\n";
}
