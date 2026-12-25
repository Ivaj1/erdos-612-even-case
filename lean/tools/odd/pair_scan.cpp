// Exploratory construction of a potential for Hex.Scan.Certificate.
// Only generated and kernel-checked Lean proofs settle a graph claim.
// Compile with -DCERTIFICATE to produce the textual input for Table.Four.
#include <algorithm>
#include <climits>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using Value = uint8_t;

#ifdef CERTIFICATE
static char encode(int x) {
    if (x < 0 || x >= 64) throw runtime_error("encoding");
    return char(48 + x + (x >= 44));
}
#endif

int main(int argc, char **argv) {
    if (argc != 4) {
        cerr << "usage: pair_scan r t U\n";
        return 1;
    }
    const int r = stoi(argv[1]), t = stoi(argv[2]), U = stoi(argv[3]);
    if (r < 2 || r > 100 || t < 2 || t > 12 || U < t || U > 244) return 2;
    const int d = t*(3*r-1), N = d+U+1, B = 2*r, M = U+1-t;
    if (1LL*N*N*(U+1) > INT_MAX) return 2;
    const auto idx = [=](int x, int y) { return (x*N+y)*(U+1); };
    // V[x,y,p] upper bounds the debt arriving at (x,y) with previous
    // cap at least p. Extend by zero outside the box and for p > U.
    vector<Value> v(N*N*(U+1)), in_queue(N*N);
    vector<int> queue, previous;
    int peak = 0;
    auto bump = [&](int x, int y, int p, int value) {
        auto row = v.data()+idx(x,y);
        if (value <= row[p]) return;
        if (value > M) {
            cerr << "cap exhausted at " << x << " " << y << " " << p << "\n";
            exit(3);
        }
        if (!in_queue[x*N+y]) {
            queue.push_back(x*N+y);
            in_queue[x*N+y] = 1;
        }
        peak = max(value,peak);
        for (; p > 0 && row[p] < value; --p) row[p] = value;
    };

    // Baseline debt when the incoming potential is zero.
    for (int x = 1; x <= B*(t-1); ++x) {
        for (int y = 1; y < d+t-1-x; ++y) {
            const int p = max((x+B-1)/B, x+y-d+1);
            if (p < t) {
                bump(x,y,p,t-p);
                for (int j = p+1; j < t; ++j) v[idx(x,y)+j] = t-j;
            }
        }
    }

    int iterations = 0;
    long long visits = 0;
    while (!queue.empty()) {
        ++iterations;
        previous.clear();
        previous.swap(queue);
        visits += previous.size();
        for (int j : previous) {
            const int x = j/N, y = j%N;
            in_queue[j] = 0;
            const auto row = v.data()+j*(U+1);
            const int m = max(x+y-d+1,1);
            // Above this interval no positive update is possible.
            const int end = min(U,t+row[m]-1);
            for (int w = max(m,y/B+1); w <= end; ++w) {
                const int p = max(m,(x*w-1)/(B*w-y)+1);
                if (p <= U) bump(y,d+w-x-y,w,t-w+row[p]);
            }
        }
    }

    // Independent final scan including zero rows and the sentinel.
    long long checks = 0;
    for (int x = 1; x < N; ++x) {
        for (int y = 1; x+y < N; ++y) {
            const int m = max(x+y-d+1,1);
            const auto row = v.data()+idx(x,y);
            for (int p = 1; p < U; ++p)
                if (row[p] < row[p+1]) throw runtime_error("monotonicity");
            for (int w = max(m,(y+B-1)/B); w <= U; ++w) {
                const int p = B*w == y ? U+1 : max(m,(x*w-1)/(B*w-y)+1);
                const int source = p > U ? 0 : row[p];
                if (t-w+source > v[idx(y,d+w-x-y)+w]) throw runtime_error("transfer");
                ++checks;
            }
        }
    }
#ifdef CERTIFICATE
    // Same RLE alphabet and coordinate order as generate.cpp.
    cout << "noncomputable def table" << r << "_" << t << " : Table := oddCertificate% "
         << d << " " << B << " " << 2*t << " " << U << " \"\n";
    for (int u = 1; u <= U; ++u) {
        int prev = 0, count = 0;
        for (int y = 0; y < N; ++y) {
            for (int x = 0; x < N; ++x) {
                const int value = v[idx(x,y)+u];
                if (count && (prev != value || count == 64)) {
                    cout << encode(prev) << encode(count-1);
                    count = 0;
                }
                prev = value;
                ++count;
            }
        }
        cout << encode(prev) << encode(count-1) << '\n';
    }
    cout << "\"\n\n";
#else
    cout << r << "," << t << "," << U << "," << peak << "," << iterations << ","
         << visits << "," << checks << "\n";
#endif
}
