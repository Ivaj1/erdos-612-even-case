// Adapted from shear.cpp. Build integer coupons on the existing Joint chart and recheck every active pair.
// This program is not a Lean proof. It makes no calls to the LP solver.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using namespace std;
using Z = int64_t;
constexpr int N = 2848, U = 36, D = 65536, L = 33423;
constexpr int shift = 8388608;
int t, Q, R;
Z cap(Z b, Z z, Z v) {
  const Z J = Q+36, H = 3*(J+36)+1;
  return max(2*N*b/(3*t),
    (6*N*Z(R)*b + N*H*z + 3*N*J*v)/(9*Z(t)*R + 3*H));
}
Z both(int u, int w) { return cap(u*w, u+w, max(u,w)); }
Z budget;
Z bonus(int w) {
  Z loss = budget - (w - t) * Z(w > t ? L : 131071);
  return (loss * abs(w - t) + Q - 1) / Q;
}
constexpr int unset = -1;
using Three = array<int, 3>;
struct Tile {
  Three base;
  int s;
  Three v;
};
vector<int> heights((N + 1) * (N + 1), unset);
vector<int> owner(2 * N * N, unset);
Z least = 3 * D, greatest = 0, peak = 0, active = 0;
int passes = 0, tiles = 0;
array<int, 5> histogram{};
void check(bool p, const char *message) {
  if (!p)
    throw runtime_error(message);
}
int &value(int i, int j) { return heights.at(i * (N + 1) + j); }
int &label(int i, int j, int s) { return owner.at(2 * (N * i + j) + s); }

// A leaf has coordinates h*a_j through h*(a_j+1) inclusive.
// The vertex indexed by j differs from the other two in coordinate j.
void include(const Tile &a, int h, int id) {
  auto [i, j, k] = a.base;
  for (int x = 0; x <= h; x++)
    for (int y = 0; y <= h; y++) {
      int z = (1 + a.s) * h - x - y;
      if (z < 0 || z > h)
        continue;
      Three q{x, y, z};
      Z w = 0;
      for (int b = 0; b < 3; b++)
        w += Z(a.s ? h - q[b] : q[b]) * a.v[b];
      check(w % h == 0, "fractional height");
      int &u = value(i * h + x, j * h + y);
      check(u == unset || u == shift + w / h, "discontinuous heights");
      u = shift + w / h;
    }
  for (int x = 0; x < h; x++)
    for (int y = 0; y < h; y++)
      for (int b = 0; b <= 1; b++) {
        int z = (1 + a.s) * h - 1 - b - x - y;
        if (z < 0 || z >= h)
          continue;
        int &u = label(i * h + x, j * h + y, b);
        check(u == unset, "overlapping leaves");
        u = id;
        // The fine rise for the middle coordinate is the leaf rise.
        const Z rise = D + Z(1 - 2 * a.s) * (a.v[2] - a.v[0]) / h;
        check(rise == D + value(j * h + y + b, k * h + z + 1) -
                          value(j * h + y + b, k * h + z) ||
                  value(j * h + y + b, k * h + z + 1) == unset ||
                  value(j * h + y + b, k * h + z) == unset,
              "cyclic slope conflict");
        const int I = i * h + x, J = j * h + y;
        check(rise == D + value(I, J + b) - value(I + 1, J + b),
              "wrong interpolated rise");
      }
}

// Solve for corrections by relaxation. Then scan every pair afresh.
void verify(const Tile &a, int h, bool emit = false) {
  array<array<Z, U + 1>, 3> g{};
  array<Z, 3> slope{};
  array<array<int, U + 1>, 3> cut{};
  for (int b = 0; b < 3; b++) {
    int prev = (b + 2) % 3, next = (b + 1) % 3;
    Z d = Z(1 - 2 * a.s) * (a.v[next] - a.v[prev]);
    check(d % h == 0, "nonintegral slope");
    slope[b] = D + d / h;
    check(L <= slope[b] && slope[b] < 2 * D, "slope outside bounds");
    least = min(least, slope[b]);
    greatest = max(greatest, slope[b]);
    int i = a.base[prev], j = a.base[b];
    for (int w = 1; w < U; w++) {
      if (j*h > cap(w,1,1))
        continue;
      int u = 1;
      while (u < U && (i*w+j*u+a.s*min(u,w))*h > both(u,w))
        ++u;
      cut[b][w] = u;
    }
  }
  // Two ranges, one for the target label and one after adding
  // the signed slope cost. The spacing is paid from the row estimate.
  int J=t==9?13200:1160, bias=t==9?131000:105000, P=t==9?64000:76000;
  int hi[3][U]{},lo[3][U]{};
  for (int b=0;b<3;b++) {
    int i=a.base[(b+2)%3]*h, k=a.base[(b+1)%3]*h;
    for (int w=1;w<U;w++) {
      int d=w-t;
      hi[b][w]=budget;
      if (!d || !cut[b][w]) continue;
      int rate=d<0?(t==9?220:200):0;
      int M=3*J*bonus(w)/(2*abs(d))+(d<0?-bias:bias)-100-rate;
      int Y=budget+bonus(w);
      int W=d<0?Y+M-d*L:max(2*M,Y+M-d*P);
      int dx=min(d,18)*slope[b]+max(0,d-18)*L;
      int upper=W+rate*(k-i-h);
      int lower=2*Y-W-2*dx+rate*(k+h-i);
      if (d>0 && W>2*M) {
        upper=min(upper,2*Y+2*M-W-2*dx);
        lower=max(lower,W-2*M);
      }
      check(upper>=0,"negative upper cap");
      hi[b][w]=min(hi[b][w],upper/2);
      lo[b][w]=max(0,(lower+1)/2);
      g[b][w]=lo[b][w];
    }
  }
  for(int it=0;;it++){
    check(it<120,"no fixed point");
    bool changed=false;
    for(int b=0;b<3;b++)for(int w=U-1;w>=1;--w){
      int u=cut[b][w];
      if(!u)continue;
      auto &prev=g[(b+2)%3];
      Z v=*max_element(prev.begin()+u,prev.end())+(t-w)*slope[b]+bonus(w);
      if(v>g[b][w])g[b][w]=v,changed=true;
    }
    if(!changed){passes=max(passes,it);break;}
  }
  for(int b=0;b<3;b++)for(int w=1;w<U;w++){
    int i=a.base[(b+2)%3]*h;
    peak=max(peak,g[b][w]);
    check(g[b][w]>=0 && g[b][w]<=budget,"budget");
    if(!cut[b][w])continue;
    check(lo[b][w]<=g[b][w]&&g[b][w]<=hi[b][w],"band");
    for(int u=1;u<=U;u++) {
      if(u<U && i*w+a.base[b]*h*u+h*a.s*min(u,w)>both(u,w))continue;
      check(g[(b+2)%3][u]+bonus(w)+(t-w)*slope[b]<=g[b][w],"edge");
      ++active;
    }
  }
  if (emit) {
    for (auto v : slope)
      cout << v << " ";
    for (auto &row : g)
      for (int j = 1; j < U; j++)
        cout << row[j] << " ";
    cout << "\n";
  }
}

int main(int argc, char **argv) {
  const bool emit = argc == 2 && string(argv[1]) == "--labels";
  int root, n, den, m;
  check(bool(cin >> root >> n >> den >> m >> t >> Q >> R), "header missing");
  check(root == 178 && n == N && den == D && 0 < m && m <= N*N && (t == 8 || t == 9) && 2000 <= Q && Q <= 200000 && 1 < R && R <= 50000000,
        "unexpected parameters");
  budget = (U-t)*L;
  for (int id = 0; id < m; id++) {
    Tile a;
    for (auto &i : a.base)
      check(bool(cin >> i) && i >= 0 && i < N, "invalid index");
    check(is_sorted(a.base.begin(), a.base.end()), "order");
    check(bool(cin >> a.s) && (a.s == 0 || a.s == 1), "orientation");
    for (auto &z : a.v)
      check(bool(cin >> z) && -shift < z && z < shift, "invalid vertex");
    int r = a.base[0] + a.base[1] + a.base[2] + 1 + a.s;
    check(N % r == 0 && r % root == 0, "non-dyadic leaf");
    int h = N / r, log = 0;
    while ((1 << log) < h)
      ++log;
    ++histogram.at(4 - log);
    Three p{0, 1, 2};
    vector<Tile> orbit;
    do {
      Tile q;
      q.s = a.s;
      int sign = p[1] == (p[0] + 1) % 3 ? 1 : -1;
      for (int b = 0; b < 3; b++) {
        q.base[b] = a.base[p[b]];
        q.v[b] = sign * a.v[p[b]];
      }
      auto old = find_if(orbit.begin(), orbit.end(),
                         [&](Tile x) { return x.base == q.base; });
      if (old != orbit.end()) {
        check(old->v == q.v, "inconsistent reflection");
        continue;
      }
      orbit.push_back(q);
      include(q, h, id);
      ++tiles;
    } while (next_permutation(p.begin(), p.end()));
    // Each call checks the three directed sides.
    verify(a, h, emit);
    // Reflected labels are obtained by the reflection lemma in Lean.
  }
  string extra;
  check(!(cin >> extra), "trailing input");
  for (int i = 0; i <= N; i++)
    for (int j = 0; i + j <= N; j++) {
      int k = N - i - j;
      check(value(i, j) >= 0 && value(i, j) < 2 * shift,
            "hole in vertex table");
      check(value(i, j) == value(j, k), "rotation");
      check(value(i, j) + value(j, i) == 2 * shift, "reflection");
      for (int b = 0; b <= 1 && i + j + b < N; b++) {
        int l = N - i - j - b - 1;
        check(label(i, j, b) != unset, "uncovered triangle");
        check(label(i, j, b) == label(j, l, b), "non-equivariant assignment");
      }
    }
  if (emit)
    return 0;
  cout << "Expanded integer check, t = " << t << ", N = " << N << ", D = " << D
       << ", U = " << U << ", L = " << L << ", Q = " << Q << ", R = " << R << "\n";
  cout << m << " sorted leaves in increasing resolutions";
  for (auto n : histogram)
    cout << " " << n;
  cout << "\n"
       << tiles << " oriented leaves cover " << N * N
       << " unit triangles exactly once\n";
  cout << (N + 1) * (N + 2) / 2
       << " vertices satisfy rotation and reflection, no edge conflicts\n";
  cout << active << " local inequalities, slopes " << least << " through "
       << greatest << ", largest correction " << peak << " of " << budget
       << ", passes " << passes << "\n";
}
