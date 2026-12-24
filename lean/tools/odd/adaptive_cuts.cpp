// Six-step separation for the optional adaptive search. This only produces
// floating point constraints. The separate integer checker and Lean proof
// make no assumption about these cuts or their completeness.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
struct Cell {
  int i, j, k;
};
struct Pt {
  double x, y;
};
struct Plane {
  int a, b;
  double c;
  double slack(Pt q) const { return a * q.x + b * q.y - c; }
};
struct Row {
  int a, b, c, d, co1, co2;
  double rhs;
};
int n, t, U;
double eps, F;
struct D {
  double val;
  int v, w;
};
D mat[65][65];
int wz[65];
int vx[65], wy[65];
double c[3][65];

vector<Row> rows;
int cid;
int getCut(int i, int j, int s, int u) {
  if (u == U)
    return 1;
  int a = 1, b = U;
  while (a < b) {
    int v = (a + b) / 2;
    if (3 * t * (v * i + j * u + s * min(u, v)) <= 2 * n * u * v)
      b = v;
    else
      a = v + 1;
  }
  return a;
}
// Compute a minimum-cost six-step walk using suffix minima. The two
// appearances of the first coordinate have excesses u and k. The
// coefficients of the third rise use the identity x+y+z=3.
Plane worst(Pt p) {

  double q[] = {p.x, p.y, 3. - p.x - p.y};
  for (int h = 0; h < 3; h++)
    for (int u = 1; u <= U; u++)
      c[h][u] = u == U ? (U - t) * F : (u - t) * q[h] - (u != t ? eps : 0.);
  for (int v = U; v >= 1; --v) {
    D best = {1.e30, 0, 0};
    for (int w = U; w >= 1; --w) {
      if (w >= wy[v]) {
        double z = c[1][v] + c[2][w];
        if (z < best.val)
          best = {z, v, w};
      }
      mat[v][w] =
          (v < U && mat[v + 1][w].val < best.val) ? mat[v + 1][w] : best;
    }
  }
  double best = 1.e30;
  int first = 0, last = 0;
  for (int u = 1; u <= U; u++)
    for (int k = 1; k <= u; k++) {
      double z =
          c[0][u] + c[0][k] + mat[vx[u]][wz[k]].val + mat[vx[k]][wz[u]].val;
      if (z < best)
        best = z, first = u, last = k;
    }
  D one = mat[vx[first]][wz[last]], two = mat[vx[last]][wz[first]];
  int s[] = {first, one.v, one.w, last, two.v, two.w};
  int a[3] = {};
  double target = 0;
  for (int h = 0; h < 6; h++) {
    if (s[h] == U)
      target -= (U - t) * F;
    else {
      a[h % 3] += s[h] - t;
      if (s[h] != t)
        target += eps;
    }
  }
  Plane ans{a[0] - a[2], a[1] - a[2], target - 3 * a[2]};
  if (abs(ans.slack(p) - best) > 1.e-6)
    abort();
  return ans;
}
vector<Plane> planes;
// Clip the initial polygon x,y,z >= F. Export the supporting half
// spaces after no violation remains at the surviving vertices.
bool process(Cell p, int s) {
  for (int i = 1; i <= U; i++) {
    vx[i] = getCut(p.i, p.j, s, i);
    wy[i] = getCut(p.j, p.k, s, i);
    wz[i] = getCut(p.i, p.k, s, i);
  }
  vx[U] = max(1, (3 * t * p.j + 2 * n - 1) / (2 * n));
  wy[U] = max(1, (3 * t * p.k + 2 * n - 1) / (2 * n));
  wz[U] = 1;
  vector<Pt> poly = {{F, F}, {3 - 2 * F, F}, {F, 3 - 2 * F}}, next;
  planes = {{1, 0, F}, {0, 1, F}, {-1, -1, F - 3}};
  for (int it = 0; it < 200; it++) {
    bool cut = false;
    for (Pt q : poly) {
      Plane l = worst(q);
      if (l.slack(q) >= -1.e-7)
        continue;
      planes.push_back(l);
      next.clear();
      Pt a = poly.back();
      for (Pt b : poly) {
        double va = l.slack(a), vb = l.slack(b);
        if ((va < 0) != (vb < 0)) {
          double f = va / (va - vb);
          next.push_back({a.x + (b.x - a.x) * f, a.y + (b.y - a.y) * f});
        }
        if (vb >= 0)
          next.push_back(b);
        a = b;
      }
      poly.swap(next);
      cut = true;
      break;
    }
    if (poly.empty())
      return false;
    if (!cut) {
      for (auto l : planes) {
        int q = 0;
        for (auto u : poly)
          if (l.slack(u) < 1.e-6)
            ++q;
        if (q >= 2)
          rows.push_back({cid, 0, 0, 0, l.a, l.b, l.a + l.b - l.c});
      }
      return true;
    }
  }
  abort();
}
int main(int argc, char **argv) {
  if (argc != 1)
    return 1;
  (void)argv;
  t = 9;
  U = 46;
  eps = .00004;
  F = .49;
  static_assert(sizeof(Row) == 32);
  assert(U <= 64);
  int i, j, k, s;
  while (cin >> cid >> i >> j >> k >> s) {
    if (i < 0 || j < i || k < j || k > 5696 || (s != 0 && s != 1))
      return 1;
    n = i + j + k + 1 + s;
    Cell p{i, j, k};
    if (!process(p, s)) {
      cerr << "no local " << i << " " << j << " " << k << " " << s << endl;
      return 1;
    }
  }
  fwrite(rows.data(), sizeof(Row), rows.size(), stdout);
}
