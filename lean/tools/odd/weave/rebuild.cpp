// Rebuild labels from the fixed adaptive tiling as in credit/rebuild.cpp.
// Check the result independently with verify.cpp before recording it.
// Regenerate V14 from joint{t}.txt and the sparse list of local reserves.
// Geometry and work queue adapted from catalog/linkmake.cpp.
// Use verify.cpp for the independent check.
#include <fstream>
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
int C[U]{};
constexpr int unset = -1;
using Three = array<int, 3>;
struct Tile {
  Three base;
  int s;
  Three v;
};
vector<int> heights((N + 1) * (N + 1), unset);
vector<int> owner(2 * N * N, unset);
int tiles = 0;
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

struct State {
  int j,i,s,h,S,prev,root=-1;
  int G[U+1]={}, cut[U]={};
  int Y[U]={};
  vector<pair<int,int>> ng[2];
  State(const Tile&a,int k,int id):j(a.base[0]),i(a.base[2]),s(a.s),h(k),
     S(D+(1-2*s)*(a.v[1]-a.v[2])/h) {
    int y=j*h+s*(h-1),z=a.base[1]*h;
    check(label(y,z,s)==id,"position");
    root=2*N*y+2*z+s;
    for(int w=1;w<U;++w) if(j*h<=cap(w,1,1)){
      int u=1;
      while(u<U && (i*w+j*u+s*min(u,w))*h>both(u,w)) ++u;
      cut[w]=u;
    }
  }
};
vector<State> st;
int M[U];
// Record both directed neighbours. A common label is used on each leaf.
void prepare(){
 for(auto &a:st) {
  int j=a.root/(2*N), l=a.root%(2*N),i=N-1-j-l/2-l%2;
  a.prev=label(i,j,l%2);
  check(a.S>=L && a.S<2*D && st.at(a.prev).h==a.h,"rotation");
 }
 for(int j=0;j<N;++j)for(int l=0;l<2*(N-j)-1;++l) {
   int i=N-1-j-l/2-l%2;
   int id=owner[j*2*N+l];
   check(st[id].prev==label(i,j,l%2),"rotation index");
   for(int s=1;s<=2 && l+s<2*(N-j)-1;++s){
     int z=owner[j*2*N+l+s]; if(z==id)continue;
     int mid=owner[j*2*N+l+1];
     st[id].ng[1].emplace_back(z,mid);
     st[z].ng[0].emplace_back(id,mid);
   }
 }
 for(auto&a:st)for(auto&v:a.ng) {sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());}
}
// A queue item refers to the transfer centred at this leaf. A change to
// G on leaf b invalidates outgoing transfers centred at its forward rotation.
bool run(int J){
 vector<int> q,next;
 vector<bool> queued(st.size(),true);
 for(int j=0;j<(int)st.size();++j){
   fill_n(st[j].G,U+1,0);q.push_back(j);
 }
 int peak=0;
 long long steps=0;
 for(int it=0;!q.empty();++it){
  steps+=q.size();
  if(it>4000||steps>20000000)return false;
  for(int id:q){
   auto &a=st[id];queued[id]=false;
   auto bump=[&](int i,int w,int v){
     auto &b=st[i];
     if(v<=b.G[w])return;
     if(!queued[st[b.prev].prev])next.push_back(st[b.prev].prev),queued[st[b.prev].prev]=true;
     peak=max(peak,v);
     for(;w>0 && v>b.G[w];--w)b.G[w]=v;
   };
   auto &p=st[a.prev];
   for(int w=U-1;w>0;--w)if(a.cut[w]){
     int d=w-t, e=p.G[a.cut[w]]+C[w];
     if(e+a.Y[w]-d*L<0 && d>0)continue;
     bump(id,w,e+a.Y[w]-d*a.S);
     if(d && e-d*(d>0?L:131071)>M[w])
      for(auto [j,h]:a.ng[d>0]){
        int y=min({a.Y[w],st[h].Y[w],st[j].Y[w]});
        bump(j,w,e-min(d*a.S,d*st[j].S)-M[w]-(J/abs(d)-1)*y);
      }
     if(peak>budget)return false;
   }
  }
  swap(q,next);next.clear();
 }
 cerr<<" peak="<<peak<<" steps="<<steps;return true;
}
int main(int argc, char **argv) try {
  ios::sync_with_stdio(false);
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
      include(q,h,tiles);st.emplace_back(q,h,tiles);
      ++tiles;
    } while (next_permutation(p.begin(), p.end()));

  }
  prepare();
  check(argc==2,"usage: rebuild extras.txt < joint.txt > chart.v14");
  ifstream in(argv[1]);
  int J,T,count;
  check(bool(in>>T>>J>>count) && T==t && 36<=J && J<=600 && count>=0,"plan");
  for(int w=1;w<U;++w)
    check(bool(in>>C[w]>>M[w]) && C[w]>=0 && C[w]<=30000 && M[w]>=0 && M[w]<=2000000,"price");
  for(int q=0;q<count;++q){
    int id,w,y;
    check(bool(in>>id>>w>>y) && 0<=id && id<tiles && 0<w && w<U &&
          0<y && y<65536 && !st[id].Y[w], "invalid reserve");
    st[id].Y[w]=y;
  }
  in>>ws;
  check(in.eof(),"trailing reserve data");
  check(run(J),"search failed");
  cerr<<" cells="<<tiles<<" J="<<J<<"\n";
  cout<<"V14 "<<t<<" "<<J<<" "<<tiles<<"\n";
  auto emit=[](int v,int n){
    for(int i=0;i<n;++i)cout.put(char((v>>(i*8))&255));
  };
  for(const auto &a:st){
    emit(a.j*a.h,2);emit(a.i*a.h,2);emit(a.h,1);emit(a.s,1);
    for(int w=1;w<U;++w)emit(a.G[w],3);
    for(int w=1;w<U;++w)emit(a.Y[w],2);
  }
  check(bool(cout),"write");
  return 0;
} catch (const exception &e) {
  cerr<<e.what()<<"\n";
  return 1;
}
