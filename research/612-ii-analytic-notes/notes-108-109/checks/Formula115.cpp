// Generates an integer function of two widths. No prices read from disk.
// The independent checker uses neither this graph nor a convergence test.
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <utility>
#include <vector>
using namespace std;

int up(int a,int b) { assert(b>0); return a/b+(a%b>0); }
int floor_div(int a,int b) { return -up(-a,b); }
struct Bill { int a,x,q,R,k; };
struct Edge { int from,cost; };

struct Formula {
    int r,t,d,m,n,U,S,h;
    vector<vector<Edge>> rev;
    Formula(int r,int t):r(r),t(t),d((3*r-1)*t),m(r*t),n(2*d),
        U((d-3)/(r-1)),S(3*r-1),h((3*t+1)/2),rev(n*n) {}
    int id(int a,int x) const {
        assert(1<=a && a<=n && 1<=x && x<=n);
        return (a-1)*n+x-1;
    }
    int flip(int i) const { return i%n*n+i/n; }
    void arc(int a,int x,int z,int b,int c) {
        if(max({a,x,z,b})>n || min({a,x,z,b})<1) return;
        rev[id(z,b)].push_back({id(a,x),c});
    }
    // C=2r-count of the high. The free alternative x<=Cp matters.
    int req(int x,int C,int l,int R) const {
        if(!C) return x<=R? x+l: 10*d;
        return max(up(x-R,C),min(up(x,C),up(x+l,C+1)));
    }
    template<class Fn> void highs(Fn f) const {
        for(int q=1;q<=U;q++)
          for(int y=r*q+1;y<=min(2*r*q,d+q-2);y++){
            int C=2*r-up(y,q),s=(2*r-C)*q-y,T=d+q-y;
            if(!C && T>s) continue;
            for(int x=1;x<T;x++) {
                int z=T-x;
                int p=max(q+1-z,req(x,C,q-s,s));
                int w=max(q+1-x,req(z,C,q-s,s));
                f(x,y,z,q,C,s,p,w);
            }
          }
    }
    void graph() {
        for(int a=1;a<=n;a++) for(int x=1;x<=n;x++){
            arc(a,x,a+1,x,1); arc(a,x,a-1,x,0);
            arc(a,x,a,x+1,0); arc(a,x,a,x-1,1);
            arc(a,x,x,max(1,d+up(x,r)-a-x),x-m);
        }
        highs([&](int x,int,int z,int q,int C,int s,int p,int w){
            int e=x+z-C*(p+w)-s;
            int b=e>0? up(e,C):0;
            for(int i=0;i<=b;i++) arc(z-q+p+i,x,z,x-q+w+b-i,q-t);
        });
    }
    // Synchronous Bellman minimum for at most n edges. Only nodes whose
    // value strictly decreased in the last round can improve an edge.
    vector<int> close(vector<int> v,int scale) const {
        vector<pair<int,int>> now,next;
        for(int i=0;i<n*n;i++) now.push_back({i,v[i]});
        vector<char> seen(n*n);
        for(int pass=0;pass<n && !now.empty();pass++){
            for(auto [i,f]:now) for(auto [j,c]:rev[i]) {
                int a=f+scale*c;
                if(v[j]>a){
                    v[j]=a;
                    if(!seen[j]) { seen[j]=true;next.push_back({j,0}); }
                }
            }
            for(auto &e:next) { e.second=v[e.first];seen[e.first]=false; }
            now.swap(next);next.clear();
        }
        return v;
    }
    vector<int> initial() const {
        vector<int> v(n*n),W(n*n);
        for(int i=0;i<n*n;i++) v[i]=r*(i%n-i/n);
        v=close(move(v),S);
        for(int i=0;i<n*n;i++) W[i]=floor_div(v[i]-v[flip(i)]+S,2*S);
        return W;
    }
    vector<Bill> first(const vector<int>& W) const {
        vector<Bill> V;
        highs([&](int x,int y,int z,int q,int C,int s,int p,int){
            for(;;p++){
                int a=z-q+p;
                if(a>n)break;
                int k=W[id(a,x)]-W[id(y,z)]-x-y+2*m;
                if(k<=0) break;
                V.push_back({y,z,q,s-max(0,x-C*p),k});
                if(!C || x<=C*p)break;
            }
        });
        return V;
    }
    int start(Bill u) const {
        auto [a,x,q,R,k]=u;
        int C=2*r-up(a,q);
        return max(a+x+1-d,req(x,C,a-(2*r-C-1)*q,R));
    }
    vector<Bill> next(const vector<int>& W,const vector<Bill>& V) const {
        vector<Bill> out;
        for(Bill v:V) {
            auto [a,x,g,R,k]=v;
            for(int p=start(v);p<=d+U;p++){
                int y=d+p-a-x;
                if(y>d+U-2 || k+W[id(a,x)]-W[id(x,y)]-x+m<=-h)break;
                int e=up(x,p),L=e*p-x-max(0,a-(2*r-e)*g);
                assert(e<=r && L>=0);
                int q0=max(x+y+1-d,req(y,2*r-e,x-(e-1)*p,L));
                for(int q=q0;q<=(y-1)/r && q<=U;q++){
                    int b=d+q-x-y,C=2*r-up(y,q);
                    int j=k+W[id(a,x)]-W[id(y,b)]-x-y+2*m;
                    if(j<=0)break;
                    int s=(2*r-C)*q-y-max(0,x-C*p);
                    assert(C>=0 && s>=0 && y-(2*r-e)*q<=L);
                    if(C || s>=b)out.push_back({y,b,q,s,j});
                }
            }
        }
        return out;
    }
    vector<int> repair(const vector<int>& W) const {
        vector<int> u=W,v(n*n);
        auto V=next(W,first(W));
        for(Bill rec:V) {
            auto [a,x,q,R,k]=rec;
            int b=d+start(rec)-a-x;
            if(b<=n)u[id(x,b)]=max(u[id(x,b)],k+W[id(a,x)]-x+m);
        }
        for(int i=0;i<n*n;i++)v[i]=-u[flip(i)];
        v=close(move(v),1);
        for(int i=0;i<n*n;i++)u[i]=-v[flip(i)];
        return u;
    }
};

int main(int argc,char**argv){
    assert(argc==3);
    int r=atoi(argv[1]), t=atoi(argv[2]);
    assert((r==12 && t==10) || ((r==16||r==30) && t==9));
    Formula F(r,t);
    F.graph();auto W=F.initial();
    for(int round=0;round<=2;round++){
        if(round)W=F.repair(W);
        for(int i=0;i<F.n*F.n;i++)cout<<W[i]<<((i+1)%F.n?' ':'\n');
    }
}
