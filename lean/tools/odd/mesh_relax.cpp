// Derive integer correction labels and incoming cutoffs from a vertex grid.
// The generated Lean modules verify every inequality with the kernel.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

using namespace std;
struct Edge { int from, to, gain; };

int main(int argc, char **argv){
    int t,n,U,D,L;
    long long R;
    const bool still=argc==2 && string(argv[1])=="--still";
    if (!(cin>>t>>n>>U>>R>>D>>L) || t<3 || t>12 || n<=0 || n>1000 ||
        U<=t || U>80 || D<1 || D>65535 || L<1 || L>D || R<2 || (!still && R>10000000))
        throw runtime_error("invalid parameters");
    const int H=3*(U-t-2)+1;
    vector<int> p(n*n), g(2*n*n*U), cuts(g.size());
    for (int &a : p) if (!(cin>>a) || a<0 || a>=65536) throw runtime_error("bad vertex");
    auto P=[&](int i,int j){return p[(i%n)*n+(j%n)];};
    auto slope=[&](int j,int l){return D+P(j+l%2,l/2+1)-P(j+l%2,l/2);};
    for(int i=0;i<n;++i)for(int j=0;j<n;++j)
        if(P(i,j)!=P(j,2*n-i-j) || D+P(i,j+1)-P(i,j)<L) throw runtime_error("invalid grid");
    auto index=[&](int i,int l,int u){return (2*n*i+l)*U+u-1;};
    auto solve=[&](long long r){
        fill(g.begin(),g.end(),0);
        fill(cuts.begin(),cuts.end(),0);
        auto possible=[&](int a,int b,int z){
            long long x=3LL*t*a-2LL*n*b;
            return x<=0 || (!still && 3*r*x<=1LL*H*(n*z-3*a));
        };
        vector<Edge> edges;
        for(int j=0;j<n;++j) for(int l=0;l<2*n-1-2*j;++l){
            int i=n-1-j-l/2-l%2;
            for(int w=1;w<U;++w){
                if(!possible(j,w,1))continue;
                int u=1;
                if(i>0)while(u<U&&!possible(i*w+j*u+l%2*min(u,w),u*w,w+u))++u;
                cuts[index(j,l,w)]=u;
                if(u==U && w>=t)continue;
                int best=(t-w)*slope(j,l);
                for(int a=0;a<=(still || w==t ? 0 : 2);++a){
                    int f=w>t?l+a:l-a;
                    if(f<0||f>=2*n-1-2*j)break;
                    best=max(best,(t-w)*slope(j,f));
                    edges.push_back({index(i,2*j+l%2,u),index(j,f,w),best+(still && w!=t ? 1 : 0)});
                }
            }
        }
        int peak=0;
        for(int k=1;k<=500;++k){
            bool changed=false;
            for(int i=0;i<n;++i)for(int l=0;l<2*n-1-2*i;++l)
                for(int a=index(i,l,U-1);a>=index(i,l,1);--a)g[a]=max(g[a],g[a+1]);
            for(const auto &[from,to,gain]:edges){
                int y=g[from]+gain;
                if(y>g[to]){
                    peak=max(peak,y);
                    if(peak>min(65535,(U-t)*L))return false;
                    g[to]=y;
                    changed=true;
                }
            }
            if(!changed){
                cerr<<"r="<<r<<" t="<<t<<" fixed point after "<<k<<" passes, peak "<<peak<<'\n';
                return true;
            }
        }
        return false;
    };
    if(!solve(R))throw runtime_error("no correction found within search limits");
    if(argc==2 && string(argv[1])=="--lower"){
        auto admissible=[&](int r){
            return 3*n*max(t,U-1-t)<=9*t*r+3*H && H*n<=9*t*r+3*H;
        };
        int lo=1;
        while(lo+1<R){
            int m=(lo+R)/2;
            if(admissible(m)&&solve(m))R=m;
            else lo=m;
        }
        if(!solve(R))throw runtime_error("inconsistent relaxation");
    }
    cout<<t<<' '<<n<<' '<<U<<' '<<R<<' '<<D<<' '<<L<<'\n';
    for(auto &xs : {p,g,cuts}){
        for(int x:xs)cout<<x<<' ';
        cout<<'\n';
    }
}
