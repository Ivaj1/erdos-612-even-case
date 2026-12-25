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
    if(argc!=4)return 1;
    if (!(cin>>t>>n>>U>>R>>D>>L) || t<3 || t>12 || n<=0 || n>1000 ||
        U<=t || U>80 || D<1 || D>65535 || L<1 || L>D || R<2 || R>10000000)
        throw runtime_error("invalid parameters");
    const int H=atoi(argv[1]), X=atoi(argv[2]), longStep=atoi(argv[3]);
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
            return x<=0 || 3*r*x<=1LL*H*(n*z-3*a);
        };
        vector<Edge> edges;
        for(int j=0;j<n;++j) for(int l=0;l<2*n-1-2*j;++l){
            int i=n-1-j-l/2-l%2;
            for(int w=1;w<U;++w){
                if(!possible(j,w,1)&&w<t+longStep)continue;
                int u=1;
                if(i>0)while(u<U&&!possible(i*w+j*u+l%2*min(u,w),u*w,w+u))++u;
                cuts[index(j,l,w)]=u;
                if(u==U && w>=t && w<t+longStep)continue;
                int best=(t-w)*slope(j,l);
                for(int a=0;a<=(w==t ? 0 : (w>=t+longStep ? 4 : 2));++a){
                    int f=w>t?l+a:l-a;
                    if(f<0||f>=2*n-1-2*j)break;
                    best=max(best,(t-w)*slope(j,f));
                    edges.push_back({index(i,2*j+l%2,w>=t+longStep?1:u),index(j,f,w),best});
                }
            }
        }
        int peak=0;
        int q=(H+5)/3;
        // Entering from an exterior position. Reserve the last segment
        // at the smaller of the first two slopes on the receiving row.
        for(int j=0;j<n;j++)for(int l=0;l<min(2,2*n-1-2*j);l++){
            int lev=min(slope(j,0),slope(j,min(1,2*n-2-2*j)));
            for(int w=t+q;w<U;w++){
                g[index(j,l,w)]=max(0,X-(w-t)*L-((3+H)*n-1)*(lev-L)/(3*n));
            }
        }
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
            if(!changed)return true;
        }
        return false;
    };
    if(!solve(R))throw runtime_error("no solution");
    cout<<t<<" "<<n<<" "<<U<<" "<<R<<" "<<D<<" "<<L<<"\n";
    for(auto &v:{p,g,cuts}){
        for(int a:v)cout<<a<<" ";
        cout<<"\n";
    }
}
