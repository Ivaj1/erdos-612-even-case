// Exploratory search only. Read the v5 ribbons, keep just the widths and
// rescale. Vary each width independently in a band around the result.
// A transition of the window of four widths checks the fifth width.
// No output of this program is used by a Lean proof.
#include <algorithm>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using std::vector;

struct Search {
    int r, t, n, radius, d, K, states;
    vector<int> a;
    Search(int r0, int t0, int n0, int b, const vector<int> &width)
        : r(r0), t(t0), n(n0), radius(b), d(t*(3*r-1)), K(2*b+1),
          states(K*K*K*K), a(width) {}
    bool step(int v,int x,int y,int z,int h) const {
        int p=v+x+y-d, q=x+y+z-d, w=y+z+h-d;
        if (std::min({v,x,y,z,h,p,q,w})<1) return false;
        int m=(y-1)/q+1, b=2*r-m;
        return b>=0 && y+std::max(0,x-b*p)+std::max(0,z-b*w)<=m*q;
    }
    void run() const {
        const int inf=1000000000;
        vector<int> old(states), cur(states), next(states);
        vector<vector<int>> idx(n);
        long long edges=0;
        for(int i=0;i<n;i++) {
            const int A=a[i]-radius,B=a[(i+1)%n]-radius,C=a[(i+2)%n]-radius;
            const int D=a[(i+3)%n]-radius,E=a[(i+4)%n]-radius;
            for(int j=0;j<states;j++) {
                int v=A+j/(K*K*K),x=B+j/(K*K)%K,y=C+j/K%K,z=D+j%K;
                if (v+x+y<=d || x+y+z<=d) continue;
                for(int e=0;e<K;e++)
                    if(step(v,x,y,z,E+e)) idx[i].push_back(K*j+e);
            }
            edges+=idx[i].size();
        }
        if(radius==0) {
            if(edges!=n || std::accumulate(a.begin(),a.end(),0)>=n*r*t)
                throw std::runtime_error("failed a negative control");
            std::cout<<','<<edges<<",0,negative_control\n";
            return;
        }
        for(int run=1;run<=32;run++) {
            cur=old;
            for(int i=0;i<n;i++) {
                std::fill(next.begin(),next.end(),inf);
                for(int e:idx[i]) {
                    int s=e/K,dst=e%states;
                    if(cur[s]!=inf)
                        next[dst]=std::min(next[dst],cur[s]+a[i]+s/(K*K*K)-radius-r*t);
                }
                cur.swap(next);
            }
            bool fixed=true;
            for(int j=0;j<states;j++) if(cur[j]<old[j]) {
                fixed=false;
                old[j]=cur[j];
            }
            if(fixed || run==32) {
                std::cout<<','<<edges<<','<<run<<','<<(fixed?"stable":"unresolved")<<'\n';
                break;
            }
        }
    }
};

int main(int argc,char** argv) {
    if(argc!=2) throw std::runtime_error("usage: motif radius < ribbons.txt");
    int b=std::stoi(argv[1]);
    if(b<0 || b>4) throw std::runtime_error("use radius 0 to 4");
    int r0,t0,n;
    std::cout<<"source_r,source_t,n,r,t,radius,edges,passes,result\n";
    while(std::cin>>r0>>t0>>n) {
        if(r0<2 || r0>100 || t0<1 || t0>30 || n<1 || n>2000)
            throw std::runtime_error("outside the input range");
        vector<int> a(n);
        for(int &x:a) {
            if(!(std::cin>>x) || x<0) throw std::runtime_error("unexpected input");
            x%=4096;
        }
        for(int t : b==0 ? vector<int>{t0} : vector<int>{9,8}) {
            int r=b==0 ? r0 : std::max(17,r0);
            vector<int> w(n);
            for(int i=0;i<n;i++) w[i]=(a[i]*r*t+r0*t0/2)/(r0*t0);
            std::cout<<r0<<','<<t0<<','<<n<<','<<r<<','<<t<<','<<b;
            Search(r,t,n,b,w).run();
        }
    }
}
