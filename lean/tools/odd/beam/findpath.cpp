// Search for forced nonzero price differences at unscaled coordinates.
// Use g++ -O3 -std=c++17 findpath.cpp -o /tmp/path
// /tmp/path 197 193 and /tmp/path 549 537 reproduce the two witnesses.
// This is an incomplete search. The actual proof checks the paths in Lean.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
struct Cell {int val=-100000000;short p=0,q=0,w=0;};
int main(int argc,char**argv){
    if(argc!=3)return 2;
    int r=stoi(argv[1]),m=stoi(argv[2]);
    if(m<193 || m>=r || r>549)return 2;
    int M=14*r-10,D=27*r-9;
    vector<Cell> f(size_t(M+1)*(M/2+1));
    auto loc=[&](int x,int L)->Cell&{return f[size_t(L)*(M+1)+x];};
    int best=0,X=0,Z=0;
    for(int x=1;x<=M;x++){
        for(int L=1;L<=x&&x+L<=M&&2*x+L<D;L++){
            auto&a=loc(x,L);
            if(x==L){a.val=0;continue;}
            for(int q=11;q<=20;q++){
                int den=x+L+2*q*r-D;
                if(den<1)continue;
                int mp=max(1,(x*q+den-1)/den);
                for(int p=mp;p<=min(mp+1,19);p++){
                    if(den<=p||p*(den-p)<x*q||L+q-p<=0)continue;
                    int mw=max(1,((L+q-p)*q+den-p-1)/(den-p));
                    for(int w=mw;w<=min(mw+1,q-1);w++){
                        // R < x puts the target earlier in the traversal.
                        int R=x+w-q,z=L+q-p;
                        if(z<1||R<z||R+z>M||2*R+z>=D)continue;
                        int v=loc(R,z).val+r*(27-p-q-w)+q-9;
                        if(v>a.val)a={v,short(p),short(q),short(w)};
                    }
                }
            }
            if((x+L>=14*m-26 || 2*x+L>=27*m-43)&&a.val>best)
                best=a.val,X=x,Z=L;
        }
    }
    if(!best){cerr<<"No witness in this search.\n";return 1;}
    while(X>Z){
        auto [v,p,q,w]=loc(X,Z);
        cout<<X<<" "<<Z<<" "<<p<<" "<<q<<" "<<w<<" "<<v<<"\n";
        X+=w-q;Z+=q-p;
    }
    cout<<X<<" "<<Z<<"\n";
}
