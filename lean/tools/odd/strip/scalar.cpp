// Second implementation for a small block. Read plain prices. Scan the
// front of StripFront.Block at individual (x,z,q), without skipping any
// test by the gradient, or batching consecutive cells. C++17.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
#include <string>
#ifdef NDEBUG
#error Assertions required
#endif
using namespace std;

int main(int argc, char **argv){
    if(argc!=3)return 2;
    int a=stoi(argv[1]), b=stoi(argv[2]);
    if(a<193||b>400||a>b)return 2;
    ios_base::sync_with_stdio(false);
    cin.tie(nullptr);
    int d=9*(3*b-1);
    auto lit=[&](int i,int j){
        return i>=1&&j>=1&&i+j+9<14*b&&2*i+j<d&&i+2*j<d;
    };
    vector<vector<int>> v(d/2+3,vector<int>(d/2+3));
    long long count=0,steps=0;
    for(int u=-d/2;u<=d/2;u++)
        for(int L=max(1,1-u);lit(u+L,L);L++){
            if(!(cin>>v[u+L][L]))return 2;
            count++;
        }
    cin>>ws;
    if(!cin.eof())return 2;
    for(int x=1;x<=d/2+1;x++)
        for(int L=1;L<=d/2+1;L++){
            int h=v[x][L], D=27*a-9;
            int dep=min({28*a-18-2*(x+L),D-2*x-L,D-x-2*L});
            assert(16LL*abs((long long)h)<=a*max(0,dep-34));
        }
    for(int x=1;x<=d/2;x++)
        for(int z=1;z<=d/2;z++){
            int m=v[x+1][z]-v[x][z], n=v[x][z]-v[x][z+1];
            assert(100*min(m,n)>=-43*a&&100*max(m,n)<=85*a);
            assert(100*(v[x][z+1]-v[x+1][z])<=23*a);
            for(int q=7;q<=36;q++){
                int k=(q<=13?a:b);
                int den=2*k*q+x+z+9-(27*k+q);
                if(den<=0)continue;
                int p0=max({1,q+1-z,1+(x*q-1)/den});
                int w0=max({1,q+1-x,1+(z*q-1)/den});
                int sum=max(p0+w0,q<=13?28-q:0);
                for(int p=p0;p<=109&&p<=sum-w0;p++){
                    int w=sum-p;
                    if(w>109)continue;
                    int L=z+p-q,R=x+w-q;
                    if(!lit(x,L)||!lit(z,R))continue;
                    assert(v[R][z]-v[x][L]+max(0,q-9)<=a*(p+q+w-27));
                    steps++;
                }
            }
        }
    cout<<a<<".."<<b<<" scalar checks passed on "<<count<<" prices and "<<steps<<" front inequalities.\n";
}
