#pragma once
// Finite checks for Odd.Catalog. No input height file or search code is needed.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
namespace catalog {
using i64 = std::int64_t;
using byte = std::uint8_t;
static void require(bool h, const char *msg) {
    if (!h) throw std::runtime_error(msg);
}
struct Certificate {
    int r,t,U,K,L,T,d,R;
    std::vector<int> H;
    std::vector<byte> G;
    Certificate(int r_, int t_, int u_, int k_, int l_) : r(r_),t(t_),U(u_),K(k_),L(l_) {
        require(2<=r && r<=1024 && 6<=t && t<=9 && t<U && U<=80 &&
                1<=L && L<=K && K<=64 && (U-t)*L<=255,"parameters");
        T=3*r*t;
        d=T-t;
        R=d+U;
        require(i64(R+1)*(R+1)<=400000000 && i64(R+1)*(R+2)/2*U<=6000000000LL,"size");
        H.resize(T*T);
        G.resize(i64(R+1)*(R+2)/2*U);
    }
    int index(int x,int y) const {return x*(R+1)-x*(x-1)/2+y;}
    int height(int x,int y) const {return H[(x%T)*T+y%T];}
    const byte *row(int x,int y) const {return G.data()+i64(index(x,y))*U;}
    i64 verify() const {
        // Cyclic rotation on (Z/T)^2 and a vertical one-step bound.
        for (int x=0;x<T;++x) for (int y=0;y<T;++y) {
            int z=(2*T-x-y)%T;
            int a=H[x*T+y];
            require(0<=a && a<=100000000,"height range");
            require(a==H[y*T+z],"rotation");
            require(i64(a)+L<=i64(H[x*T+(y+1)%T])+K,"rise");
        }
        // G is zero off the triangle and at every cap >= U.
        for(int x=1;x<=R;++x) for(int y=1;x+y<=R;++y) {
            auto g=row(x,y);
            require(g[0]<=(U-t)*L && g[U-1]==0,"correction bounds");
            for(int u=1;u<U;++u) require(g[u-1]>=g[u],"monotonicity");
        }
        i64 checks=0;
        // All legal steps below the cap. Test the smallest legal u.
        // For x>0 the pair condition forces 2*r*w>y.
        for(int x=1;x<R;++x) for(int y=1;x+y<R;++y){
            auto g=row(x,y);
            int a=height(x,y);
            for(int w=std::max(x+y-d+1,y/(2*r)+1);w<U;++w) {
                int z=d+w-x-y, b=2*r*w-y;
                int u=(x*w+b-1)/b;
                int left=a+g[std::min(u,U)-1]+K*t;
                int right=height(y,z)+row(y,z)[w-1]+K*w;
                require(left<=right,"unpaid step");
                ++checks;
            }
        }
        return checks;
    }
    // Simple deterministic fingerprint for comparing regenerated data.
    std::uint64_t fingerprint() const {
        std::uint64_t f=14695981039346656037ULL;
        auto add=[&](unsigned x){ f=(f^x)*1099511628211ULL; };
        for(int a:{r,t,U,K,L})add(a);
        for(int a:H)add(a);
        for(byte a:G)add(a);
        return f;
    }
    void write(std::ostream& os) const {
        os<<"C11 "<<r<<" "<<t<<" "<<U<<" "<<K<<" "<<L<<"\n";
        for(int a:H)for(int k=0;k<32;k+=8)os.put(char((a>>k)&255));
        os.write(reinterpret_cast<const char*>(G.data()),G.size());
        require(bool(os),"certificate write");
    }
};
} // namespace catalog
