// Standalone checker, accepts a serialized certificate on stdin.
#include "check.hpp"
#include <string>
int main(int argc,char **argv) try {
    using namespace catalog;
    std::ios::sync_with_stdio(false);
    int r,t,U,K,L;
    std::string tag;
    require(argc==3 && bool(std::cin>>tag>>r>>t>>U>>K>>L) && tag=="C11" &&
            std::cin.get()=='\n' && r==std::stoi(argv[1]) && t==std::stoi(argv[2]),"header");
    Certificate c(r,t,U,K,L);
    for(int &a:c.H) {
        unsigned x=0;
        for(unsigned i=0;i<32;i+=8) {
            int b=std::cin.get();
            require(b>=0,"height EOF");
            x|=unsigned(b)<<i;
        }
        require(x<=100000000,"height");
        a=int(x);
    }
    std::cin.read(reinterpret_cast<char*>(c.G.data()),c.G.size());
    require(bool(std::cin) && std::cin.peek()==EOF,"correction length");
    auto count=c.verify();
    std::cout<<r<<","<<t<<","<<count<<","<<std::hex<<c.fingerprint()<<"\n";
    return 0;
} catch(const std::exception &e){std::cerr<<e.what()<<"\n";return 1;}
