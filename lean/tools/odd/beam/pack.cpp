// Stream a signed integer block price as triangular horizontal differences.
// Built by pack.py with Grid from strip/grid.cpp.
// The original grid and all reconstructed differences are compared exactly.
// This program is not itself a Lean proof.
struct Bits {
    uint64_t acc=0;
    int k=0;
    vector<unsigned char> data;
    void put(int n, int bits) {
        assert(0<=n && n<(1<<bits));
        acc|=uint64_t(n)<<k;k+=bits;
        while(k>=8){data.push_back(acc&255);acc>>=8;k-=8;}
    }
    void end(){if(k)data.push_back(acc&255);}
    int get(size_t pos,int bits)const{
        unsigned a=0;
        for(int i=0;i<3 && pos/8+i<data.size();++i)
            a|=unsigned(data[pos/8+i])<<(8*i);
        return (a>>(pos%8))&((1u<<bits)-1);
    }
};

int main(int argc,char**argv) {
    if(argc!=3)return 2;
    int a=stoi(argv[1]),b=stoi(argv[2]);
    assert(193<=a && a<=b && b<=549);
    Grid g(a,b);
    int sweeps=g.solve();
    g.verify();
    auto val=[&](int x,int z)->int&{
        auto &row=g.rows[g.E+x-z];
        assert(row.first<=z && z<=row.last);
        return *row.at(z);
    };
    // Only the strict positive-depth half is stored. The diagonal is zero.
    auto stop=[&](int z){return min(14*a-27-z,(27*a-44-z)/2);};
    int bits=1;
    while((1<<bits)<=2*(g.A+g.B))++bits;
    Bits out; size_t n=0;
    for(int z=1;z<stop(z);++z){
        int prev=0;
        for(int x=z+1;x<=stop(z);++x){
            int d=val(x,z)-val(z,x);
            int k=d-prev+2*g.B;
            assert(k>=0 && k<=2*(g.A+g.B));
            out.put(k,bits);prev=d;++n;
        }
    }
    out.end();
    assert(out.data.size()==(n*bits+7)/8);
    size_t read=0;
    for(int z=1;z<=g.H/2;++z){
        int sum=0;
        for(int x=z;x+z<=g.H && 2*x+z<g.d;++x){
            int d=0;
            if(x>z && x<=stop(z)){
                sum+=out.get(read,bits)-2*g.B;read+=bits;d=sum;
            }
            assert(d==val(x,z)-val(z,x));
            assert(-2*g.amount(x-z,z)<=d && d<=2*g.amount(x-z,z));
        }
    }
    assert(read==n*bits);
    cerr<<a<<","<<b<<","<<g.cells<<","<<g.strips<<","<<g.tests<<","<<sweeps
        <<","<<n<<","<<bits<<","<<out.data.size()<<"\n";
    cout.write(reinterpret_cast<const char*>(out.data.data()),out.data.size());
    return cout?0:1;
}
