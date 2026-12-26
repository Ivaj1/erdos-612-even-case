// Append to the Grid implementation in tools/odd/strip/grid.cpp.
// Export one common price and one activity bit at each entry.
int main(int argc,char **argv) {
    if(argc!=3)return 2;
    int a=stoi(argv[1]), b=stoi(argv[2]);
    if(a<193 || b<a || b>205)return 2;
    Grid g(a,b);
    int sweeps=g.solve();
    g.verify();
    cerr<<a<<","<<b<<","<<g.cells<<","<<g.strips<<","<<g.tests<<","<<sweeps<<"\n";
    int W=14*b;
    vector<char> line(3*W);
    for(int z=0;z<W;++z) {
        for(int x=0;x<W;++x) {
            bool ok=0<x && 0<z && x+z+9<14*b && max(2*x+z,x+2*z)<27*b-9;
            int price=0;
            if(ok) {
                auto &r=g.rows[g.E+x-z];
                assert(r.first<=z && z<=r.last);
                price=*r.at(z);
            }
            assert(-131072<=price && price<131072);
            unsigned v=131072+price+(ok?(1u<<23):0);
            for(int j=0;j<3;++j)line[3*x+j]=static_cast<char>((v>>(8*j))&255);
        }
        cout.write(line.data(),line.size());
    }
    return cout?0:1;
}
