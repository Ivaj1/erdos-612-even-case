// Append to the integer interval solver tools/odd/strip/grid.cpp.
// Store the rightmost active x and one reverse difference per active x.
// Inactive suffixes, coordinate arrays and transition lists are absent.
int main(int argc,char **argv) {
    if(argc!=3)return 2;
    int a=stoi(argv[1]),b=stoi(argv[2]);
    if(a<193 || b<a || b>458)return 2;
    Grid g(a,b);
    int sweeps=g.solve();
    g.verify();
    int shift=85*a/100,range=shift+43*a/100;
    cerr<<a<<','<<b<<','<<g.cells<<','<<g.strips<<','<<g.tests<<','<<sweeps<<','<<shift<<','<<range<<"\n";
    for(int z=1;z<14*b;++z){
        int n=max(0,min({14*b-10-z,27*b-10-2*z,(27*b-10-z)/2}));
        cout.put(char(n&255));cout.put(char(n>>8));
        int prev=0;
        for(int i=n;i>0;--i){
            auto &row=g.rows[g.E+i-z];
            assert(row.first<=z && z<=row.last);
            int v=*row.at(z);
            int e=shift+v-prev;
            assert(0<=e && e<=range);
            cout.put(char(e&255));
            if(range>255)cout.put(char(e>>8));
            prev=v;
        }
    }
    return cout?0:1;
}
