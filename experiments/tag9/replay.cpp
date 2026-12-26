// Independent literal queue check. Build with g++ -O3 -std=c++17.
// Usage: ./replay examples/twice.txt 10000000000
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
struct Queue {
    vector<unsigned char> q = vector<unsigned char>(1<<20);
    U head=0, n=0;
    unsigned char at(U i) const {return q[(head+i)&(q.size()-1)];}
    void append(unsigned char c){
        if(n==q.size()){
            vector<unsigned char> w(2*n);
            for(U j=0;j<n;++j)w[j]=at(j);
            q.swap(w); head=0;
        }
        q[(head+n++)&(q.size()-1)]=c;
    }
    int decode() const {
        vector<U> g;
        U m=0;
        for(U i=0;i<n;++i){
            if(at(i)=='a')++m;
            if(at(i)=='A'&&m){g.push_back(m);m=0;}
        }
        if(g.size()<4 || g.size()%2 || g[0]!=20)return -1;
        for(U i=2;i<g.size();++i)if(g[i]!=10)return -1;
        if(g[1]%5)return -1;
        U j=g[1]/5;
        if(j<64 || (j&(j-1)))return -1;
        int e=__builtin_ctzll(j);
        if((e-6)%4)return -1;
        return __builtin_ctzll((e-6)/4+2);
    }
};
int main(int argc,char** argv){
    if(argc!=3)throw runtime_error("input and step limit required");
    array<string,256> p;
    p['A']="dvddevezeyey";p['d']="G";p['G']="AAevevevev";
    p['v']="y";p['y']="z";p['z']="e";p['e']="";
    p['a']="b";p['b']="aeaeaeaeza";
    array<int,256> hidden{},diff{};
    for(auto c:string("dGb"))hidden[c]=1;
    for(int c=0;c<256;++c){
        diff[c]=-hidden[c];
        for(auto d:p[c])diff[c]+=hidden[d];
    }
    ifstream f(argv[1]);
    string w;
    if(!(f>>w))throw runtime_error("read failure");
    U limit=stoull(argv[2]);
    Queue q;
    int64_t h=0;
    for(auto c:w){
        if(string("AdGvyzeab").find(c)==string::npos)throw runtime_error("bad letter");
        q.append(c);h+=hidden[c];
    }
    U t=0,peak=q.n;
    for(;;){
        if(!h && q.n && q.at(0)=='A'){
            int y=q.decode();
            if(y>=0)cout<<argv[1]<<" report "<<y<<" at "<<t<<endl;
        }
        if(q.n<2 || t==limit)break;
        unsigned char x=q.at(0),y=q.at(1);
        h+=diff[x]-hidden[y];
        q.n-=2;q.head+=2;
        for(auto c:p[x])q.append(c);
        ++t;peak=max(peak,q.n);
    }
    cout<<argv[1]<<" steps "<<t<<" peak "<<peak<<" length "<<q.n;
    if(q.n==1)cout<<" final "<<q.at(0);
    cout<<endl;
}
