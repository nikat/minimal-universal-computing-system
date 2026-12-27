// Run literal steps. Count occurrences only to filter impossible decoder hits.
#include <algorithm>
#include <array>
#include <deque>
#include <iostream>
#include <string>
#include <stdexcept>
#include <cstdint>
using namespace std;
using N=uint64_t;
int decoder(const deque<char>& w,const array<N,256>& counts) {
    if(counts['a']!=2||counts['b']||counts['c']||counts['d'])return -1;
    N n=w.size();
    if(n<4 || n&(n-1) || w[0]!='a'||w[1]!='a')return -1;
    for(N i=2;i<n;++i)if(w[i]!=(i%2?'f':'e'))return -1;
    return __builtin_ctzll(n)-2;
}
int main(int argc,char** argv){
    if(argc!=4)throw runtime_error("usage: ./replay x y limit");
    N x=stoull(argv[1]),y=stoull(argv[2]),limit=stoull(argv[3]);
    deque<char> w;
    array<string,256> p;
    p['a']="bc";p['b']="a";p['c']="aaaaa";
    p['d']="ef";p['e']="d";p['f']="dddd";
    array<N,256> counts{};
    auto append=[&](unsigned char c){w.push_back(c);++counts[c];};
    auto pop=[&](){auto c=w.front();w.pop_front();--counts[(unsigned char)c];return c;};
    for(N i=0;i<x;i++)append('a');
    for(N i=0;i<y;i++){append('e');append('f');}
    N t=0,peak=w.size();
    cout<<x<<" "<<y;
    for(;;){
        int v=decoder(w,counts);
        if(v>=0)cout<<" report "<<v<<" at "<<t;
        if(w.size()<2||t>=limit)break;
        auto a=pop();pop();
        for(char c:p[(unsigned char)a])append(c);
        ++t;peak=max(peak,(N)w.size());
    }
    cout<<" steps "<<t<<" peak "<<peak<<" length "<<w.size();
    if(w.size()==1)cout<<" final "<<w.front();
    cout<<"\n";
}
