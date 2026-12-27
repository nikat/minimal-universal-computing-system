// Deterministic discovery scan. Compile as C++17, no fast-math needed.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <random>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using Rule=array<string,6>;
constexpr int cap=512, limit=4096, top=30;
int k;
Rule P;
struct Table {
    int m[6],n[6][2]; unsigned char a[6][2][24];
    void init(){
        for(int i=0;i<k;i++){
            m[i]=P[i].size();
            for(int b=0;b<2;b++){
                n[i][b]=0;
                for(int j=b;j<m[i];j+=2)a[i][b][n[i][b]++]=P[i][j]-'a';
            }
        }
    }
} tab;
struct Res{int t,pk;char state;};
Res run(int seed) {
    // The active subword and length parity determine all future lengths
    // and the final singleton. A repeated projected state suffices to
    // rule out a subsequent halt. We never halt the machine by repetition.
    unsigned char queue[cap+32],saved[cap+32];
    int b=seed&1, h=0,n=0;seed>>=1;
    while(seed){--seed;queue[n++]=seed%k;seed/=k;}
    int last=-1,prev=-1,pk=2*n-b;
    for(int t=0;;++t){
        int len=2*n-b;
        pk=max(len,pk);
        if(len<2)return {t,pk,len?char('a'+queue[h]):'-'};
        if(t==limit || len>=cap)return {t,pk,'?'};
        if((t&(t+1))==0){
            last=n;prev=b;memcpy(saved,queue+h,n);
        }else if(n==last && b==prev && queue[h]==saved[0]&&!memcmp(saved,queue+h,n))
            return {t,pk,'*'};
        int x=queue[h++];
        --n;
        if(h+n>=cap){memmove(queue,queue+h,n);h=0;}
        int r=tab.n[x][b];
        for(int j=0;j<r;++j)queue[h+n+j]=tab.a[x][b][j];
        n+=r;b^=tab.m[x]&1;
    }
}
using Hit=tuple<int,int,int,int,int,int,int,string>;
struct Best{
    int64_t tables=0,halts=0,unc=0,cyc=0,mixed=0,filtered=0;
    priority_queue<Hit,vector<Hit>,greater<Hit>> best;
    void add(Hit v){
        if(best.size()<top||v>best.top()){best.push(v);if(best.size()>top)best.pop();}
    }
} data1;
string key(){
    string a;for(int i=0;i<k;++i){if(i)a+='/';a+=P[i].empty()?"-":P[i];}return a;
}
void evaluate(){
    ++data1.tables;
    int lo=100,hi=0;
    for(int i=0;i<k;++i){lo=min(lo,(int)P[i].size());hi=max(hi,(int)P[i].size());}
    // Exclude the two monotone length regimes a priori.
    if(lo>=2||hi<=2){++data1.filtered;return;}
    tab.init();
    int longest=-1,seed=0,peak=0,halt=0,cyc=0,unc=0;
    for(int s=2*(k+1);s<2*(k+k*k+1);s++){
        auto a=run(s);
        if(a.state=='?'){++unc;continue;}
        if(a.state=='*'){++cyc;continue;}
        if(a.state=='-')continue;
        ++halt;
        if(a.t>longest){seed=s;longest=a.t;peak=a.pk;}
    }
    data1.halts+=halt;data1.unc+=unc;data1.cyc+=cyc;
    if(!halt||!unc)return;
    ++data1.mixed;
    // Reward a long singleton halt and substantial temporary growth.
    data1.add({longest*peak,longest,peak,seed,halt,cyc,unc,key()});
}
bool canonical(){
    int a[6]={0,1,2,3,4,5},r[6];
    while(next_permutation(a,a+k)){
        bool ok=true;
        for(int i=0;i<k;i++){
            if(P[a[i]].size()!=P[i].size()){ok=false;break;}
            r[a[i]]=i;
        }
        if(!ok)continue;
        int cmp=0;
        for(int i=0;i<k&&!cmp;i++)
            for(int j=0;j<(int)P[i].size()&&!cmp;j++)
                cmp=r[P[a[i]][j]-'a']-(P[i][j]-'a');
        if(cmp<0)return false;
    }
    return true;
}
void fill_words(int i,int j){
    if(i==k){if(canonical())evaluate();return;}
    if(j==(int)P[i].size()){fill_words(i+1,0);return;}
    for(int c=0;c<k;c++){P[i][j]='a'+c;fill_words(i,j+1);}
}
void lengths(int i,int lo,int left){
    if(i==k){if(!left)fill_words(0,0);return;}
    for(int v=lo;(k-i)*v<=left;v++){
        P[i]=string(v,'a');lengths(i+1,v,left-v);
    }
}
void print(){
    cout<<"k "<<k<<" tables "<<data1.tables<<" monotone "<<data1.filtered
        <<" singleton_runs "<<data1.halts<<" repeat_runs "<<data1.cyc
        <<" capped_runs "<<data1.unc<<" mixed_tables "<<data1.mixed<<"\n";
    vector<Hit> h;
    while(!data1.best.empty()){h.push_back(data1.best.top());data1.best.pop();}
    cout<<"score steps peak seed singletons repeats capped rules\n";
    for(auto i=h.rbegin();i!=h.rend();++i)
        apply([](auto... a){int n=0;((cout<<(n++?" ":"")<<a),...);cout<<"\n";},*i);
}
int main(int argc,char**argv){
    if(argc!=2)return 1;
    k=stoi(argv[1]);
    if(k==6){
        mt19937 rng(275112);
        for(int sample=0;sample<60000;sample++){
            for(int i=0;i<k;i++){
                int l=rng()%6;P[i].clear();
                while(l--)P[i]+=char('a'+rng()%k);
            }
            evaluate();
        }
    }else{
        int total=k==2?12:k==3?9:k==4?7:0;
        if(!total)return 1;
        for(int n=0;n<=total;n++)lengths(0,0,n);
    }
    print();
}
