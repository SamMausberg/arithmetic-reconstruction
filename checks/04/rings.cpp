#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <vector>
#include <cassert>
using namespace std;
using Pair=pair<int,int>;
using Pairs=set<Pair>;
const int CAP=1024;
int addTable[CAP][CAP], mulTable[CAP][CAP], orderEq[CAP][CAP], tab[CAP][CAP];
int addk(int q,int x,int y){return q==4?x^y:(x+y)%q;}
int mulk(int q,int x,int y){return q==4?(x*y==0?0:1+(x+y-2)%3):(x*y)%q;}
Pair combine(Pair x,Pair y){return {min(x.first,y.first),min(x.second,y.second)};}
void check(int q,int D){
  int size=1;
  for(int i=0;i<D;i++) size*=q;
  assert(size<=CAP);
  vector<vector<int>> digits(size, vector<int>(D));
  for(int x=0;x<size;x++){
    int a=x;
    for(int i=0;i<D;i++){digits[x][i]=a%q;a/=q;}
  }
  for(int x=0;x<size;x++)for(int y=0;y<size;y++){
    int add=0,mul=0,equal=D;
    for(int i=D-1;i>=0;i--){
      int c=0;
      for(int j=0;j<=i;j++)
        c=addk(q,c,mulk(q,digits[x][j],digits[y][i-j]));
      add=q*add+addk(q,digits[x][i],digits[y][i]);
      mul=q*mul+c;
      if(digits[x][i]!=digits[y][i]) equal=i;
    }
    addTable[x][y]=add;mulTable[x][y]=mul;orderEq[x][y]=equal;
  }
  for(int f=0;f<size;f++)for(int u=0;u<size;u+=q){
    int r=0;
    for(int j=D-1;j>=0;j--) r=addTable[mulTable[r][u]][digits[f][j]];
    tab[f][u]=r;
  }
  Pairs total;
  for(int f0=q;f0<size;f0+=q*q){
    Pairs done={{D,D}};
    for(int a=0;a<q;a++){
      Pairs options;
      for(int f=a?0:f0;f<(a?size:f0+1);f++){
        int s=D,m=D;
        for(int u=0;u<size&&(s>1||m>1);u+=q)
          for(int v=q;v<size&&(s>1||m>1);v+=q){
            if(s>1) s=min(s,orderEq[tab[f][addTable[u][v]]][addTable[tab[f][u]][tab[f0][v]]]);
            if(m>1) m=min(m,orderEq[tab[f0][mulTable[a+u][v]]][mulTable[tab[f][u]][tab[f0][v]]]);
          }
        options.emplace(s,m);
      }
      Pairs merged;
      for(auto x:done)for(auto y:options)merged.insert(combine(x,y));
      done=merged;
    }
    total.insert(done.begin(),done.end());
  }
  for(int n=2;n<=D;n++){
    Pairs small;
    for(auto x:total)small.insert(combine(x,{n,n}));
    cout<<q<<" "<<n;
    for(auto x:small)cout<<" "<<x.first<<","<<x.second;
    cout<<"\n";
  }
}
int main(){check(2,6);check(3,5);check(4,5);}
