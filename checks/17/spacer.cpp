#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <numeric>
using namespace std;
constexpr int MX=5;
using Matrix=array<int,2*MX>;
struct GapPartition{
  int parent[2*MX];
  GapPartition(){iota(parent,parent+2*MX,0);}
  int top(int x){while(parent[x]!=x)x=parent[x];return x;}
  int link(int a,int b){a=top(a); b=top(b); if(a==b)return 0;parent[b]=a;return 1;}
};
int rankof(Matrix a,int m,int skip=0){
  Matrix b{};int r=0;
  for(int i=skip;i<m;i+=skip+1){
    int x=a[i];
    while(x){int j=__builtin_ctz(x); if(!b[j]){b[j]=x;r++;break;} x^=b[j];}
  }
  return r;
}
struct local{
  int v[4]; // A A B B gap labels
  int p=0; // 0 forbidden, 1 straight, 2 crossed
  int join(GapPartition& g){
    int b=p+1,c=b==1?2:1,d=6-b-c;
    int t=g.link(v[0],v[b]);
    return t+g.link(v[c],v[d]);
  }
};
void test(int n){
  int m=2*n-1; Matrix order{},pos{},gaps{},delta{};
  iota(order.begin(),order.end(),0);
  long long total=0,certs=0,nexact=0,nstrict=0,noptimal=0,nmoved=0;
  Matrix graph[1024]; int cost[1024],bound[1024];
  if(n<5){
    for(int G=0;G<1<<(n*(n-1)/2);G++){
      int best=n;
      for(int x=0;x<1<<n;x++){
        int mask=(G<<n)|x;Matrix q{};int idx=n;
        for(int i=0;i<n;i++){
          q[2*i]|=(x>>i&1)<<(2*i);
          for(int j=i+1;j<n;j++,idx++)if(mask>>idx&1){q[2*i]|=1<<(2*j);q[2*j]|=1<<(2*i);}
        }
        graph[mask]=q;cost[mask]=rankof(q,m);best=min(best,cost[mask]);
      }
      for(int x=0;x<1<<n;x++)bound[(G<<n)|x]=best;
    }
  }
  do {
    for(int i=0;i<m;i++)pos[order[i]]=i;
    for(int i=0;i<m;i++){
      delta[i]=0;
      for(int j=0;j<m;j++)if((i<j)!=(pos[i]<pos[j]))delta[i]|=1<<j;
    }
    for(int ds=0;ds<1<<(n-1);ds++){
      Matrix P=delta; gaps[0]=0;gaps[m]=m;
      for(int i=1;i<m;i+=2){
        int x=ds>>(i/2)&1;
        gaps[i]=pos[i]+x;gaps[i+1]=pos[i]+1-x;
        P[i]^=x<<i;
      }
      int d=rankof(P,m,1);
      local item[MX];
      GapPartition group;
      for(int i=0;i<n;i++){
        item[i]=local{{gaps[2*i],gaps[2*i+1],pos[2*i],pos[2*i]+1}};
        for(int j=1;j<4;j++)group.link(item[i].v[0],item[i].v[j]);
      }
      // Construct, never enumerate, the lemma's spacers-only completion.
      for(int c=0;c<=m;c++)if(group.top(c)==c){
        int t=0;for(int i=0;i<n;i++)if(group.top(item[i].v[0])==c)t++;
        auto rounds=[&](GapPartition& g){
          int r=2*t;
          for(int i=0;i<n;i++)if(group.top(item[i].v[0])==c)r-=item[i].join(g);
          return r;
        };
        int remaining=t;
        while(true){
          GapPartition g; int cnt=rounds(g); assert(cnt<=remaining);
          if(cnt==1)break;
          bool found=false;
          for(int i=0;i<n;i++)if(!item[i].p && group.top(item[i].v[0])==c && g.top(item[i].v[0])!=g.top(item[i].v[2])){
            item[i].p=2;remaining--;found=true;break;
          }
          assert(found);
        }
        for(int i=0;i<n;i++)if(!item[i].p && group.top(item[i].v[0])==c){
          int target=(--remaining==0)?2:1;
          item[i].p=1;GapPartition g;
          if(rounds(g)!=target)item[i].p=2;
          GapPartition h;assert(rounds(h)==target);
        }
      }
      for(int i=0;i<n;i++){assert(item[i].p);P[2*i]^=(item[i].p-1)<<(2*i);}
      assert(rankof(P,m)==2*d);total++;
      if(n==5)continue;
      // Any graph and reference completion Q, arbitrary order and all diagonals
      // of S=Q+P. Check the extracted Q, even when the order changed.
      for(int mask=0;mask<1<<(n*(n+1)/2);mask++){
        Matrix S=P;
        for(int i=0;i<m;i+=2)S[i]^=graph[mask][i];
        int score=rankof(S,m);
        assert(cost[mask]<=score);
        certs++;nexact+=cost[mask]==score;nstrict+=cost[mask]<score;
        if(score==bound[mask]){noptimal++;nmoved+=d>0;assert(cost[mask]==score);}
      }
    }
  }while(next_permutation(order.begin(),order.begin()+m));
  printf("n=%d constructed=%lld all_graph_orders_diags=%lld same_rank=%lld lower_rank=%lld optimal=%lld optimal_order_changed=%lld\n",n,total,certs,nexact,nstrict,noptimal,nmoved);fflush(stdout);
}
int main(){for(int n=1;n<=5;n++)test(n);}
