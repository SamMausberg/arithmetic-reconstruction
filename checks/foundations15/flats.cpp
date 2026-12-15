#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
using namespace std;
using weights = array<int,32>;
int walsh_abs(int *v, int n) {
    for(int j=1;j<n;j*=2)
        for(int l=0;l<n;l+=2*j)
            for(int i=l;i<l+j;i++){
                int x=v[i], y=v[i+j];
                v[i]=x+y;
                v[i+j]=x-y;
            }
    int s=0;
    for(int i=0;i<n;i++)s+=abs(v[i]);
    return s;
}
struct enumeration {
    int dim=-1,r=-1,N=0,W=0,columns[10],varpos[120][2];
    int vals[3][1024],scores[3],count;
    int h;
    weights mu[3];
    bool random_weights;
    void test(int pmask){
        int mask=(1<<(2*r))-1;
        // Affine origin fixed to zero in pivot positions.
        int free=mask^pmask;
        int points[1024]={};
        for(int i=0;i<dim;i++)
            for(int t=0;t<(1<<i);t++)
                points[(1<<i)+t]=points[t]^columns[i];
        for(int base=free;;base=(base-1)&free){
            for(int i=0;i<W;i++){
                int pair=points[i]^base;
                int a=pair>>r, b=pair&(N-1);
                int sign=((__builtin_parity(a&b)^((h>>b)&1))?-1:1);
                for(int j=0;j<3;j++)
                    vals[j][i]=sign*mu[j][b];
            }
            for(int j=0;j<3;j++)
                scores[j]=max(scores[j],walsh_abs(vals[j],W));
            count++;
            if(base==0)break;
        }
    }
    void branch(int pmask,int vars){
        if(!vars){test(pmask);return;}
        branch(pmask,vars-1);
        auto [a,b]=varpos[vars-1];columns[a]^=1<<b;
        branch(pmask,vars-1);columns[a]^=1<<b;
    }
    void compute(int bits,int dimension,int truth){
        r=bits;N=1<<r;dim=dimension;W=1<<dim;h=truth;
        fill(scores,scores+3,0);
        count=0;
        for(int pmask=1;pmask<(1<<(2*r));pmask++){
            if(__builtin_popcount(pmask)!=dim)continue;
            int t=0,vars=0;
            for(int v=0;v<2*r;v++)if((pmask>>v)&1){
                columns[t]=1<<v;
                for(int j=0;j<v;j++)if(!((pmask>>j)&1)){
                    varpos[vars][0]=t;varpos[vars][1]=j;vars++;
                }
                t++;
            }
            branch(pmask,vars);
        }
    }
};
int main(){
    enumeration e;
    e.mu[0].fill(1);e.mu[1].fill(1);e.mu[1][0]=0;
    e.mu[2].fill(3);e.mu[2][0]=5;
    for(int d=2;d<=8;d+=2){
        e.compute(4,d-1,1);
        printf("r4 d=%d, %d affine flats, maxima %d/%d %d/%d %d/%d\n",d,e.count,e.scores[0],e.W,e.scores[1],e.W,e.scores[2],e.W);
        if(d==4)assert(e.scores[1]*4==9*e.W && e.scores[0]*2==5*e.W);
        if(d==6)assert(e.scores[2]==14*e.W && e.scores[0]*2==9*e.W);
        if(d==8)assert(e.scores[0]==8*e.W);
    }
    mt19937 rng(782301);
    for(int truth=0;truth<256;truth++){
        for(auto &m:e.mu) for(auto &x:m)x=rng()%20;
        e.compute(3,3,truth);
        for(int j=0;j<3;j++){
            int sum=0;
            for(int i=0;i<8;i++)sum+=e.mu[j][i];
            sort(e.mu[j].begin(),e.mu[j].begin()+8);
            int u=e.mu[j][7],v=e.mu[j][6],w=e.mu[j][0];
            assert(e.scores[j]==max(8*(u+v),2*(sum+2*u-2*(1-__builtin_parity(truth))*w)));
        }
    }
    puts("r3 checked all 256 h at 3 random nonnegative integer mass vectors each");
}
