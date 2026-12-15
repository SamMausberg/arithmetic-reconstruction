#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <fstream>
#include <vector>

constexpr int m=729,N=252;
using namespace std;
struct Z{
    int a=0,b=0;
    Z(int x=0,int y=0):a((x%m+m)%m),b((y%m+m)%m){}
    bool unit()const{return a%3 || b%3;}
    bool nz()const{return a || b;}
    Z operator-(Z y)const{return {a-y.a,b-y.b};}
    Z operator+(Z y)const{return {a+y.a,b+y.b};}
    Z operator*(Z y)const{return {a*y.a-b*y.b,a*y.b+b*y.a};}
    Z inv()const{
        assert(unit());
        for(int v=1;v<m;v++) if(((a*a+b*b)*v)%m==1) return {a*v,-b*v};
        assert(false);return {};
    }
    int val()const{int x=a,y=b,d=0;while(d<6 && x%3==0 && y%3==0){x/=3;y/=3;d++;}return d;}
};
using V=array<Z,N>;
V mul(const V& x,const V& y){
    V a;
    for(int j=0;j<N;j++)a[j]=x[j]*y[j];
    return a;
}
struct Basis{
    vector<V> B,tri,change;
    vector<int> piv,deg;
    vector<array<int,6>> mon;
    void reduce(V& v,V& a)const{
        for(int j=0;j<int(B.size());j++){
            Z b=v[piv[j]];
            if(!b.nz())continue;
            for(int k=0;k<N;k++)v[k]=v[k]-b*tri[j][k];
            for(int k=0;k<=j;k++)a[k]=a[k]-b*change[j][k];
        }
    }
    bool put(V v,int d,array<int,6> e){
        int n=B.size();
        if(n==N)return false;
        V w=v,a{};a[n]=1;
        reduce(w,a);
        int p=0;while(p<N&&!w[p].unit())p++;
        if(p==N)return false;
        Z t=w[p].inv();
        for(auto& x:w)x=x*t;
        for(auto& x:a)x=x*t;
        B.push_back(v);tri.push_back(w);change.push_back(a);piv.push_back(p);deg.push_back(d);mon.push_back(e);
        return true;
    }
    V coords(V x)const{
        assert(B.size()==N);
        V a{};reduce(x,a);
        for(auto t:x)assert(!t.nz());
        for(auto& t:a)t=Z()-t;
        return a;
    }
};
array<V,6> X;
Basis U[4];
int main(int argc,char**argv){
    for(int j=0;j<N;j++)for(auto& v:X){int a,b;cin>>a>>b;assert(cin);v[j]={a,b};}
    if(argc>1)for(int j=0;j<N;j++){
        Z a=X[0][j],b=X[1][j],c=X[2][j],d=X[3][j],e=X[4][j],f=X[5][j];
        Z h=(a*d*f+Z(2)*b*c*e-a*e*e-d*c*c-f*b*b)*Z(3);
        X[0][j]=a-h*d*f;X[3][j]=d-h*a*f;X[5][j]=f-h*a*d;
    }
    V ones;ones.fill(1);U[0].put(ones,0,{});
    for(int d=1;d<25;d++){
        auto &A=U[(d-1)%4], &B=U[d%4];int count=0;
        for(int i=0;i<int(A.B.size());i++)if(A.deg[i]==d-1)for(int k=0;k<6;k++){
            auto e=A.mon[i];e[k]++;
            count+=B.put(mul(A.B[i],X[k]),d,e);
        }
        cout<<"degree "<<d<<" new "<<count<<" rank "<<B.B.size()<<"\n";
        if(!count)break;
    }
    for(auto &b:U)assert(b.B.size()==N);
    ofstream store("multiplication.txt");
    for(int s=0;s<4;s++)for(int j=0;j<N;j++){
        store<<s*N+j;
        for(int x:U[s].mon[j])store<<" "<<x;
        store<<"\n";
    }
    int countsh[12]={},hiim=0,loim=0;
    int low=0,bad=0,high=0;
    for(int s=0;s<4;s++){
        auto &A=U[s],&B=U[(s+1)%4];
        for(int i=0;i<N;i++)for(int k=0;k<6;k++){
            V a=B.coords(mul(A.B[i],X[k]));
            for(int j=0;j<N;j++){
                int diff=(B.deg[j]-A.deg[i]-1)/4;
                int v=a[j].val();
                if(v<diff){if(bad++<4)cerr<<"failure "<<A.deg[i]<<" -> "<<B.deg[j]<<" valuation "<<v<<"\n";}
                if(v==diff && diff>=0){
                    int scale=1;for(int t=0;t<diff;t++)scale*=3;
                    int x=a[j].a/scale%3,y=a[j].b/scale%3;
                    store<<s*N+i<<" "<<k<<" "<<((s+1)%4)*N+j<<" "<<x<<" "<<y<<"\n";
                    if(diff>0){high++;countsh[A.deg[i]+1]++;hiim+=bool(y);}
                    else loim+=bool(y);
                }
                if(v==diff && diff==0)low++;
            }
        }
    }
    for(int j=0;j<12;j++)if(countsh[j])cout<<"degree "<<j<<" higher entries "<<countsh[j]<<"\n";
    cout<<"imaginary coefficients "<<loim<<" "<<hiim<<"\n";
    assert(!bad && !loim && !hiim && low==13083 && high==(argc>1?0:140));
    cout<<"nonintegral "<<bad<<" homogeneous "<<low<<" higher "<<high<<"\n";
}
