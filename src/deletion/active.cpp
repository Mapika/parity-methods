// Exact binary active-row recursion by simultaneous deletion.
// Input: number of checks n, columns m and order K, m integer weights,
// then n lines with a width and distinct zero-based column indices.
// Output: d [t^d] log W(t) for d from 1 to K.
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
#include <gmpxx.h>
#include <sys/resource.h>
using namespace std;
using Z=mpz_class;
using U=uint64_t;
using Poly=vector<Z>;
using Row=vector<int>;
struct Solver{
 int n,m,K;vector<long> a;vector<Row> E,C;vector<U> b;vector<vector<U>> dense;
 vector<int> seen,off;uint64_t visits=0,prunes=0,zeros=0;
 void flip(int j){if(!dense[j].empty()){for(size_t l=0;l<b.size();l++)b[l]^=dense[j][l];return;}for(int i:C[j])b[i>>6]^=U(1)<<(i&63);}
 // Pack pairwise disjoint residual rows hitting the syndrome. Each
 // needs a separate selected column. Division by a unit series cannot
 // lower this valuation. A residual row of size zero is fatal.
 int pivot(int d){
   int r=-1; seen.clear();
   for(int l=0;l<int(b.size());l++)for(U bits=b[l];bits;bits&=bits-1){
     int i=64*l+__builtin_ctzll(bits);
     if(r<0)r=i;
     bool ok=true;int num=0;
     for(int j:E[i])if(!off[j]){
       if(find(seen.begin(),seen.end(),j)!=seen.end()){ok=false;break;}
       ++num;
     }
     if(ok){
       if(!num||!d--)return -2;
       for(int j:E[i])if(!off[j])seen.push_back(j);
     }
     // Stopping the packing early only weakens pruning.
     if(!ok)return r;
   }
   return r;
 }
 static void divide(Poly& num,const Poly& den,int d){
   for(int t=1;t<=d;t++)for(int k=1;k<=t;k++)
     if(den[k]!=0 && num[t-k]!=0)num[t]-=den[k]*num[t-k];
 }
 // Empty vector denotes zero through the requested degree.
 Poly moment(int d){
   visits++;int i=pivot(d);
   if(i==-2){prunes++;return {};}
   if(i==-1){zeros++;return {1};}
   Row row;
   for(int j:E[i])if(!off[j]){off[j]=1;row.push_back(j);}
   int r=row.size();assert(r>0);
   Poly num(d+1);
   for(int s=1;s<(1<<r);s++){
     int h=__builtin_popcount(s);if(h>d||!(h&1))continue;
     for(int u=0;u<r;u++)if((s>>u)&1)flip(row[u]);
     auto sub=moment(d-h);
     for(int u=0;u<r;u++)if((s>>u)&1)flip(row[u]);
     if(sub.empty())continue;
     Z w=1;for(int u=0;u<r;u++)if((s>>u)&1)w*=a[row[u]];
     for(int k=0;k<int(sub.size());k++)num[h+k]+=w*sub[k];
   }
   int first=1;while(first<=d&&num[first]==0)first++;
   if(first+2<=d){
     // The denominator starts at b=0 on the same deleted system.
     // Its constant term is 1. Only degrees through d-first matter.
     vector<U> save=b;fill(b.begin(),b.end(),0);
     Poly den(d+1);
     for(int s=1;s<(1<<r);s++){
       int h=__builtin_popcount(s);if((h&1)||h>d-first)continue;
       for(int u=0;u<r;u++)if((s>>u)&1)flip(row[u]);
       auto sub=moment(d-first-h);
       for(int u=0;u<r;u++)if((s>>u)&1)flip(row[u]);
       if(sub.empty())continue;
       Z w=1;for(int u=0;u<r;u++)if((s>>u)&1)w*=a[row[u]];
       for(int k=0;k<int(sub.size());k++)den[h+k]+=w*sub[k];
     }
     b.swap(save);divide(num,den,d);
   }
   for(int j:row)off[j]=0;
   if(first>d)return {};
   return num;
 }
 void solve(){
   cin>>n>>m>>K;assert(cin&&n>=1&&m>=1&&K>=1);
   a.resize(m);for(long& x:a)cin>>x;
   E.resize(n);C.resize(m);off.resize(m);b.resize((n+63)/64);Poly ans(K+1);
   for(int i=0;i<n;i++){
     int r;cin>>r;assert(cin&&r>0&&r<=15);
     E[i].resize(r);
     for(int& j:E[i]){cin>>j;assert(cin&&j>=0&&j<m);C[j].push_back(i);}
     auto row=E[i];sort(row.begin(),row.end());assert(unique(row.begin(),row.end())==row.end());
   }
   dense.resize(m);
   for(int j=0;j<m;j++)if(C[j].size()>b.size()/2+5){
     dense[j].resize(b.size());for(int i:C[j])dense[j][i>>6]^=U(1)<<(i&63);
   }
   for(int j=0;j<m;j++){
     assert(!C[j].empty());off[j]=1;flip(j);auto sub=moment(K-1);
     flip(j);off[j]=0;
     Poly den(K+1);
     for(int k=0;k<int(sub.size());k++)den[k+1]=a[j]*sub[k];
     Poly num=den;divide(num,den,K); // u/(1+u)
     for(int k=1;k<=K;k++)ans[k]+=num[k];
   }
   for(int d=1;d<=K;d++)cout<<ans[d]<<"\n";
 }
};
int main(){
 auto start=chrono::steady_clock::now();Solver s;s.solve();cout.flush();
 rusage u{};getrusage(RUSAGE_SELF,&u);
 cerr<<s.visits<<" "<<s.prunes<<" "<<s.zeros<<" "<<u.ru_maxrss<<" "
     <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
}
