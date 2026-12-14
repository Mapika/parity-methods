// Generic binary parity recurrence. Input: rows columns degree, integer weights,
// then each row as a count followed by distinct zero-based column indices.
// Output: d [t^d] log W(t) for d=1,...,K, on the unscaled integer input.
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
struct Term {int h; vector<int> col; Z w;};
struct Solver{
 int n,m,K; vector<long> a;vector<vector<int>> E,C;vector<vector<Term>> moves;
 vector<U> b;vector<vector<U>> dense;vector<int> seen;vector<Z> ans;
 uint64_t visits=0,prunes=0,zeros=0;
 void flip(int j){if(!dense[j].empty()){for(size_t l=0;l<b.size();l++)b[l]^=dense[j][l];return;}for(int i:C[j])b[i>>6]^=U(1)<<(i&63);}
 // Pack pairwise disjoint active rows greedily. This is a lower bound
 // on the degree of any word with syndrome b. A unit denominator
 // cannot lower this valuation. Stops before building any new state.
 int pivot(int d){
   int r=-1; seen.clear();
   for(int l=0;l<int(b.size());l++)for(U bits=b[l];bits;bits&=bits-1){
     int i=64*l+__builtin_ctzll(bits);
     if(r<0)r=i;
     bool ok=true;
     for(int j:E[i])if(find(seen.begin(),seen.end(),j)!=seen.end()){ok=false;break;}
     if(!ok)return r;
     if(ok){
       if(!d--)return -2;
       seen.insert(seen.end(),E[i].begin(),E[i].end());
     }
   }
   return r;
 }
 void rec(int used,const Z& weight){
   ++visits;int i=pivot(K-used);
   if(i==-2){++prunes;return;}
   if(i==-1){ans[used]+=weight;++zeros;return;}
   for(auto& t:moves[i]){
     if(t.h+used>K)break;
     for(int j:t.col)flip(j);
     Z w=weight*t.w;rec(used+t.h,w);
     for(int j:t.col)flip(j);
   }
 }
 void solve(){
   cin>>n>>m>>K;assert(cin&&n>=1&&m>=1&&K>=1);
   a.resize(m);for(long& x:a)cin>>x;
   E.resize(n);C.resize(m);moves.resize(n);ans.resize(K+1);b.resize((n+63)/64);
   for(int i=0;i<n;i++){
     int r;cin>>r;assert(cin&&r>0&&r<=15);
     E[i].resize(r);
     for(int& j:E[i]){cin>>j;assert(cin&&j>=0&&j<m);C[j].push_back(i);}
     auto row=E[i];sort(row.begin(),row.end());assert(unique(row.begin(),row.end())==row.end());
     for(int s=1;s<(1<<r);s++){
       int h=__builtin_popcount(s);if(h>K)continue;
       Term t{h,{},h%2?1:-1};
       for(int j=0;j<r;j++)if(s>>j&1){t.col.push_back(row[j]);t.w*=a[row[j]];}
       moves[i].push_back(move(t));
     }
     stable_sort(moves[i].begin(),moves[i].end(),[](auto& x,auto& y){return x.h<y.h;});
   }
   dense.resize(m);
   for(int j=0;j<m;j++)if(C[j].size()>b.size()/2+5){
     dense[j].resize(b.size());for(int i:C[j])dense[j][i>>6]^=U(1)<<(i&63);
   }
   for(int j=0;j<m;j++){
     assert(!C[j].empty());Z w=-1;
     for(int d=1;d<=K;d++){
       w*=-a[j];
       if(d&1){flip(j);rec(d,w);flip(j);}
       else ans[d]+=w; // M_0 = 1
     }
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
