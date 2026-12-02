#include <gmpxx.h>
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using std::vector;
using u64 = std::uint64_t;
using u32 = std::uint32_t;

struct PrimeTable {
    vector<bool> oddComposite;
    vector<int> nth{0, 2};
    explicit PrimeTable(int count) {
        int cap = std::max(100, int(std::ceil(count * (std::log(count) + std::log(std::log(count))))));
        oddComposite.resize((cap+1)/2);
        oddComposite[0] = true;
        for (int p=3; u64(p)*p<=u64(cap); p+=2)
            if (!oddComposite[p/2])
                for (u64 v=u64(p)*p; v<=u64(cap); v+=2*p) oddComposite[v/2]=true;
        nth.reserve(count+1);
        for(int p=3;p<=cap && int(nth.size())<=count;p+=2)
            if(!oddComposite[p/2]) nth.push_back(p);
        if(int(nth.size())<=count) throw std::runtime_error("prime table exhausted");
    }
    bool prime(int n) const {return n==2 || (n>2 && n%2 && !oddComposite[n/2]);}
};

struct Census {
    int limit;
    vector<int> offsets, threshold, good;
    vector<bool> goodAt;
    vector<u32> hits;
    static int first(const vector<int>& a, int v) {
        return int(std::lower_bound(a.begin(),a.end(),v)-a.begin());
    }
    explicit Census(int n): limit(n),goodAt(5*n+1),hits(n+1) {
        PrimeTable primes(5*n);
        for(int t=1;t<n;t++){
            int p=primes.nth[t], d=p-t;
            if(d>4*n) break;
            offsets.push_back(d);
            threshold.push_back(std::max(p+1,(5*d+3)/4));
        }
        for(int p:primes.nth) {
            if(p<2) continue;
            if(p>5*n) break;
            if(primes.prime(primes.nth[p]-p+1)){good.push_back(p); goodAt[p]=true;}
        }
    }
    // All pairs in this rectangle already satisfy the threshold.
    void rectangle(int a, int b, int u, int v) {
        if(a==b || u==v) return;
        a=std::max(a,first(offsets,good[u]-limit));
        if(a>=b) return;
        v=std::min(v,first(good,limit+offsets[b-1]+1));
        if(u>=v) return;
        if(u64(b-a)*(v-u)<40000) {
            for(int i=a;i<b;i++) for(int k=u;k<v;k++){
                int n=good[k]-offsets[i];
                if(n>=0 && n<=limit) ++hits[n];
            }
            return;
        }
        const int dmax=offsets[b-1], pmin=good[u];
        vector<u32> f(1+dmax-offsets[a]), g(1+good[v-1]-pmin);
        for(int i=a;i<b;i++) ++f[dmax-offsets[i]];
        for(int k=u;k<v;k++) ++g[good[k]-pmin];
        mpz_class F,G,P;
        mpz_import(F.get_mpz_t(),f.size(),-1,sizeof(u32),0,0,f.data());
        mpz_import(G.get_mpz_t(),g.size(),-1,sizeof(u32),0,0,g.data());
        P=F*G;
        // A digit counts at most b-a < limit < 2^32 pairs. No carries are possible.
        vector<u32> digits(f.size()+g.size()); size_t words=0;
        mpz_export(digits.data(),&words,-1,sizeof(u32),0,0,P.get_mpz_t());
        int base=pmin-dmax;
        for(int n=std::max(0,base);n<=std::min(limit,base+int(words)-1);n++)
            hits[n]+=digits[n-base];
    }
    // Divide the common coordinate axis for good primes and admissibility thresholds.
    void split(int l,int r,int a,int b,int u,int v) {
        if(a==b || u==v || good[v-1]<threshold[a]) return;
        if(threshold[b-1]<=good[u]) return rectangle(a,b,u,v);
        if(r-l<=256){
            for(int i=a;i<b;i++){
                int start=std::max(u,first(good,threshold[i]));
                for(int k=start;k<v;k++){
                    int n=good[k]-offsets[i];
                    if(n<=limit) ++hits[n];
                }
            }
            return;
        }
        int mid=l+(r-l)/2, tcut=std::clamp(first(threshold,mid),a,b);
        int pcut=std::clamp(first(good,mid),u,v);
        rectangle(a,tcut,pcut,v);
        split(l,mid,a,tcut,u,pcut);
        split(mid,r,tcut,b,pcut,v);
    }
    int D(int n) const {return std::min(n-1,first(offsets,4*n+1));}
    int G(int n) const {return first(good,5*n+1)-first(good,n+1);}
    void verify(int n) const {
        int actual=0;
        for(int t=0;t<D(n);t++) actual+=goodAt[n+offsets[t]];
        if(actual!=int(hits[n])) throw std::runtime_error("direct translation mismatch at "+std::to_string(n));
    }
    // Reverse the count: for each index t use a contiguous interval of good primes.
    // Compare all three raw moments of n over those pairs with the convolution.
    void verify_moments(int lo,int hi) const {
        using wide = __uint128_t;
        vector<u64> sumP(good.size()+1);
        vector<wide> sumP2(good.size()+1);
        for(size_t k=0;k<good.size();k++){
            u64 p=good[k]; sumP[k+1]=sumP[k]+p; sumP2[k+1]=sumP2[k]+p*p;
        }
        wide exact[3]{}, measured[3]{};
        for(size_t i=0;i<offsets.size();i++){
            int d=offsets[i], t=int(i)+1;
            // Here t<n is checked as n>=t+1. The cutoff d<=4n is n>=ceil(d/4).
            int lower=std::max({lo,t+1,(d+3)/4});
            if(lower>hi) continue;
            int left=first(good,d+lower),right=first(good,d+hi+1);
            u64 count=right-left, ps=sumP[right]-sumP[left];
            exact[0]+=count;
            exact[1]+=ps-wide(d)*count;
            exact[2]+=sumP2[right]-sumP2[left]+wide(d)*d*count-2*wide(d)*ps;
        }
        for(int n=lo;n<=hi;n++){
            wide count=hits[n]; measured[0]+=count;
            measured[1]+=count*n; measured[2]+=count*n*n;
        }
        for(int k=0;k<3;k++) if(exact[k]!=measured[k]) throw std::runtime_error("moment mismatch");
    }
    void report(int low,int hi) const {
        u64 maxNum=0,maxDen=1,sum=0; int worst=0;
        for(int n=low;n<=hi;n++){
            u64 num=u64(D(n))*G(n), den=u64(n)*hits[n];
            if(num>16*den) throw std::runtime_error("H3 fails at "+std::to_string(n));
            if((__uint128_t)num*maxDen>(__uint128_t)maxNum*den){maxNum=num;maxDen=den;worst=n;}
            sum+=hits[n];
        }
        std::cout<<"["<<low<<","<<hi<<"] maximum at n="<<worst<<" D="<<D(worst)<<" G="<<G(worst)
                 <<" W="<<hits[worst]<<" sum W="<<sum<<" cases="<<hi-low+1<<"\n";
    }
    void run(){
        split(0,5*limit+1,0,threshold.size(),0,good.size());
        for(int n=2;n<=std::min(1000,limit);n++)verify(n);
        u32 seed=234694;
        for(int i=0;i<100;i++){seed=1664525u*seed+1013904223u;verify(2+seed%(limit-1));}
        verify(limit);
        verify_moments(61,limit);
        if(limit>1000000)verify_moments(1000001,limit);
        std::cout<<"Direct row samples and three complete incidence moments verified.\n";
        report(61,limit);
        if(limit>1000000)report(1000001,limit);
    }
};
int main(int argc,char**argv){
    if(argc!=2)return 2;
    int limit=std::stoi(argv[1]);
    if(limit<61 || limit>15000000) return 2;
    Census(limit).run();
}
