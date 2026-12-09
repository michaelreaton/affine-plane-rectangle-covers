#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
typedef struct { uint64_t b[10]; int area,r,c; } Rect;
Rect *rs; int N; int zl[625]; int nz=0; int *byz[625]; int nbyz[625];
static uint64_t rng=88172645463325252ULL; static inline uint64_t xr(){rng^=rng<<13;rng^=rng>>7;rng^=rng<<17;return rng;}
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); long R,C; rs=malloc(sizeof(Rect)*200000);
  while(fscanf(f,"%ld %ld",&R,&C)==2){Rect*x=&rs[N++];memset(x,0,sizeof(Rect));
    for(int p=0;p<25;p++)if(R>>p&1)for(int j=0;j<25;j++)if(C>>j&1){int z=p*25+j;x->b[z/64]|=1ULL<<(z%64);}
    x->r=__builtin_popcountl(R);x->c=__builtin_popcountl(C);x->area=x->r*x->c;}
  int K=atoi(argv[2]); long iters=atol(argv[3]); rng+=atoi(argv[4]); double T0=atof(argv[5]); int max44=argc>6?atoi(argv[6]):99;
  uint64_t Z[10]={0}; for(int i=0;i<N;i++)for(int w=0;w<10;w++)Z[w]|=rs[i].b[w];
  for(int z=0;z<625;z++){nbyz[z]=0;} 
  for(int i=0;i<N;i++)for(int z=0;z<625;z++)if(rs[i].b[z/64]>>(z%64)&1)nbyz[z]++;
  for(int z=0;z<625;z++){byz[z]=malloc(4*nbyz[z]+4);nbyz[z]=0;}
  for(int i=0;i<N;i++)for(int z=0;z<625;z++)if(rs[i].b[z/64]>>(z%64)&1)byz[z][nbyz[z]++]=i;
  int sel[64]; int mult[640]; memset(mult,0,sizeof mult);
  int n44=0;
  for(int k=0;k<K;k++){int i; do{i=xr()%N;}while(rs[i].area==44&&n44>=max44); if(rs[i].area==44)n44++; sel[k]=i;for(int z=0;z<625;z++)if(rs[i].b[z/64]>>(z%64)&1)mult[z]++;}
  int unc=0; for(int z=0;z<625;z++)if((Z[z/64]>>(z%64)&1)&&!mult[z])unc++;
  int best=unc;
  for(long it=0;it<iters;it++){
    double T=T0*(1.0-(double)it/iters)+1e-3;
    // pick an uncovered zero
    int z; if(unc>0){ do{z=xr()%625;}while(!((Z[z/64]>>(z%64)&1)&&!mult[z])); } else break;
    int b=byz[z][xr()%nbyz[z]]; int k=xr()%K; int a=sel[k];
    int d44=(rs[b].area==44)-(rs[a].area==44); if(n44+d44>max44) continue;
    int delta=0;
    for(int w=0;w<10;w++){uint64_t ab=rs[a].b[w]&~rs[b].b[w], ba=rs[b].b[w]&~rs[a].b[w];
      while(ab){int q=__builtin_ctzll(ab);ab&=ab-1; if(mult[w*64+q]==1)delta++;}
      while(ba){int q=__builtin_ctzll(ba);ba&=ba-1; if(mult[w*64+q]==0)delta--;}}
    if(delta<=0 || (double)(xr()%1000000)/1e6 < exp(-delta/T)){
      for(int zz=0;zz<625;zz++){int ia=rs[a].b[zz/64]>>(zz%64)&1, ib=rs[b].b[zz/64]>>(zz%64)&1; mult[zz]+=ib-ia;}
      sel[k]=b; unc+=delta; n44+=d44; if(unc<best){best=unc;}
    }
  }
  printf("K=%d best=%d final=%d n44=%d\n",K,best,unc,n44);
  if(unc==0){for(int k=0;k<K;k++)printf(" %dx%d",rs[sel[k]].r,rs[sel[k]].c);printf("\n");}
}
