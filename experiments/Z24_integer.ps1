# Integer transfer certificate for Z_{3/2}. PowerShell 7 and .NET, no packages.
param([int]$Workers=4)
$ErrorActionPreference="Stop"
if (-not ("Z24Forward" -as [type])) {
Add-Type -CompilerOptions "/optimize+" -TypeDefinition @'
using System;
using System.Collections.Generic;
using System.Threading.Tasks;
using System.Diagnostics;

public static class Z24Forward {
 struct Edge { public int v,d,w; public Edge(int v,int d,int w){this.v=v;this.d=d;this.w=w;} }
 static int Bin(int n,int k){int a=1; for(int j=1;j<=k;j++)a=a*(n-j+1)/j;return a;}
 static int Code(int[] x){int a=0;foreach(int v in x)a=10*a+v;return a;}
 static List<int[]> Groups(int s,int n) {
   var g=new List<int[]>(); int[] x=new int[n];
   void Fill(int pos,int left){
     if(pos==n-1){x[pos]=left;g.Add((int[])x.Clone());return;}
     for(int j=0;j<=left;j++){x[pos]=j;Fill(pos+1,left-j);}
   }
   Fill(0,s); return g;
 }
 public static void Run(int s,int steps,int workers,long num,long den,int div){
   const int n=8;
   if(s<1||s>5||workers<1||steps<1)throw new ArgumentException();
   var timer=Stopwatch.StartNew(); var g=Groups(s,n);int N=g.Count;
   var index=new Dictionary<int,int>();for(int i=0;i<N;i++)index[Code(g[i])]=i;
   var E=new List<Edge>[N];
   for(int i=0;i<N;i++){
     E[i]=new List<Edge>(); int[] x=g[i];
     for(int a=0;a<=x[0];a++)for(int b=0;b<=x[2];b++){
       int[] y=new int[n];
       y[0]=x[0]+x[2]-a-b+x[n-1];y[1]=a;y[2]=x[1];y[3]=b;
       for(int j=4;j<n;j++)y[j]=x[j-1];
       E[i].Add(new Edge(index[Code(y)],a+b,Bin(x[0],a)*Bin(x[2],b)));
     }
   }
   int width=2*s-1, rows=N*(N+1)/2;
   var X=new long[rows*width]; var Y=new long[rows*width];
   Array.Fill(X,s==5?(1L<<51):(1L<<43));
   var opts=new ParallelOptions{MaxDegreeOfParallelism=workers};
   Console.WriteLine($"s={s}, n={n}, groups={N}, reduced rows={X.Length}");
   for(int step=1;step<=steps+1;step++){
     Parallel.For(0,N,opts,i=>{
       for(int j=0;j<=i;j++){
         int base0=width*(i*(i+1)/2+j)+s-1;
         for(int u=1-s;u<s;u++)Y[base0+u]=0;
         foreach(var a in E[i])foreach(var b in E[j]){
           int x=a.v,y=b.v,z=a.d-b.d;
           if(x<y){int tmp=x;x=y;y=tmp;}
           int off=width*(x*(x+1)/2+y)+s-1,w=a.w*b.w;
           for(int u=1-s+((1-s-z)&1);u<s;u+=2){
             int v=(3*u-z)/2;
             if(v<=-s||v>=s)continue;
             checked {Y[base0+u]+=w*X[off+(a.v>=b.v?v:-v)];}
           }
         }
       }
     });
     if(step<=steps) {
       // Ceiling division preserves the support of A^step 1.
       if(s==5) {
         long peak=0;
         for(int j=0;j<Y.Length;j++)peak=Math.Max(peak,Y[j]);
         div=checked((int)(1+((peak-1)>>51)));
       }
       for(int j=0;j<X.Length;j++)Y[j]=checked(Y[j]+div-1)/div;
       var tmp=X;X=Y;Y=tmp;
     } else {
       int active=0; long worst=0; int errors=0;
       checked {
         for(int j=0;j<X.Length;j++){
           if(X[j]>0)active++;
           long gap=den*Y[j]-num*X[j];
           if(gap>0){errors++;worst=Math.Max(worst,gap);}
         }
       }
       Console.WriteLine($"active={active} failed={errors} worst={worst} bound={num}/{den}, steps={steps}, seconds={timer.Elapsed.TotalSeconds:F1}");
       if(errors>0||active==0)throw new Exception("certificate failed");
     }
   }
 }
}
'@
}
[Z24Forward]::Run(2,32,$Workers,2579,1000,3)
[Z24Forward]::Run(4,40,$Workers,9800,1000,11)
[Z24Forward]::Run(5,40,$Workers,207,10,21)
Write-Output "PASS"

