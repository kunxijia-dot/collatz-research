# PowerShell 7.4+ / .NET 8+. No external packages.
# Independent positive difference test, including all residues of each prefix.
param([int]$L=9,[int]$From=9,[int]$To=2599,[int]$Workers=6)
$ErrorActionPreference="Stop"
if ($L -lt 1 -or $L -gt 10 -or $From -lt $L -or $To -lt $From -or $To -gt 100000 -or $Workers -lt 1) {throw "bad arguments"}
if (-not ("H1DifferenceTest" -as [type])) {
Add-Type -CompilerOptions "/optimize+" -TypeDefinition @'
using System;
using System.Numerics;
using System.Threading.Tasks;
using System.Diagnostics;

public static class H1DifferenceTest {
    static readonly int[] diffs = {-5,-3,-2,0,2,3,5};
    static readonly int[] add = new int[16];
    static readonly byte[] filter = new byte[65536];
    static H1DifferenceTest(){
        Array.Fill(add, 99);
        foreach(int d in diffs) add[(-d)&15]=d;
        for (int i=0;i<filter.Length;i++){
            int v = i;
            for(int j=0;j<4;j++){
                int d=add[(27*v)&15];
                if(d==99) break;
                v=(27*v+d)>>4;
                if(j==3) filter[i]=1;
            }
        }
    }
    static ulong[] make(int L) {
        int count=1;
        for(int i=0;i<L;i++) count*=7;
        ulong[] a=new ulong[count];
        int n=1;
        for(int i=0;i<L;i++){
            for(int x=n-1;x>=0;x--){
                ulong w=27*a[x];
                for(int j=0;j<7;j++) a[7*x+j]=w+((ulong)diffs[j]<<(4*i));
            }
            n*=7;
        }
        return a;
    }
    static bool pass(ulong v,int count) {
        for(int i=0;i<count;i++) {
            v*=27;
            int d=add[(int)(v&15)];
            if(d==99) return false;
            v=(v+(ulong)d)>>4;
        }
        return true;
    }
    static int depth(BigInteger p,ulong u) {
        BigInteger v=p*u;
        for(int i=0;i<96;i++){
            v*=27;
            int d=add[(int)(v&15)];
            if(d==99) return i;
            v=(v+d)>>4;
        }
        return 96;
    }
    static long test(int k,int L,ulong[] a) {
        int shift=4*L;
        ulong mask=(1UL<<shift)-1;
        BigInteger p=BigInteger.Pow(27,k-L);
        BigInteger pk=p*BigInteger.Pow(27,L);
        ulong factor=(ulong)(pk&ulong.MaxValue);
        ulong inv=1;
        for(int i=0;i<6;i++) inv*=2-factor*inv;
        if(factor*inv!=1) throw new Exception("bad inverse");
        ulong neg=0UL-inv;
        UInt128 f128=(UInt128)(pk&((BigInteger.One<<128)-1));
        long hits=0, extended=0;
        int best=L+15;

        foreach(ulong c in a) {
            ulong u=(neg*c)&mask;
            ulong v=(factor*u+c)>>shift;
            if(filter[(ushort)v]==0) continue;
            if(u==0 || !pass(v,16-L)) continue;
            // c represents a signed integer of absolute value < 27^L.
            UInt128 wide=f128*u+(UInt128)(Int128)(long)c;
            if((wide&mask)!=0) throw new Exception("not divisible");
            if(!pass((ulong)(wide>>shift),16)) continue;
            extended++;
            int n=depth(p,u);
            if(n<L+16) throw new Exception("inconsistent lift");
            if(n>best){best=n;}
            if(n>=96){
                System.Console.WriteLine("candidate k={0} L={1} u={2}",k,L,u);
                hits++;
            }
        }
        if(hits>0) throw new Exception("surviving candidate");
        return (extended<<8)+best;
    }
    public static void Run(int L,int from,int to,int workers) {
        var clock=Stopwatch.StartNew();
        ulong[] a=make(L);
        Console.WriteLine("L={0} k={1}..{2} words={3} workers={4}",L,from,to,a.Length,workers);
        long[] result=new long[to-from+1];
        Parallel.For(from,to+1,new ParallelOptions{MaxDegreeOfParallelism=workers}, k=>{
            result[k-from]=test(k,L,a);
        });
        long sum=0;
        int max=0,at=0;
        for(int j=0;j<result.Length;j++){
            long h=result[j]; sum+=h>>8;
            if((int)(h&255)>max) {max=(int)(h&255); at=from+j;}
        }
        Console.WriteLine("tested={0} extended={1} longest_bound={2} at={3} seconds={4:F3}",(long)a.Length*(to-from+1),sum,max,at,clock.Elapsed.TotalSeconds);
        if(max>=48) throw new Exception("48-step exclusion failed");
    }
}
'@
}
[H1DifferenceTest]::Run($L,$From,$To,$Workers)

