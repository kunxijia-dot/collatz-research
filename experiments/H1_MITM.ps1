# PowerShell 7.4+ with .NET 8 or later. No extra packages.
# Default checks small ranges. -Large covers odd x < 2^113.
# -Prior repeats 2^73. -Extend covers odd x < 2^121 and checks the overlap.
param([switch]$Large,[switch]$Prior,[switch]$Extend,[int]$Workers=6)
$ErrorActionPreference="Stop"
if (($Large -and $Prior) -or ($Extend -and ($Large -or $Prior))) { throw "Choose one mode" }
if (-not ("HailTriples" -as [type])) {
Add-Type -CompilerOptions "/optimize+" -TypeDefinition @'
using System;
using System.Numerics;
using System.Threading.Tasks;
using System.Diagnostics;
using System.Collections.Generic;
public static class HailTriples {
    const int Limit=256;
    static readonly int[] D={4,6,9};
    static readonly int[] Next=new int[16];
    static int Pow3(int n){int v=1; while(n-->0)v*=3; return v;}
    static BigInteger Inverse(BigInteger a,BigInteger mod){
        BigInteger x=1;
        while((x*a)%mod!=1) x=(x*(2-a*x))&(mod-1);
        return x;
    }
    struct Part{public UInt128 lo,z;public ulong hi;}
    // Partial solutions for the first k steps, absent offsets set to zero.
    static Part[] First(int begin,int end,int k,int b){
        BigInteger P=BigInteger.Pow(27,k), Q=BigInteger.One<<(4*k);
        BigInteger mod=Q<<(4*b), neg=mod-Inverse(P,mod);
        var list=new Part[Pow3(end-begin)];
        for(int idx=0;idx<list.Length;idx++){
            BigInteger c=0;
            for(int j=begin,t=idx;j<end;j++,t/=3)
                c+=D[t%3]*(BigInteger.Pow(27,k-1-j)<<(4*j));
            BigInteger v=(neg*c)&(mod-1), lo=v&(Q-1);
            list[idx].lo=(UInt128)lo;
            list[idx].hi=(ulong)(v>>(4*k));
            list[idx].z=(UInt128)((P*lo+c)>>(4*k));
        }
        return list;
    }
    // B = sum_j d_{k+j} 16^j / 27^(k+j+1) mod 16^b
    static ulong[] Last(int k,int b,ulong mask){
        ulong[] v=new ulong[Pow3(b)];
        BigInteger mod=BigInteger.One<<(4*b);
        int count=1;
        for(int j=0;j<b;j++){
            ulong a=(ulong)((Inverse(BigInteger.Pow(27,k+j+1),mod)<<(4*j))&(mod-1));
            for(int i=0;i<count;i++){
                ulong t=v[i];
                v[2*count+i]=(t+9*a)&mask;
                v[count+i]=(t+6*a)&mask;
                v[i]=(t+4*a)&mask;
            }
            count*=3;
        }
        return v;
    }
    static string Direct(UInt128 y){
        BigInteger x=2*(BigInteger)y-1;
        string w="";
        for(;;){
            int code=0;
            for(int j=0;j<3;j++){
                x=3*x+1;
                int s=0; while(x.IsEven){x>>=1;s++;}
                if(s>2)return w;
                code=code*10+s;
            }
            if(code==112)w+="P";else if(code==121)w+="Q";else if(code==211)w+="R";else return w;
            if(w.Length>=Limit)throw new Exception("Extend depth limit");
        }
    }
    class Acc {
        public long[] counts=new long[Limit];
        public long[] overlap=new long[Limit];
        public UInt128[] min=new UInt128[Limit];
        public List<string> tails=new List<string>();
        public void Add(UInt128 y,int depth,int m,int show,string word){
            for(int d=m;d<=depth;d++){
                counts[d]++;
                if(y<=((UInt128)1<<112))overlap[d]++;
                if(min[d]==0||y<min[d]) min[d]=y;
            }
            if(depth>=show)tails.Add("tail "+depth+" "+(2*y-1)+" "+word);
        }
        public void Merge(Acc other){
            for(int j=0;j<Limit;j++){
                counts[j]+=other.counts[j];
                overlap[j]+=other.overlap[j];
                if(other.min[j]>0&&(min[j]==0||other.min[j]<min[j])) min[j]=other.min[j];
            }
            tails.AddRange(other.tails);
        }
    }
    public static void Go(int k,int b,int bits,int show,int workers){
        if(b>16||b<1||bits<=4*k||bits>=4*(k+b)||k>21||bits>120||workers<1)
            throw new Exception("Parameters out of range");
        Stopwatch sw=Stopwatch.StartNew();
        int m=k+b,width=4*b,keep=bits-4*k;
        ulong mask=ulong.MaxValue>>(64-width), maxHi=1UL<<keep;
        UInt128 lowMask=((UInt128)1<<(4*k))-1, P=(UInt128)BigInteger.Pow(27,k);
        for(int i=0;i<16;i++) Next[i]=(27*i+15)>>4;
        Part[] left=First(0,k/2,k,b), right=First(k/2,k,k,b);
        ulong[] vals=Last(k,b,mask);
        int binBits=Math.Min(width-keep,Math.Min(25,Math.Max(1,3*b/2)));
        int bins=1<<binBits, shift=width-binBits;
        // In-place bucket sort. No ordering inside a bin is required.
        int[] edges=new int[bins+1],cursor=new int[bins];
        foreach(ulong v in vals)edges[(int)(v>>shift)+1]++;
        for(int j=0;j<bins;j++)edges[j+1]+=edges[j];
        Array.Copy(edges,cursor,bins);
        for(int j=0;j<bins;j++){
            while(cursor[j]<edges[j+1]){
                int u=cursor[j];
                ulong v=vals[u];
                int target=(int)(v>>shift);
                int dest=cursor[target]++;
                if(target<j||dest>=edges[target+1])throw new Exception("bucket overflow");
                vals[u]=vals[dest]; vals[dest]=v;
            }
        }
        for(int j=0;j<bins;j++)if(cursor[j]!=edges[j+1])throw new Exception("bucket");
        Console.WriteLine($"ready k={k} b={b} m={m} bits={bits} bins={bins} prefix={(long)left.Length*right.Length} suffix={vals.Length} sec={sw.Elapsed.TotalSeconds:F2}");
        Acc all=new Acc();
        var opt=new ParallelOptions{MaxDegreeOfParallelism=workers};
        Parallel.For(0,left.Length,opt,()=>new Acc(),(a,state,acc)=>{
            Part u=left[a];
            for(int r=0;r<right.Length;r++){
                Part v=right[r];
                UInt128 total=u.lo+v.lo;
                ulong carry=(ulong)(total>>(4*k));
                ulong s=(u.hi+v.hi+carry)&mask;
                int bin=(int)(s>>shift);
                int last=(int)(((s-(maxHi-1))&mask)>>shift);
                for(;;){
                    int stop=edges[bin+1];
                    for(int h=edges[bin];h<stop;h++){
                        ulong high=(s-vals[h])&mask;
                        if(high>=maxHi)continue;
                        UInt128 y=(total&lowMask)+((UInt128)high<<(4*k));
                        if(y==0)throw new Exception("zero seed");
                        UInt128 z=u.z+v.z+P*high-P*carry;
                        // Work modulo 2^128. Each step loses at most four correct low bits.
                        int d=k;
                        for(;d<k+31;d++){
                            int res=(int)(z&15);
                            if(res!=4&&res!=5&&res!=14)break;
                            z=(z>>4)*27+(uint)Next[res];
                        }
                        if(d<m)throw new Exception("prefix failed");
                        string word=null;
                        if(d>=show||d>=k+31){
                            word=Direct(y);
                            if(word.Length<d||(d<k+31&&word.Length!=d))throw new Exception("direct mismatch");
                            d=word.Length;
                        }
                        acc.Add(y,d,m,show,word);
                    }
                    if(bin==last)break;
                    bin=(bin-1)&(bins-1);
                }
            }
            return acc;
        },acc=>{lock(all)all.Merge(acc);});
        int j0=m;
        while(j0<Limit&&all.counts[j0]>0){
            string w=Direct(all.min[j0]);
            if(w.Length<j0)throw new Exception("bad minimum");
            Console.WriteLine($"level {j0} {all.counts[j0]} {2*all.min[j0]-1} {w}");
            j0++;
        }
        if(j0==Limit)throw new Exception("depth overflow");
        Console.WriteLine($"empty {j0}");
        all.tails.Sort(StringComparer.Ordinal);
        foreach(string row in all.tails)Console.WriteLine(row);
        if(bits==72&&(all.counts[26]!=603||all.counts[27]!=114||all.counts[28]!=17||all.counts[29]!=3||j0!=30))
            throw new Exception("prior check");
        if(bits==120){
            long[] expected={6552290,1228814,230168,43014,7960,1435,246,42,8,1,0};
            for(int i=0;i<expected.Length;i++)
                if(all.overlap[37+i]!=expected[i])throw new Exception("overlap mismatch");
            Console.WriteLine("Overlap 2^113 levels 37..47 confirmed");
        }
        if(bits<=20){
            var test=new Acc();
            for(UInt128 y=1;y<=((UInt128)1<<bits);y++)test.Add(y,Direct(y).Length,m,Limit,null);
            for(int j=m;j<Limit;j++)if(test.counts[j]!=all.counts[j]||test.min[j]!=all.min[j])
                throw new Exception("small regression");
        }
        Console.WriteLine($"PASS {sw.Elapsed.TotalSeconds:F2}s");
    }
}
'@
}
if($Extend){[HailTriples]::Go(21,16,120,48,$Workers)}
elseif($Large){[HailTriples]::Go(19,16,112,44,$Workers)}
elseif($Prior){[HailTriples]::Go(12,11,72,28,$Workers)}
else{
    [HailTriples]::Go(3,3,17,10,$Workers)
    [HailTriples]::Go(4,3,20,11,$Workers)
    [HailTriples]::Go(3,5,20,11,$Workers)
}

