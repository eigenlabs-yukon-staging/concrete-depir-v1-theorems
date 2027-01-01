"""Storage-floor retrieval with recursive binary-digit selection."""
import json,sys
from functools import lru_cache
W=32768

@lru_cache(None)
def decode_cost(t):
    if t==1:return (0,0)
    return min(((1<<t)+decode_cost(i)[0]+decode_cost(t-i)[0],i) for i in range(1,t))

def groups(n,t):
    z=1<<t
    g=(n+z-1)//z
    r=n-(g-1)*z
    return g,r

@lru_cache(None)
def plan(n):
    if n==1:return 0,()
    choices=[]
    for t in range(1,n.bit_length()):
        g,r=groups(n,t)
        child,seq=plan(g)
        choices.append((decode_cost(t)[0]+2*n-g-(r==1)+child,(t,)+seq))
    return min(choices)

def point(n):
    assert n>=2 and n%2==0
    half=n//2
    reads=(half+W-1)//W
    cost,digits=plan(n)
    server=dict(S=half,R=reads,B=reads,U=half,GA=0,GP=0,Cq=0,Ca=half)
    return dict(n0=n,params=dict(digits=digits),servers=[server,server.copy()],
                GQ=0,GR=cost,kc='perfect',kp='perfect')

def scores(p):
    srv=p['servers'][0]
    return dict(W=W*srv['R'],S=srv['S'],C=srv['Ca'],L=p['GR'],P=srv['S'])

def native_points():return [point(10**k) for k in TRACKS]
def nominations():return []

class Circuit:
    def __init__(self,width):
        self.width=width
        self.gates=[]
    def add(self,t,x,y):
        self.gates.append((t,x,y))
        return self.width+len(self.gates)-1
    def run(self,values,mask):
        V=values.copy()
        assert len(V)==self.width
        for t,x,y in self.gates:V.append(eval_gate(t,V[x],V[y],mask))
        return V
    def tags(self,bits):
        if len(bits)==1:return [(bits[0],0),(bits[0],1)]
        i=decode_cost(len(bits))[1]
        left=self.tags(bits[:i]);right=self.tags(bits[i:])
        return [(self.add(1<<(2*p+q),x,y),1) for y,q in right for x,p in left]

def eval_gate(t,a,b,M):
    if t==6:return a^b
    return ((a if t&12 else ~a)&(b if t&10 else ~b))&M

def select(n):
    w=(n-1).bit_length()
    c=Circuit(w+n)
    data=list(range(w,w+n))
    used=0
    for t in plan(n)[1]:
        tags=c.tags(list(range(used,used+t)))
        used+=t
        parent=[]
        z=len(tags)
        for base in range(0,len(data),z):
            row=data[base:base+z]
            if len(row)==1:
                parent.append(row[0])
                continue
            terms=[c.add(8 if p else 4,d,x) for d,(x,p) in zip(row,tags)]
            u=terms[0]
            for v in terms[1:]:u=c.add(6,u,v)
            parent.append(u)
        data=parent
    assert len(data)==1 and used==w and len(c.gates)==plan(n)[0]
    return c,data[0]

def packed(n,all_data):
    w=(n-1).bit_length()
    count=(1<<n) if all_data else n+1
    mask=(1<<(count*n))-1
    rep=mask//((1<<n)-1)
    X=[sum((i>>j&1)<<i for i in range(n))*rep for j in range(w)]
    if all_data:
        X+=[(mask//((1<<(n<<j))+1))<<(n<<j) for j in range(n)]
    else:
        X+=[((1<<n)-1)<<(n*(j+1)) for j in range(n)]
    expected=0
    for i in range(n):expected|=X[w+i]&(rep<<i)
    return X,mask,expected

def check(n,all_data,scan):
    c,o=select(n)
    X,M,expected=packed(n,all_data)
    V=c.run(X,M)
    assert V[o]==expected
    if scan:
        edges=[[] for _ in V]
        for i,(t,x,y) in enumerate(c.gates,c.width):
            edges[x].append(i);edges[y].append(i)
        for i in range(c.width,len(V)):
            q=[i];reach={i}
            for a in q:
                for b in edges[a]:
                    if b not in reach:reach.add(b);q.append(b)
            A=V.copy();A[i]^=M
            for a in sorted(q[1:]):
                t,x,y=c.gates[a-c.width]
                A[a]=eval_gate(t,A[x],A[y],M)
            obs=A[o]^expected
            assert 0<(obs&V[i])<obs
            for j in range(len(V)):
                if j not in reach:assert 0<((V[i]^V[j])&obs)<obs
    return len(c.gates)

def small_case_test():
    exhaustive={n:check(n,True,True) for n in range(2,15,2)}
    basis={n:check(n,False,True) for n in (18,26,32,42,68,80,100,130,160,206)}
    for t in range(1,9):
        c=Circuit(t)
        tags=c.tags(list(range(t)))
        M=(1<<(1<<t))-1
        V=c.run([M//((1<<(1<<j))+1)<<(1<<j) for j in range(t)],M)
        assert [V[u] if p else M^V[u] for u,p in tags]==[1<<j for j in range(1<<t)]
        assert len(c.gates)==decode_cost(t)[0]
    return dict(passed=True,exhaustive=exhaustive,basis=basis)

def main():
    req=json.load(sys.stdin)
    assert req['k'] in TRACKS
    if req['mode']=='small_case_test':print(json.dumps(small_case_test()))
    else:
        assert req['mode']=='size'
        print(json.dumps([dict(point=p,scores={k:str(x) for k,x in scores(p).items()})
                          for p in native_points()]))

TRACKS=[9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]
if __name__=="__main__":main()
