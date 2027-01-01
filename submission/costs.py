"""Blockwise private partitions. All scored counts are closed forms."""
import json
import sys

POINTS = [(9, 60, 9), (10, 598, 9), (11, 1492, 11), (12, 7452, 12), (13, 18628, 14), (14, 46568, 16), (15, 232832, 17), (16, 582078, 19), (17, 1455192, 21), (18, 7275958, 22), (19, 18189896, 24), (20, 45474736, 26), (21, 227373676, 27), (22, 568434190, 29), (23, 1421085472, 31), (24, 7105427358, 32)]


def counts(t, a, b=15):
    assert t >= 4 and t%2==0 and a>=2 and b>=2
    d,w = 1<<a,1<<b
    n = t*d*w
    A = dict(S=n,R=t*d,B=t*d,U=n,GA=(t-1)*a+(t-1)*d*w,GP=0,Cq=(t-1)*a,Ca=d*w)
    B = dict(S=n,R=t,B=t,U=t*w,GA=0,GP=0,Cq=t*a,Ca=t*w)
    return dict(n0=n, params=dict(t=t,a=a,b=b), servers=[A,B],
                GQ=2*t-4+(4*t-1)*a,GR=2*w-4+(d+t)*(2*w-1)+3*(d-1)+2*t,
                kp='perfect',kc='perfect')


def native_points():
    return [counts(t,a) for k,t,a in POINTS]


def nominations():
    return []


def scores(p):
    A,B=p['servers']
    return dict(W=(A['R']<<p['params']['b'])+A['GA'],S=A['S'],
                C=max(A['Cq']+A['Ca'],B['Cq']+B['Ca']),L=p['GQ']+p['GR'],P=A['S'])


class Gates:
    def __init__(self,width):
        self.width=width
        self.ops=[]
    def gate(self,op,x,y):
        self.ops.append((op,x,y))
        return self.width+len(self.ops)-1
    def tags(self,inputs,t):
        z=[self.gate(j+12,inputs[0],inputs[1]) for j in range(4)]
        for bit,x in enumerate(inputs[2:],2):
            more=min(t,2<<bit)-(1<<bit)
            z=[self.gate(4,p,x) for p in z[:more]]+z[more:]+[self.gate(8,p,x) for p in z[:more]]
        assert len(z)==t
        return z
    def mux(self,flag,x,y):
        return self.gate(6,self.gate(8,x,flag),self.gate(4,y,flag))
    def fold(self,values):
        u=values[0]
        for v in values[1:]:
            u=self.gate(6,u,v)
        return u
    def run(self,values,mask,flip=-1):
        assert len(values)==self.width
        v=values[:]
        for op,i,j in self.ops:
            x,y=v[i],v[j]
            if op==6: z=x^y
            elif op==4: z=x&~y
            elif op==8: z=x&y
            elif op==1: z=~x
            else: z=(x if op&1 else ~x)&(y if op&2 else ~y)
            v.append((z&mask)^(mask if len(v)==flip else 0))
        return v


def query(t,a):
    h=(t-1).bit_length()
    c=Gates(h+(t+1)*a)
    tags=c.tags(list(range(h)),t)
    U=list(range(h+a,c.width))
    R=[c.mux(tags[r],h+j,U[r*a+j]) for r in range(t) for j in range(a)]
    V=[c.gate(6,R[j],R[r*a+j]) for r in range(1,t) for j in range(a)]
    return c, tags+R[:a]+V+U


def answer(t,a,b):
    d,w=1<<a,1<<b
    # Two circuits separated by the block-read layer.
    pre=Gates((t-1)*a)
    neg=[pre.gate(1,i,i) for i in range((t-1)*a)]
    addresses=[[neg[r*a+j] if k>>j&1 else r*a+j for j in range(a)] for r in range(t-1) for k in range(d)]
    post=Gates(t*d*w)
    out=[post.fold([r*d*w+i for r in range(t)]) for i in range(d*w)]
    return pre,addresses,post,out


def reconstruct(t,a,b):
    d,w=1<<a,1<<b
    off=t+a+b
    c=Gates(off+(t+d)*w)
    flags=c.tags(list(range(t+a,off)),w)
    bits=[c.fold([c.gate(8,off+j*w+i,y) for i,y in enumerate(flags)]) for j in range(d+t)]
    part=bits[:d]
    for j in range(a):
        part=[c.mux(t+j,part[i+1],part[i]) for i in range(0,len(part),2)]
    out=c.fold(part+[c.gate(4,x,r) for r,x in enumerate(bits[d:])])
    return c,[out]


def planes(values,n):
    return [sum(((x>>j)&1)<<i for i,x in enumerate(values)) for j in range(n)]


def scan(c,O,inputs,size):
    # Bit-parallel care masks on witness executions. The analytic proof
    # separately covers read nodes and cross-layer substitutions.
    mask=(1<<size)-1
    base=c.run(inputs,mask)
    total=0
    for i in range(c.width,len(base)):
        changed=c.run(inputs,mask,i)
        care=0
        for j in O:
            care|=changed[j]^base[j]
        descendants={i}
        for j in range(i+1,len(base)):
            _,x,y=c.ops[j-c.width]
            if x in descendants or y in descendants:
                descendants.add(j)
        assert care and (base[i]&care) not in (0,care)
        total+=2
        for j,x in enumerate(base):
            if j not in descendants:
                assert ((x^base[i])&care) not in (0,care),(i,j)
                total+=2
    return total


def test(t,a,b):
    p=counts(t,a,b)
    d,w=1<<a,1<<b
    q,qo=query(t,a)
    pre,addr,post,ao=answer(t,a,b)
    c,co=reconstruct(t,a,b)
    assert len(q.ops)==p['GQ'] and len(c.ops)==p['GR']
    assert len(pre.ops)+len(post.ops)==p['servers'][0]['GA']
    h=(t-1).bit_length()
    # All U, packed in one truth column per bit.
    width=t*a
    nt=1<<width
    mask=(1<<nt)-1
    coins=[mask//((1<<(2<<j))-1)*(((1<<(1<<j))-1)<<(1<<j)) for j in range(width)]
    for r in range(t):
        for l in range(d):
            inp=[mask*((r>>j)&1) for j in range(h)]+[mask*((l>>j)&1) for j in range(a)]+coins
            v=q.run(inp,mask)
            assert [v[x] for x in qo[:t]]==[mask*int(i==r) for i in range(t)]
            X=[v[x] for x in qo[t:t+a]]
            V=[v[x] for x in qo[t+a:t+t*a]]
            U=[v[x] for x in qo[t+t*a:]]
            assert U==coins
            assert X==([mask*((l>>s)&1) for s in range(a)] if r==0 else U[:a])
            vv=pre.run(V,mask)
            for i,row in enumerate(addr):
                k,j=divmod(i+d,d)
                for s,x in enumerate(row):
                    base=(mask*((l>>s)&1)) if k==r else U[k*a+s]
                    assert vv[x]==base^X[s]^(mask*((j>>s)&1))
    # The folds are linear. Each read-bit basis vector contributes
    # to just the correct output. Check the complete post-read graph.
    D=post.width
    units=[1<<j for j in range(D)]
    vv=post.run(units,(1<<D)-1)
    assert [vv[j] for j in ao]==[sum(1<<(r*d*w+i) for r in range(t)) for i in range(d*w)]
    trials=[r+(l<<h)+(x<<(h+a)) for x in [0]+[1<<i for i in range(width)] for l in range(d) for r in range(t)]
    num=scan(q,qo,planes(trials,q.width),len(trials))
    num+=scan(post,ao,units,D)
    # Decoder is linear in the two full replies at every fixed control.
    # Each bit of the result should select the specified reply coordinates.
    size=(t+d)*w
    m=(1<<size)-1
    samples=[]
    for r in range(t):
        for k in range(d):
            for j in range(w):
                aux=(1<<r)|(k<<t)|(j<<(t+a))
                targets=(1<<(k*w+j))+sum(1<<((d+i)*w+j) for i in range(t) if i!=r)
                inp=[m*((aux>>i)&1) for i in range(t+a+b)]+[1<<i for i in range(size)]
                assert c.run(inp,m)[co[0]]==targets
                samples.extend(aux+(x<<(t+a+b)) for x in [0]+[1<<i for i in range(size)])
    num+=scan(c,co,planes(samples,c.width),len(samples))
    # Check end-to-end, using basis masks to represent the database.
    # The general address identity above covers all tapes.
    for r in range(t):
        for l in range(d):
            for k in range(d):
                for seed in range(d):
                    U=[(seed+i)%d for i in range(t)]
                    if k!=(l if r==0 else U[0]):continue
                    V=[k^(l if i==r else U[i]) for i in range(t)]
                    fetched=[units[(i*d+(j^V[i]))*w+s] for i in range(t) for j in range(d) for s in range(w)]
                    result=post.run(fetched,(1<<D)-1)
                    replies=[result[x] for x in ao]+[units[(i*d+U[i])*w+s] for i in range(t) for s in range(w)]
                    for j in range(w):
                        aux=(1<<r)|(k<<t)|(j<<(t+a))
                        inp=[((1<<D)-1)*((aux>>i)&1) for i in range(t+a+b)]+replies
                        assert c.run(inp,(1<<D)-1)[co[0]]==units[(r*d+l)*w+j]
    return dict(t=t,a=a,b=b,tapes=nt,indices=p['n0'],substitutions_refuted=num)


def small_case_test():
    return dict(passed=True, cases=[test(4,2,2),test(6,2,2),test(4,2,3)])


if __name__=='__main__':
    mode=json.load(sys.stdin)['mode']
    if mode=='size':
        print(json.dumps([dict(point=p,scores=scores(p)) for p in native_points()]))
    elif mode=='small_case_test':
        print(json.dumps(small_case_test()))
    else:
        raise ValueError('unknown mode')
