import importlib.util,os,random
path=os.path.join(os.path.dirname(os.path.abspath(__file__)),"costs.py")
spec=importlib.util.spec_from_file_location("costs",path)
costs=importlib.util.module_from_spec(spec)
spec.loader.exec_module(costs)
tiny,shape,query,answer,recon,truth,gate,columns=(getattr(costs,x) for x in "tiny shape query answer recon truth gate columns".split())

def scan(C,O,X,M,full=True):
    V=truth(X,C.g,M);d=len(X)
    fan=[[] for _ in V]
    for i,(_,a,b) in enumerate(C.g,d):
        fan[a].append(i);fan[b].append(i)
    flags=[]
    for i in range(d,len(V)):
        reach={i};q=[i]
        for u in q:
            for v in fan[u]:
                if v not in reach:reach.add(v);q.append(v)
        W=V.copy();W[i]^=M
        for u in sorted(q[1:]):
            t,a,b=C.g[u-d];W[u]=gate(t,W[a],W[b],M)
        obs=0
        for o in O:obs|=V[o]^W[o]
        if not 0<(obs&V[i])<obs:flags.append((i,'constant'))
        for j in (range(len(V)) if full else C.g[i-d][1:]):
            if j not in reach and not 0<((V[j]^V[i])&obs)<obs:flags.append((i,j))
    return flags

def sample():
    N,e,R=tiny()
    h,b,K,T=shape(N,e);m=h*b
    C,E,Q=query(N,e,R)
    A,U=answer(N,e,0);B,V=answer(N,e,1)
    H,J=recon(m)
    rng=random.Random(9713)
    D=64*N;M=(1<<D)-1
    x=columns(N);X=[u*(M//((1<<N)-1)) for u in x]
    Z=[rng.getrandbits(D) for _ in range(m-1)]
    raw=[rng.getrandbits(D) for _ in range(N)]
    y=C.run(X+Z,E+Q,M)
    a=A.run(raw+Z,U,M);b2=B.run(raw+y[m:],V,M)
    for name,c,o,ins in [('Q',C,E+Q,X+Z),('A0',A,U,raw+Z),('A1',B,V,raw+y[m:]),('R',H,J,y[:m]+a+b2)]:
        flags=scan(c,o,ins,M)
        print(name,len(c.g),len(flags),flags[:5])
        assert not flags

if __name__=='__main__':sample()
