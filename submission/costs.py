"""Pivoted matrix tables. Block width W. Coordinates are zero based."""
import sys,json
W=32768
POINTS = [(9, 30518, 15, 7, 1499), (9, 30518, 15, 7, 1780), (10, 76294, 17, 8, 4760), (11, 381470, 18, 9, 28184), (11, 381470, 18, 9, 57733), (12, 953675, 20, 10, 78832), (12, 953675, 20, 10, 144542), (13, 4768372, 21, 11, 616634), (13, 2384186, 22, 11, 668349), (14, 11920929, 23, 12, 1429378), (14, 11920929, 23, 12, 3341745), (14, 11920929, 23, 12, 3431782), (15, 29802323, 25, 12, 3673077), (15, 29802323, 25, 12, 8354364), (16, 74505806, 27, 13, 8650723), (16, 74505806, 27, 13, 20885908), (17, 372529030, 28, 14, 46505498), (17, 372529030, 28, 14, 104429618), (18, 931322575, 30, 15, 104286879), (18, 931322575, 30, 15, 261074122), (19, 2328306437, 32, 16, 282116459), (19, 2328306437, 32, 16, 652685337), (20, 11641532183, 33, 17, 1222550690), (20, 11641532183, 33, 17, 3263426708), (21, 29103830457, 35, 17, 3056376725), (21, 29103830457, 35, 17, 8158566774), (22, 72759576142, 37, 18, 7640941812), (22, 72759576142, 37, 18, 20396416935), (23, 363797880710, 38, 19, 38204709060), (23, 363797880710, 38, 19, 44104956356), (24, 909494701773, 40, 20, 95913651034), (24, 909494701773, 40, 20, 102641342548)]


def counts(m,b,a,r):
    k=1<<b
    u=1<<a
    H=(m+u-1)//u
    q=m-1
    h,t=divmod(q,r)
    z=1<<(b//2)
    assert b>=4 and a>=2 and H>=6 and H-(1<<((H-1).bit_length()-1))>=2
    assert m%u!=1 and r>=2 and h>=2
    T=(r+t)<<h
    S=T*k
    srv=dict(S=S,R=r*(k//W),B=r*(k//W),U=r*k,GA=(r-1)*k,
             GP=(T-r)*k,Cq=q,Ca=k)
    return dict(n0=m*k,params=dict(m=m,b=b,a=a,r=r),servers=[srv,dict(srv,GP=srv['GP']-k)],
                GQ=2*(u+H+q)-8, GR=3*k+2*(z+k//z)-7,kc="perfect",kp="perfect")


def scores(p):
    s=p['servers'][0]
    return dict(W=W*s['R']+s['GA'], S=s['S'], C=s['Cq']+s['Ca'],
                L=p['GQ']+p['GR'], P=s['S']+s['GP'])


def native_points():
    return [counts(*pt[1:]) for pt in POINTS]


def nominations():
    return []


class Circuit:
    def __init__(self, width):
        self.width = width
        self.nodes = [('i', j) for j in range(width)]
    def gate(self, truth, x, y):
        self.nodes.append(('g',truth,x,y))
        return len(self.nodes)-1
    def fold(self, xs, last=6):
        v = xs[0]
        for j, x in enumerate(xs[1:], 1):
            v = self.gate(last if j == len(xs)-1 else 6, v, x)
        return v
    def tags(self, xs):
        tags = [self.gate(1<<j,xs[1],xs[0]) for j in range(4)]
        for x in xs[2:]:
            tags = [self.gate(t,h,x) for t in (4,8) for h in tags]
        return tags
    def evaluate(self, xs, mask, flip=None):
        assert len(xs) == self.width
        v = list(xs)
        for _,t,x,y in self.nodes[self.width:]:
            p,q = v[x],v[y]
            val = ((~p & ~q if t&1 else 0) | (~p & q if t&2 else 0) |
                   (p & ~q if t&4 else 0) | (p & q if t&8 else 0)) & mask
            v.append(val ^ (mask if len(v)==flip else 0))
        return v
    def size(self):
        return len(self.nodes)-self.width


def build_query(m,a):
    w=(m-1).bit_length()
    q=m-1
    c=Circuit(w+q)
    u=1<<a
    H=(m+u-1)//u
    lo=c.tags(range(a))
    hi=c.tags(range(a,a+2))
    for j in range(a+2,w):
        step=len(hi)
        nxt=hi[:]
        for t in range(min(step,H-step)):
            nxt[t]=c.gate(4,hi[t],j)
            nxt.append(c.gate(8,hi[t],j))
        hi=nxt
    flags=[c.gate(8,lo[i%u],hi[i//u]) for i in range(q)]
    coins=list(range(w,w+q))
    return c,coins+[c.gate(6,x,y) for x,y in zip(flags,coins)]


def setup(m,r,side):
    # One lane. The constant zero entry uses the marker None.
    q=m-1
    c=Circuit(m)
    h,t=divmod(q,r)
    start=0
    tabs=[]
    for j in range(r):
        width=h+int(j<t)
        odd=side==1 and j==0
        tab=[q if odd else None]
        aux=[c.gate(6,q,start+i) for i in range(width-int(odd))]
        for s in range(1,1<<width):
            i=(s&-s).bit_length()-1
            rest=s^(1<<i)
            if not rest:
                wire=start+i if odd else aux[i]
            else:
                wire=c.gate(6,aux[i],tab[rest])
            tab.append(wire)
        tabs.append(tab)
        start+=width
    return c,tabs


def build_decoder(d,b):
    z = 1<<b
    w = (d-1).bit_length()
    c = Circuit(w+2*d)
    data = [c.gate(6,w+j,w+d+j) for j in range(d)]
    tags = c.tags(range(b))
    groups=[]
    for j in range(0,d,z):
        part = data[j:j+z]
        groups.append(part[0] if len(part)==1 else
                      c.fold([c.gate(8,t,x) for t,x in zip(tags,part)]))
    bit=b
    while len(groups)>1:
        nxt=[]
        for j in range(0,len(groups),2):
            if j+1==len(groups):
                nxt.append(groups[j])
            else:
                l = c.gate(4,groups[j],bit)
                h = c.gate(8,groups[j+1],bit)
                nxt.append(c.gate(6,l,h))
        groups=nxt
        bit+=1
    return c,groups


def planes(rows, width):
    return [sum(((v>>j)&1)<<i for i,v in enumerate(rows)) for j in range(width)]


def unit_samples(width):
    return [0]+[1<<j for j in range(width)]


def scan(c, out, rows):
    """Refute candidate replacements on concrete input witnesses."""
    mask=(1<<len(rows))-1
    inputs=planes(rows,c.width)
    normal=c.evaluate(inputs,mask)
    cases=0
    for i in range(c.width,len(c.nodes)):
        changed=c.evaluate(inputs,mask,i)
        care=0
        for j in out:
            care |= changed[j]^normal[j]
        assert care and (normal[i]&care) not in (0,care), ('constant',i)
        descendants={i}
        for j in range(i+1,len(c.nodes)):
            _,_,x,y=c.nodes[j]
            if x in descendants or y in descendants:
                descendants.add(j)
        cases+=2
        for j,w in enumerate(normal):
            if j in descendants:
                continue
            diff=(w^normal[i]) & care
            assert diff not in (0,care), ('wire',i,j)
            cases+=2
    return cases


def test_shape(m,b,a,r):
    k=1<<b
    p=counts(m,b,a,r)
    q=m-1
    w=q.bit_length()
    c,out=build_query(m,a)
    assert c.size()==p['GQ']
    rows=[j+(x<<w) for j in range(m) for x in unit_samples(q)]
    v=c.evaluate(planes(rows,c.width),(1<<len(rows))-1)
    expected=[((x>>w)^((1<<(x%(1<<w))) & ((1<<q)-1))) for x in rows]
    assert [v[i] for i in out]==planes([x>>w for x in rows],q)+planes(expected,q)
    changes=scan(c,out,rows)
    for side in (0,1):
        cp,tabs=setup(m,r,side)
        assert cp.size()*k==p['servers'][side]['GP']
        assert sum(map(len,tabs))*k==p['servers'][side]['S']
        changes+=scan(cp,[x for t in tabs for x in t if x is not None],unit_samples(m))
        v=cp.evaluate([1<<j for j in range(m)],(1<<m)-1)
        start=0
        for j,tab in enumerate(tabs):
            for s,wire in enumerate(tab):
                value=0 if wire is None else v[wire]
                assert value==(s<<start)^(((s.bit_count()%2)^int(side and not j))<<q)
            start+=len(tab).bit_length()-1
        assert start==q
    # Check answer and decoder on complete linear bases.
    ac=Circuit(r)
    ao=[ac.fold(list(range(r)))]
    assert ac.size()*k==p['servers'][0]['GA']
    assert ac.evaluate([1<<j for j in range(r)],(1<<r)-1)[ao[0]]==(1<<r)-1
    changes+=scan(ac,ao,unit_samples(r))
    rc,ro=build_decoder(k,b//2)
    assert rc.size()==p['GR']
    rows=[j+(x<<b) for j in range(k) for x in unit_samples(2*k)]
    v=rc.evaluate(planes(rows,rc.width),(1<<len(rows))-1)
    expect=sum((((x>>((x%k)+b))^(x>>((x%k)+b+k)))&1)<<i for i,x in enumerate(rows))
    assert v[ro[0]]==expect
    changes+=scan(rc,ro,rows)
    return dict(m=m,b=b,a=a,r=r,refuted=changes)


def small_case_test():
    # Tiny virtual blocks (one stripe) for circuit tests only.
    global W
    prev=W
    try:
        W=16
        res=[test_shape(*t) for t in [(22,4,2,6),(24,5,2,5),(27,4,2,9),(60,4,3,14)]]
    finally:
        W=prev
    return dict(passed=True,shapes=res)


if __name__=='__main__':
    request=json.load(sys.stdin)
    if request['mode']=='size':
        print(json.dumps([dict(point=p,scores=scores(p)) for p in native_points()]))
    elif request['mode']=='small_case_test':
        print(json.dumps(small_case_test()))
    else:
        raise ValueError('unknown mode')
