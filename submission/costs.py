"""Exact integer costs and a finite circuit check for ragged parity retrieval."""
import json
import sys

W = 32768
# The packaging script fills the parameter list. Tuples are (k, a, b, e).
POINTS = [(9, 15, 7, 1), (10, 17, 8, 0), (11, 18, 9, 1), (12, 20, 10, 1), (13, 22, 11, 0), (14, 23, 12, 0), (15, 25, 12, 1), (16, 26, 14, 0), (17, 28, 14, 1), (18, 30, 15, 1), (19, 32, 16, 0), (20, 32, 17, 1), (21, 35, 17, 0), (22, 35, 19, 1), (23, 38, 19, 1), (24, 40, 20, 0)]


def counts(n, a, b, e):
    m, z = 1 << a, 1 << b
    d = (n + m - 1) // m
    g = (d + z - 1) // z
    r = d - (g - 1) * z
    last = n - (d - 1) * m
    assert a >= 4 and b >= 2 and e in (0, 1) and g >= 3 and last >= 2
    reads = (n + W - 1) // W
    srv = dict(S=n, R=reads, B=reads, U=n, GA=2*n-d+e*(m-2), GP=0, Cq=m-e, Ca=d)
    u, v = 1 << (a//2), 1 << (a-a//2)
    gq = 2*u + 2*v - 8 + 2*(m-e)
    gr = d + 2*z - 4 + (g-1)*(2*z-1) + (2*r-1 if r>1 else 0) + 3*(g-1)
    return dict(n0=n, params=dict(a=a,b=b,e=e), servers=[srv, srv.copy()],
                GQ=gq, GR=gr, kc='perfect', kp='perfect')


def scores(p):
    s = p['servers'][0]
    return dict(W=W*s['R']+s['GA'], S=s['S'], C=s['Cq']+s['Ca'],
                L=p['GQ']+p['GR'], P=s['S']+s['GP'])


def native_points():
    return [counts(10**k, a, b, e) for k,a,b,e in POINTS]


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


def build_query(a,e):
    q = (1<<a)-e
    c = Circuit(a+q)
    x,y = c.tags(range(a//2)), c.tags(range(a//2,a))
    tags = [c.gate(8,x[j%len(x)],y[j//len(x)]) for j in range(q)]
    coins = list(range(a,a+q))
    return c, coins+[c.gate(6,h,z) for h,z in zip(tags,coins)]


def build_answer(n,a,e,side):
    m = 1<<a
    q = m-e
    c = Circuit(q+n)
    mask = list(range(q))
    if e:
        mask.append(c.fold(mask, 9 if side else 6))
    out=[]
    for start in range(0,n,m):
        out.append(c.fold([c.gate(8,mask[j],q+start+j) for j in range(min(m,n-start))]))
    return c,out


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


def check_small(n,a,b,e):
    """Every target and mask, with database linearity checked column by column."""
    p=counts(n,a,b,e)
    m,z=1<<a,1<<b
    q=m-e
    d=(n+m-1)//m
    w=(d-1).bit_length()
    qc,qo=build_query(a,e)
    rc,ro=build_decoder(d,b)
    assert qc.size()==p['GQ'] and rc.size()==p['GR']
    # One bit per tape. A stripe of 2**j ones alternates with zeros.
    tapes=1<<q
    mask=(1<<tapes)-1
    coins=[(mask//((1<<(2<<j))-1)) * (((1<<(1<<j))-1)<<(1<<j)) for j in range(q)]
    for i in range(m):
        v=qc.evaluate([mask*((i>>j)&1) for j in range(a)]+coins,mask)
        assert [v[j] for j in qo]==coins+[x^(mask if j==i else 0) for j,x in enumerate(coins)]
    checks=scan(qc,qo,[i+(t<<a) for t in unit_samples(q) for i in range(m)])
    for side in (0,1):
        ac,ao=build_answer(n,a,e,side)
        assert ac.size()==p['servers'][side]['GA']
        coeffs=coins[:]
        if e:
            bit=mask*side
            for x in coins:
                bit ^= x
            coeffs.append(bit)
        for i in range(n):
            v=ac.evaluate(coins+[mask if i==j else 0 for j in range(n)],mask)
            assert [v[j] for j in ao]==[coeffs[i%m] if h==i//m else 0 for h in range(d)]
        checks+=scan(ac,ao,[t+(x<<q) for t in unit_samples(q) for x in unit_samples(n)])
    # Any two d-bit replies are realizable together for each column
    # by requesting row 0 and selecting independent row combinations.
    pairs=unit_samples(2*d)
    rows=[j+(x<<w) for j in range(d) for x in pairs]
    v=rc.evaluate(planes(rows,rc.width),(1<<len(rows))-1)
    expect=sum((((x>>(x% (1<<w)+w))^(x>>(x% (1<<w)+w+d)))&1)<<j for j,x in enumerate(rows))
    assert v[ro[0]]==expect
    checks+=scan(rc,ro,rows)
    return dict(n=n,a=a,b=b,e=e,indices=n,tapes=tapes,substitutions_refuted=checks)


def small_case_test():
    tests=[check_small(n,a,b,e) for n,a,b in ((135,4,2),(152,4,2),(192,4,2)) for e in (0,1)]
    # Wider decoders also exercise tag extension and an unbalanced split.
    for a in (5,6,7):
        for e in (0,1):
            m=1<<a
            c,out=build_query(a,e)
            assert c.size()==counts(20*m,a,2,e)['GQ']
            data=[i+(t<<a) for i in range(m) for t in unit_samples(m-e)]
            v=c.evaluate(planes(data,c.width),(1<<len(data))-1)
            for j in range(m-e):
                assert v[out[m-e+j]]==v[out[j]]^sum(1<<h for h,x in enumerate(data) if x%m==j)
    c,out=build_decoder(36,3)
    assert c.size()==counts(36*16,4,3,0)['GR']
    rows=[j+(x<<6) for j in range(36) for x in unit_samples(72)]
    extra=scan(c,out,rows)
    return dict(passed=True,tests=tests,extended_query_widths=[5,6,7],extra_substitutions=extra)


if __name__=='__main__':
    request=json.load(sys.stdin)
    if request['mode']=='size':
        print(json.dumps([dict(point=p,scores=scores(p)) for p in native_points()]))
    elif request['mode']=='small_case_test':
        print(json.dumps(small_case_test()))
    else:
        raise ValueError('unknown mode')
