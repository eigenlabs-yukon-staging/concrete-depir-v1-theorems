"""clique-pack rebuild core: bundled signed compiler, native (bypass-pruned) rank circuit, gate-level
query circuit (E layer + second query) and reconstruction, as plain netlists.

Netlist convention (Net): node 0 unused; node = ('in', name) or (table, a, b) with a, b node ids >= 1,
table bit (2*va + vb) as in the track scanner. Signed literals (~x) are absorbed into tables.
"""
import sys,json,math,itertools
from itertools import combinations, product
from math import comb

BLOCK = 32768

BRANCHES = {}


def hit(name):
    BRANCHES[name] = BRANCHES.get(name, 0) + 1


def base(wire):
    return wire if wire >= 0 else ~wire


# ------------------------------------------------------------------ bundled compiler (verbatim logic)
class Diagram:
    def __init__(self):
        self.nodes = [(-1, 0, 0)]
        self.index = {}
        self.memo = {}

    def node(self, level, low, high):
        if low == high:
            return low
        if low < 0:
            return ~self.node(level, ~low, ~high)
        key = level, low, high
        if key not in self.index:
            self.index[key] = len(self.nodes)
            self.nodes.append(key)
        return self.index[key]

    def children(self, wire, level):
        top, low, high = self.nodes[base(wire)]
        if top != level:
            return wire, wire
        return (low, high) if wire >= 0 else (~low, ~high)

    def gate(self, table, left, right):
        if left < 0:
            table = (table >> 2) | ((table & 3) << 2)
            left = ~left
        if right < 0:
            table = ((table & 10) >> 1) | ((table & 5) << 1)
            right = ~right
        if left > right:
            table = (table & 9) | ((table & 2) << 1) | ((table & 4) >> 1)
            left, right = right, left
        if table & 1:
            return ~self.gate(table ^ 15, left, right)
        if left == 0 or left == right:
            return right if table >> (3 if left else 1) & 1 else 0
        if table in (0, 10, 12):
            return {0: 0, 10: right, 12: left}[table]
        key = table, left, right
        if key not in self.memo:
            level = max(self.nodes[left][0], self.nodes[right][0])
            first = self.children(left, level)
            second = self.children(right, level)
            low = self.gate(table, first[0], second[0])
            high = self.gate(table, first[1], second[1])
            self.memo[key] = self.node(level, low, high)
        return self.memo[key]


def threshold(circuit, bits, bound):
    if not bound:
        return -1
    if bound >= 1 << len(bits):
        return 0
    start = (bound & -bound).bit_length() - 1
    flag = bits[start]
    for offset in range(start + 1, len(bits)):
        flag = circuit.gate(8 if bound >> offset & 1 else 14, flag, bits[offset])
    return flag


class Circuit:
    def __init__(self, count):
        self.diagram = Diagram()
        self.count = count
        self.bits = tuple(range(1, (count - 1).bit_length() + 1))
        inputs = [self.diagram.node(pos, 0, -1) for pos in range(len(self.bits))]
        valid = ~threshold(self.diagram, inputs, count)
        self.functions = [0] + [self.diagram.gate(8, bit, valid) for bit in inputs]
        self.wires = {function: index for index, function in enumerate(self.functions)}
        self.nodes = [None] * len(self.functions)

    def gate(self, table, first, second):
        if first < 0:
            table = (table >> 2) | ((table & 3) << 2)
            first = ~first
        if second < 0:
            table = ((table & 10) >> 1) | ((table & 5) << 1)
            second = ~second
        value = self.diagram.gate(table, self.functions[first], self.functions[second])
        target = base(value)
        if target not in self.wires:
            self.wires[target] = len(self.nodes)
            self.nodes.append((table ^ (15 if value < 0 else 0), first, second))
            self.functions.append(target)
        wire = self.wires[target]
        return ~wire if value < 0 else wire

    def size(self, outputs):
        stack = list(map(base, outputs))
        live = set()
        while stack:
            wire = stack.pop()
            if self.nodes[wire] and wire not in live:
                live.add(wire)
                stack.extend(self.nodes[wire][1:])
        return len(live)


def union(circuit, wires):
    bits = list(wires)
    while len(bits) > 1:
        bits = [circuit.gate(14, bits[pos], bits[pos + 1]) if pos + 1 < len(bits) else bits[pos]
                for pos in range(0, len(bits), 2)]
    return bits[0] if bits else 0


def select(circuit, flags, values, width):
    return [union(circuit, (flag for flag, value in zip(flags, values) if (value >> digit) & 1))
            for digit in range(width)]


def subtract(circuit, bits, other):
    result = []
    borrow = 0
    for first, second in zip(bits, other):
        half = circuit.gate(6, first, second)
        result.append(circuit.gate(6, half, borrow))
        low = circuit.gate(8, ~first, second)
        high = circuit.gate(8, ~half, borrow)
        borrow = circuit.gate(14, low, high)
    return result


def divide(circuit, bits, count, width):
    bounds = [pos * width for pos in range(count)]
    marks = [threshold(circuit, bits, bound) for bound in bounds] + [0]
    flags = [circuit.gate(8, left, ~right) for left, right in zip(marks, marks[1:])]
    starts = select(circuit, flags, bounds, (width - 1).bit_length())
    return flags, subtract(circuit, bits, starts)


def rank_build(groups, count, copies):
    """The rank circuit: component flags, role-0/1/2 block flags, degree-3/2/1 position flags."""
    total = comb(groups, 3)
    circuit = Circuit(total * count ** 3 * copies)
    components, index = divide(circuit, circuit.bits, copies, total * count ** 3)
    parts = dict(components=list(components), blocks=[], positions=[])
    for role in range(3):
        flags, index = divide(circuit, index, count, total * count ** (2 - role))
        parts['blocks'].append(list(flags))
    for degree in (3, 2, 1):
        width = groups + degree - 3
        bounds = [comb(pos, degree) for pos in range(degree - 1, width)]
        marks = [threshold(circuit, index, bound) for bound in bounds] + [0]
        flags = [circuit.gate(8, left, ~right) for left, right in zip(marks, marks[1:])]
        parts['positions'].append(list(flags))
        if degree > 1:
            digits = (comb(width - 1, degree - 1) - 1).bit_length()
            starts = select(circuit, flags, bounds, digits)
            index = subtract(circuit, index, starts)
    outputs = parts['components'] + sum(parts['blocks'], []) + sum(parts['positions'], [])
    return circuit, outputs, parts


# ------------------------------------------------------------------ bundled direct-consumer bypass pass
def mapped(wires, literal):
    return wires[literal] if literal >= 0 else ~wires[~literal]


def uses(nodes, outputs):
    terminal = set(map(base, outputs))
    active = set()
    consumers = {}
    stack = list(terminal)
    while stack:
        wire = stack.pop()
        if wire in active or not nodes[wire]:
            continue
        active.add(wire)
        table, left, right = nodes[wire]
        consumers.setdefault(left, []).append((wire, right, (table & 3) ^ (table >> 2)))
        consumers.setdefault(right, []).append(
            (wire, left, ((table ^ (table >> 1)) & 1) | (((table >> 1) ^ (table >> 2)) & 2)))
        stack.extend((left, right))
    return active, consumers


def substitute(nodes, available, consumers):
    edited = set()
    chosen = {}
    for wire, alternative in sorted(available.items()):
        targets = {target for target, other, condition in consumers.get(wire, [])}
        if wire in edited or targets & edited:
            continue
        for target in targets:
            table, left, right = nodes[target]
            if left == wire:
                left = base(alternative)
                if alternative < 0:
                    table = (table >> 2) | ((table & 3) << 2)
            else:
                assert right == wire
                right = base(alternative)
                if alternative < 0:
                    table = ((table & 10) >> 1) | ((table & 5) << 1)
            assert left and right and left != right
            nodes[target] = table, left, right
        chosen[wire] = alternative
        edited.update(targets | {wire})
    return chosen


def prune(circuit, outputs):
    """Direct-consumer bypass rounds (the native board circuit). Returns nodes, rounds."""
    nodes = circuit.nodes.copy()
    values = circuit.functions
    gate = circuit.diagram.gate
    roots = set(map(base, outputs))
    rounds = []

    def unchanged(target, wire, alternative):
        table, left, right = nodes[target]
        first = mapped(values, alternative if left == wire else left)
        second = mapped(values, alternative if right == wire else right)
        return gate(table, first, second) == values[target]

    while True:
        active, consumers = uses(nodes, outputs)
        available = {}
        for wire in sorted(active - roots):
            targets = consumers.get(wire, [])
            if any(condition == 3 for target, other, condition in targets):
                continue
            for candidate in (0, *nodes[wire][1:]):
                for alternative in (candidate, ~candidate):
                    if all(unchanged(target, wire, alternative) for target, other, condition in targets):
                        available[wire] = alternative
                        break
                if wire in available:
                    break
        chosen = substitute(nodes, available, consumers)
        if not chosen:
            break
        hit('rank bypass round applied')
        rounds.append(sorted(chosen.items()))
    for wire in active:
        table, left, right = nodes[wire]
        assert gate(table, mapped(values, left), mapped(values, right)) == values[wire]
    return nodes, rounds


# ------------------------------------------------------------------ netlist
class Net:
    def __init__(self):
        self.nodes = [None]
        self.names = {}

    def input(self, name):
        self.nodes.append(('in', name))
        self.names[name] = len(self.nodes) - 1
        return len(self.nodes) - 1

    def gate(self, table, a, b):
        if a < 0:
            table = (table >> 2) | ((table & 3) << 2)
            a = ~a
        if b < 0:
            table = ((table & 10) >> 1) | ((table & 5) << 1)
            b = ~b
        assert a > 0 and b > 0 and a != b, (a, b)
        self.nodes.append((table, a, b))
        return len(self.nodes) - 1

    def live(self, outputs):
        seen = set()
        stack = [base(o) for o in outputs]
        while stack:
            u = stack.pop()
            if u in seen:
                continue
            seen.add(u)
            nd = self.nodes[u]
            if nd[0] != 'in':
                stack.extend(nd[1:])
        return seen

    def size(self, outputs):
        return sum(1 for u in self.live(outputs) if self.nodes[u][0] != 'in')


def raw(C,O,net,I):
    nodes,_=prune(C,O)
    wire=dict(zip(C.bits,I))
    def lit(w):
        if w<0:return ~lit(~w)
        if w not in wire:
            t,a,b=nodes[w]
            wire[w]=net.gate(t,lit(a),lit(b))
        return wire[w]
    return [lit(w) for w in O]

def ranks(h,b):
    return math.comb(h+1,3)*b-math.comb(h,2)

def upper(h,b):
    S=ranks(h,b)
    c=Circuit(S)
    Z,X=divide(c,c.bits,b,math.comb(h+1,3))
    positions=[]
    for p in (3,2,1):
        width=h+1+p-3
        starts=[math.comb(j,p) for j in range(p-1,width)]
        marks=[threshold(c,X,w) for w in starts]+[0]
        flags=[c.gate(8,a,~v) for a,v in zip(marks,marks[1:])]
        positions.append([0]*(p-1)+flags+[0]*(3-p))
        if p>1:
            digits=(math.comb(width-1,p-1)-1).bit_length()
            X=subtract(c,X,select(c,flags,starts,digits))
    K,J,I=positions
    split=b//2
    B=K[h]
    left=c.gate(8,B,union(c,Z[:split]))
    right=c.gate(8,B,~left)
    G0=[union(c,[c.gate(8,I[g],~right),c.gate(8,J[g],right)]) for g in range(h)]
    G1=[union(c,[c.gate(8,J[g],~left),c.gate(8,I[g],left)]) for g in range(h)]
    G2=[union(c,[K[g],c.gate(8,I[g],right),c.gate(8,J[g],left)]) for g in range(h)]
    direct=[c.gate(8,v,~B) for v in Z]
    delta=[c.gate(8,B,c.gate(14,Z[j],Z[j+split])) for j in range(split)]
    return c,G0+G1+G2+direct+delta

def build(h,b,d):
    n=ranks(h,b)*b*b*d
    net=Net()
    I=[net.input(('x',j)) for j in range((n-1).bit_length())]
    Z=[net.input(('z',j)) for j in range(h*b)]
    X=I
    values=[]
    bounds=[]
    for k in [d,b,b]:
        c=Circuit(n)
        n//=k
        flags,rem=divide(c,c.bits,k,n)
        out=emit(c,flags+rem,net,X)
        values.append(out[:k]);X=out[k:]
        bounds.append(len(net.nodes)-1)
    comp,A,F=values
    c,O=upper(h,b)
    flags=emit(c,O,net,X)
    bounds.append(len(net.nodes)-1)
    direct=flags[3*h:3*h+b]
    delta=flags[3*h+b:]
    M=[]
    for i in range(b):
        v=direct[i]
        for j,y in enumerate(delta,1):
            v=net.gate(6,v,net.gate(8,y,A[(i-j)%b]))
        M.append(v)
    letters=[A,M,F]
    E=[]
    for g in range(h):
        for a in range(b):
            L=[net.gate(8,flags[r*h+g],letters[r][a]) for r in range(3)]
            v=L[0]
            for u in L[1:]:v=net.gate(6,v,u)
            E.append(v)
    q=[net.gate(6,y,z) for y,z in zip(E,Z)]
    return net,I,Z,q,comp,E,bounds
fixes=[[[1010335690, 383, 535], [1010335690, 384, 535], [77718130, 856, 855], [77718130, 922, 1045], [77718130, 961, 778], [77718130, 962, 778], [77718130, 972, 1088], [77718130, 975, 904], [2100490, 877, 762], [56770, 380, 379], [56770, 394, 393], [56770, 403, 402], [56770, 413, 412], [56770, 422, 421], [56770, 498, 208], [56770, 499, 208], [56770, 929, 843], [56770, 930, 889]], [[77718130, 964, 963], [77718130, 1087, 1086], [2100490, 873, 600], [56770, 921, 916]], [[130, 74, 56], [130, 132, 12], [130, 136, 16]]]
def emit(C,O,net,I):
    tmp=Net()
    bits=[tmp.input(i) for i in C.bits]
    out=raw(C,O,tmp,bits)
    for edits in fixes:
        edit={}
        def copy(n,inputs):
            wire=dict(zip(bits,inputs))
            def lit(w):
                if w<0:return ~lit(~w)
                if w not in wire:
                    if w in edit:wire[w]=lit(edit[w])
                    else:
                        t,a,b=tmp.nodes[w]
                        wire[w]=n.gate(t,lit(a),lit(b))
                return wire[w]
            return [lit(w) for w in out]
        for n,u,v in edits:
            if n!=C.count:continue
            edit[u]=v
            check=copy(C.diagram,C.functions[1:1+len(bits)])
            assert check==[mapped(C.functions,w) for w in O]
        new=Net()
        inputs=[new.input(i) for i in C.bits]
        out=copy(new,inputs);tmp=new
    wire=dict(zip(bits,I))
    for i in range(1+len(bits),len(tmp.nodes)):
        t,a,b=tmp.nodes[i];wire[i]=net.gate(t,wire[a],wire[b])
    return [mapped(wire,w) for w in out]
def ev(t,x,y,mask):
    if t==8:return x&y
    if t==6:return x^y
    if t==14:return x|y
    if t==2:return ~x&y
    if t==4:return x&~y
    return ((~x&~y if t&1 else 0)|(~x&y if t&2 else 0)|(x&~y if t&4 else 0)|(x&y if t&8 else 0))&mask

def records(h,b,d):
    out=[]
    # Enumerate the ordinary triples and the extra role cases in high-rank order.
    for c in range(d):
        for A in range(b):
            for F in range(b):
                for z in range(b):
                    for k in range(h+(z!=b-1)):
                        for j in range(k):
                            for i in range(j):
                                if k<h:triple=(i*b+A,j*b+z,k*b+F)
                                else:
                                    u,v=(i,j) if z<b//2 else (j,i)
                                    other=(A+(z%(b//2))+1)%b
                                    triple=(u*b+A,u*b+other,v*b+F)
                                out.append((c,tuple(sorted(triple))))
    assert len(out)==len(set(out))==d*(comb(h*b,3)-h*comb(b,3))
    return out

def simulate(net,X,O,M):
    V=[0]+list(X)
    for t,a,b in net.nodes[len(V):]:V.append(ev(t,V[a],V[b],M))
    return [mapped(V,w)&M for w in O]

def check_query(h,b,d):
    net,I,Z,q,C,E,bounds=build(h,b,d)
    rec=records(h,b,d)
    n=len(rec);M=(1<<n)-1
    assert len(net.live(q+C))==len(net.nodes)-1
    X=[sum(((j>>i)&1)<<j for j in range(n)) for i in range(len(I))]
    expected=[sum((a in A)<<j for j,(_,A) in enumerate(rec)) for a in range(h*b)]
    expected.extend(sum((r==c)<<j for j,(r,_) in enumerate(rec)) for c in range(d))
    # Each output involving random bits is an XOR with its own independent input.
    assert all(net.nodes[v]==(6,e,z) for v,e,z in zip(q,E,Z))
    assert all(x not in Z and y not in Z for t,x,y in net.nodes[1+len(I)+len(Z):q[0]])
    for z in (0,M):
        assert simulate(net,X+[z]*len(Z),q+C+E,M)==[a^z for a in expected[:h*b]]+expected[h*b:]+expected[:h*b]
    return n,net.size(q+C)

def Hcount(x):return (1<<x)-1-x-comb(x,2)
def designs(b,k):
    bins=[b//k+int(i<b%k) for i in range(k)]
    for i in range(k):yield bins[i],bins[(i+1)%k],True
    for i,j in combinations(range(k),2):
        if j-i not in (1,k-1):yield bins[i],bins[j],False

def inner_cost(x,y,aug):
    if not aug:return ((1<<x)-1)*((1<<y)-1)-x*y
    A=(1<<x)-1-x
    return 2*Hcount(x)+y*A+A*((1<<y)-1)+x*((1<<y)-1-y)

def side(h,b,d,k):
    m=h*b;T=b*b;L=comb(k,2)
    assert 3<=k<=b and d*m<=BLOCK
    r=T+h*L
    u=d*(T*m+h*L*(m-b))
    blocks=T*(1<<h)+h*sum(1<<(x+y) for x,y,aug in designs(b,k))
    shared=sum((h-1-j)*((1<<j)-1-j) for j in range(h))
    ext=2*(h*Hcount(h-1)+(m-h)*Hcount(h))-shared
    intra=sum(inner_cost(x,y,aug) for x,y,aug in designs(b,k))
    gp=d*(T*ext+h*(m-b)*intra)
    return dict(S=(blocks-1)*BLOCK+d*(m-b),B=r,R=r,U=u,GA=u-d*m,GP=gp,Cq=m,Ca=d*m)

def inner_test(x,y,aug):
    # One bit per undirected edge. XOR a pair of supports and record distinct gates.
    wires=set()
    def edge(i,j):return 1<<(i*(x+y)+j)
    def add(a,b):
        if a and b:
            assert not a&b
            wires.add(a^b)
        return a^b
    def star(U,j):
        val=0
        for i in range(x):
            if U>>i&1:val=add(val,edge(i,j))
        return val
    def clique(U):
        if U==0:return 0
        j=U.bit_length()-1;L=U^(1<<j)
        return add(clique(L),star(L,j))
    for U in range(1<<x):
        for V in range(1<<y):
            val=clique(U) if aug else 0
            for j in range(y):
                if V>>j&1:val=add(val,star(U,x+j))
            bits=U+(V<<x)
            assert val==sum(edge(i,j) for i,j in combinations(range(x+y),2)
                           if i<x and (aug or j>=x) and bits>>i&1 and bits>>j&1)
    assert len(wires)==inner_cost(x,y,aug)
    return len(wires)

def mask_test(h,b,d,k):
    # Check every legal pair's location, then direct and tiled derivatives on a basis.
    bins=[];u=0
    for i in range(k):
        l=b//k+int(i<b%k)
        bins.append(range(u,u+l));u+=l
    tile={}
    def own(i,j,t):
        pair=tuple(sorted((i,j)))
        assert pair not in tile
        tile[pair]=t
    for u in range(b):
        for v in range(b):
            for i,j in combinations([g*b+(u+g*v)%b for g in range(h)],2):own(i,j,(0,u,v))
    for g in range(h):
        for s,t in combinations(range(k),2):
            for i in bins[s]:
                for j in bins[t]:own(g*b+i,g*b+j,(1,g,s,t))
        for s in range(k):
            t=(s+1)%k
            for i,j in combinations(bins[s],2):own(g*b+i,g*b+j,(1,g,min(s,t),max(s,t)))
    m=h*b
    assert len(tile)==comb(m,2)
    rec=records(h,b,d)
    inverse={r:j for j,r in enumerate(rec)}
    def reply(y):
        W=[0]*(m*d)
        for (i,j),key in tile.items():
            if y>>i&1 and y>>j&1:
                for t in range(m):
                    if t in (i,j) or (key[0] and t//b==key[1]):continue
                    for c in range(d):
                        W[c*m+t]^=1<<inverse[c,tuple(sorted((i,j,t)))]
        return W
    for y in [0,(1<<m)-1]+[i*66731%(1<<m) for i in range(1,14)]:
        W=reply(y)
        E=[0]*(m*d)
        for j,(c,A) in enumerate(rec):
            for t in A:
                if all(y>>a&1 for a in A if a!=t):E[c*m+t]|=1<<j
        assert W==E
    for j,(c,A) in enumerate(rec):
        if j%59:continue
        y=75313*j%(1<<m)
        L=reply(y);R=reply(y^sum(1<<a for a in A))
        v=0
        for a in A:v^=L[c*m+a]^R[c*m+a]
        assert v==1<<j
    return len(tile)

import random
def samples(h,b,d):
    N=ranks(h,b)*b*b*d
    rng=random.Random(88)
    X={rng.randrange(N) for i in range(8192)}
    u=N
    for k in [d,b,b]:
        n=u;u//=k
        for j in range(k+1):
            c=j*u
            for i in range(n.bit_length()):
                t=1<<i
                for x in [c-1,c,c-t,c+t,(c//t)*t,(c//t+1)*t-1,c^t,(c-1)^t,((c//t)^1)*t,((c//t)^1)*t+t-1]:
                    if 0<=x<n:X.add(x+n*rng.randrange(N//n))
    for j in range(u):
        X.add(j+u*rng.randrange(N//u))
    S=sorted(X);rng.shuffle(S)
    return S

def scan(h,b,d,part):
    net,I,Z,Q,C,E,_=build(h,b,d)
    n=len(I)+len(Z)+1
    G=net.nodes
    assert len(net.live(Q+C))==len(G)-1
    assert all(G[o]==(6,e,z) for o,e,z in zip(Q,E,Z))
    assert all(a not in setZ and b not in setZ for setZ in [set(Z)] for _,a,b in G[n:Q[0]])
    G=G[:Q[0]]
    out=set(map(base,E+C))
    fan=[[] for _ in G]
    for i in range(n,len(G)):
        for a in G[i][1:]:fan[a].append(i)
    S=samples(h,b,d)

    groups=[]
    for l,r in [(0,512),(512,4096),(4096,16384),(16384,len(S))]:
        J=S[l:r]
        mask=(1<<len(J))-1
        V=[0]+[sum(((x>>i)&1)<<j for j,x in enumerate(J)) for i in range(len(I))]
        V.extend(0 for z in Z)
        for t,a,b in G[n:]:V.append(ev(t,V[a],V[b],mask))
        groups.append((V,mask))
    assert all(any(V[e] for V,M in groups) and any(V[e]!=M for V,M in groups) for e in E)
    failures=[]
    cuts=(n,len(G))
    begin,end=cuts[part:part+2]
    for g in range(begin,end):
        reach={g};seq=[g]
        for u in seq:
            for a in fan[u]:
                if a not in reach:reach.add(a);seq.append(a)
        seq=sorted(seq[1:])
        candidates=None
        for V,mask in groups:
            A={g:V[g]^mask}
            obs=mask if g in out else 0
            for u in seq:
                t,a,b=G[u]
                if a in A or b in A:
                    v=ev(t,A.get(a,V[a]),A.get(b,V[b]),mask)
                    if v!=V[u]:
                        A[u]=v
                        if u in out:obs|=v^V[u]
            if not obs:continue
            x=V[g]&obs;z=x^obs
            if candidates is None:
                candidates=[]
                for j,v in enumerate(V):
                    a=v&obs
                    if a==x and j not in reach:candidates.append(j)
                    elif a==z and j not in reach:candidates.append(~j)
            else:
                candidates=[w for w in candidates if (V[w] if w>=0 else ~V[~w])&obs==x]
            if not candidates:break
        if candidates!=[]:failures.append((g,candidates))

    assert failures==[],failures[:4]
    return dict(gates=end-begin,start=begin,executions=len(S),survivors=len(failures))
def small_case_test():
    check=check_query(5,7,3)
    return dict(passed=True,native_scan=scan(H,B,D,0),query=check,edges=mask_test(4,5,3,4),
                inner=[inner_test(4,3,v) for v in (True,False)])

K,H,B,D,J=9,21,37,13,4
def native_points():
    h,b,d=H,B,D
    N=ranks(h,b)*b*b*d
    assert N==d*(comb(h*b,3)-h*comb(b,3)) and N>=10**K and h<=b and b%2==1
    assert all(b%j for j in range(2,math.isqrt(b)+1))
    net,I,Z,q,C,E,bounds=build(h,b,d)
    assert len(net.live(q+C))==len(net.nodes)-1
    G=net.size(q+C)
    server=side(h,b,d,J)
    return [dict(n0=N,params=dict(k=K,h=h,b=b,d=d,J=J),servers=[server,server.copy()],GQ=G,
                 GR=d*(3*h*b-1)+2*d-1,kc='perfect',kp='perfect')]

def nominations():return []

def details(k):
    assert k==K
    x=native_points()[0]
    a=x['servers'][0]
    side=[str(a[j]) for j in 'S R B U GA GP Cq Ca'.split()]
    p=dict(id='inner-pairs-'+str(k),n0=str(x['n0']),s1=side,s2=side,gq=str(x['GQ']),gr=str(x['GR']),kc='p',kp='p')
    S=a['S']
    r=dict(S=S,P=S+a['GP'],W=32768*a['R']+a['GA'],C=a['Cq']+a['Ca'],L=x['GQ']+x['GR'])
    return p,{k:str(v) for k,v in r.items()}

if __name__=='__main__':
    opt=json.load(sys.stdin)
    assert opt['k']==K
    if opt['mode']=='small_case_test':print(json.dumps(small_case_test()))
    else:
        assert opt['mode']=='size'
        print(json.dumps([dict(point=native_points()[0],scores=details(K)[1])]))
