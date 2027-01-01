"""Re-checker for the scan certificates cited by proof.md section 6 (standard library only).

Usage (from the submission/ folder):
  python3 -B certificates/recheck.py query-restricted H B      witness scan of the whole client query circuit
  python3 -B certificates/recheck.py query-full H B [MAX]      full-standard scan, gates outside the flag circuit
                                                               (at most MAX batches of 1024 executions if given)
  python3 -B certificates/recheck.py flag-full H [RANKS]       full-standard scan of the flag circuit (all ranks if
                                                               RANKS is omitted, else 2^15-rank batches, RANKS of them)
  python3 -B certificates/recheck.py odc-full H B N ODC_SCAN   the track's checkers/odc_scan.py, full=True, N indices
  python3 -B certificates/recheck.py composed-full             full-standard scan of the composed preprocessing + servers
Each prints one JSON line; the recorded results are in certificates/results.json.

Soundness: every refutation is a valid execution on which replacing the gate changes an output (computed exactly by
propagating the gate's flip), so a scan that leaves nothing unrefuted on ANY set of valid executions proves that no
single gate is removable by the tested replacements on the whole domain."""
import heapq, importlib.util, json, os, random, sys, time
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('costs', os.path.join(HERE, '..', 'costs.py'))
pkg = importlib.util.module_from_spec(spec); spec.loader.exec_module(pkg)
rc = pkg.rc


def ev(t, a, b, full):
    r = 0
    if t & 1: r |= ~a & ~b
    if t & 2: r |= ~a & b
    if t & 4: r |= a & ~b
    if t & 8: r |= a & b
    return r & full


def graph(nodes, outs):
    reach, st = set(), [w for w in outs if w >= 0]
    while st:
        u = st.pop()
        if u >= 0 and u not in reach:
            reach.add(u); nd = nodes[u]; st += [nd[2], nd[3]] if nd[0] == 'g' else [nd[1]] if nd[0] == 'not' else []
    cons = {u: [] for u in reach}
    for u in reach:
        nd = nodes[u]
        for x in (nd[2:] if nd[0] == 'g' else nd[1:2] if nd[0] == 'not' else ()):
            if x >= 0: cons[x].append(u)
    return reach, cons


def evaluate(nodes, given, full):
    val = {-1: 0, -2: full}; val.update(given)
    for u, nd in enumerate(nodes):
        if nd[0] == 'g': val[u] = ev(nd[1], val[nd[2]], val[nd[3]], full)
        elif nd[0] == 'not': val[u] = full ^ val[nd[1]]
    return val


def observe(nodes, cons, outs, val, g, full, stop=None):
    """Slots on which flipping g changes an output (exact), stopping early when stop(obs) holds."""
    new = {g: full ^ val[g]}; heap = [g]; seen = {g}; obs = full if g in outs else 0
    while heap and not (stop and stop(obs)):
        u = heapq.heappop(heap)
        if u != g:
            nu = nodes[u]
            if nu[0] == 'g': nv = ev(nu[1], new.get(nu[2], val[nu[2]]), new.get(nu[3], val[nu[3]]), full)
            else: nv = full ^ new.get(nu[1], val[nu[1]])
            if nv == val[u]: continue
            new[u] = nv
            if u in outs: obs |= nv ^ val[u]
        for y in cons[u]:
            if y not in seen: seen.add(y); heapq.heappush(heap, y)
    return obs


def descendants(cons, g):
    d, s = set(), list(cons[g])
    while s:
        x = s.pop()
        if x not in d: d.add(x); s += cons[x]
    return d


def slots_general(h, b, n, rng):
    cap, b3 = comb(h, 3), b ** 3
    return [rng.randrange(cap) * b3 + rng.randrange(b3) for _ in range(n)]


def slots_cover(h, b, batch_size, seed):
    """Valid indices: every rank (small capacities), boundary ranks, and every (group, role, letter); batches."""
    cap = comb(h, 3); b3 = b ** 3
    rng = random.Random(seed)
    def rank_of(g0, g1, g2): return comb(g0, 3) + comb(g1, 2) + g2
    slots = []
    # all ranks if small
    if cap <= 4 * batch_size:
        for r in range(cap):
            slots.append(r * b3 + rng.randrange(b3))
    # boundary ranks
    for g0 in range(2, h):
        for g1 in {1, g0 // 2, g0 - 1}:
            for g2 in {0, g1 // 2, g1 - 1}:
                if 0 <= g2 < g1 < g0: slots.append(rank_of(g0, g1, g2) * b3 + rng.randrange(b3))
    for k in range((cap - 1).bit_length()):
        for v in ((1 << k) - 1, 1 << k, (1 << k) + 1):
            if v < cap: slots.append(v * b3 + rng.randrange(b3))
    # every (group g, role, letter): group g in role rho with letter l
    for g in range(h):
        for rho in range(3):
            if rho == 0 and g < 2: continue
            if rho == 1 and not (1 <= g <= h - 2): continue
            if rho == 2 and g > h - 3: continue
            perm = list(range(b)); rng.shuffle(perm)
            for l in range(b):
                if rho == 0: g0 = g; g1 = rng.randrange(1, g0); g2 = rng.randrange(0, g1)
                elif rho == 1: g1 = g; g0 = rng.randrange(g1 + 1, h); g2 = rng.randrange(0, g1)
                else: g2 = g; g1 = rng.randrange(g2 + 1, h - 1); g0 = rng.randrange(g1 + 1, h)
                lets = [rng.randrange(b) for _ in range(3)]; lets[rho] = perm[l]
                slots.append(rank_of(g0, g1, g2) * b3 + lets[0] + lets[1] * b + lets[2] * b * b)
    rng.shuffle(slots)
    return [slots[i:i + batch_size] for i in range(0, len(slots), batch_size)]


def query_restricted(h, b):
    t0 = time.time(); q = pkg.Query(h, b); nodes = q.circuit.nodes; outs = set(q.q2 + q.state)
    reach, cons = graph(nodes, outs)
    todo = {g: (['c0', 'c1', 'a', 'na', 'b', 'nb'] if nodes[g][0] == 'g' else ['c0', 'c1', 'a'])
            for g in reach if nodes[g][0] in ('g', 'not')}
    used = 0; crng = random.Random(h * 31 + b)
    for batch in slots_cover(h, b, 2048, h * 1000003 + b):
        N = len(batch); full = (1 << N) - 1; used += N
        given = dict(zip(q.index, pkg.slots_of(batch, len(q.index))))
        given.update((w, crng.getrandbits(N)) for w in q.coins)
        val = evaluate(nodes, given, full)
        for g in list(todo):
            nd = nodes[g]; v = val[g]; a = val[nd[2] if nd[0] == 'g' else nd[1]]
            diffs = {'c0': v, 'c1': full ^ v, 'a': v ^ a, 'na': full ^ v ^ a}
            if nd[0] == 'g': diffs.update(b=v ^ val[nd[3]], nb=full ^ v ^ val[nd[3]])
            ds = {r: diffs[r] for r in todo[g] if diffs[r]}
            if not ds: continue
            obs = observe(nodes, cons, outs, val, g, full, stop=lambda o: all(d & o for d in ds.values()))
            left = [r for r in todo[g] if not (diffs[r] & obs)]
            if left: todo[g] = left
            else: del todo[g]
        if not todo: break
    return dict(check='query-restricted', h=h, b=b, gates=q.gates, nots=sum(1 for nd in nodes if nd[0] == 'not'),
                executions=used, unrefuted=len(todo), seconds=round(time.time() - t0, 1))


def query_full(h, b, BS=1024, max_batches=None):
    """Candidate sets per gate (wires, polarity), initialised by hashing on a batch where the gate is fully
    observable and non-constant, then refined; batches: random, then fixed ranks (s, s+1, s+2) with one role's
    letter sweeping all values and the others random. Gates of the flag circuit are covered by flag-full."""
    t0 = time.time(); rng = random.Random(h * 7 + b)
    q = pkg.Query(h, b); nodes = q.circuit.nodes; outs = set(q.q2 + q.state)
    reach, cons = graph(nodes, outs)
    gates = sorted(u for u in reach if nodes[u][0] == 'g'); wires = sorted(reach) + [-1]
    e = b.bit_length() - 1; cap, b3 = comb(h, 3), b ** 3
    region = set(q.index[3 * e:])
    for u, nd in enumerate(nodes):
        if nd[0] == 'g' and all(x < 0 or x in region for x in nd[2:]): region.add(u)
    nonflag = [g for g in gates if g not in region]
    cand, done = {}, set()

    def batch(idx):
        N = len(idx); full = (1 << N) - 1
        given = dict(zip(q.index, pkg.slots_of(idx, len(q.index))))
        given.update((w, rng.getrandbits(N)) for w in q.coins)
        val = evaluate(nodes, given, full); buckets = None
        for g in nonflag:
            if g in done: continue
            v = val[g]
            obs = observe(nodes, cons, outs, val, g, full, stop=lambda o: o == full)
            if not obs: continue
            if g not in cand:
                if obs != full or v in (0, full): continue
                if buckets is None:
                    buckets = {}
                    for w in wires:
                        x = val[w]; buckets.setdefault(min(x, full ^ x), []).append(w)
                bucket = [w for w in buckets.get(min(v, full ^ v), []) if w != g]
                if len(bucket) > 1000: continue
                dset = descendants(cons, g) if bucket else ()
                cand[g] = {(w, val[w] != v) for w in bucket if w not in dset}
            else:
                cand[g] = {(w, n) for w, n in cand[g] if not ((v ^ val[w] ^ (full if n else 0)) & obs)}
            if not cand[g]: done.add(g)

    def fixed():
        for s in range(h - 2):
            r = comb(s + 2, 3) + comb(s + 1, 2) + s
            for k in range(3):
                vs = list(range(b)); rng.shuffle(vs)
                for start in range(0, b, BS):
                    out = []
                    for v in vs[start:start + BS]:
                        lets = [rng.randrange(b) for _ in range(3)]; lets[k] = v
                        out.append(r * b3 + lets[0] + lets[1] * b + lets[2] * b * b)
                    yield out
    def partners(rounds):
        for _ in range(rounds):
            for g in range(h):
                for rho in range(3):
                    if (rho == 0 and g < 2) or (rho == 1 and not 1 <= g <= h - 2) or (rho == 2 and g > h - 3): continue
                    if rho == 0: g0 = g; g1 = rng.randrange(1, g0); g2 = rng.randrange(0, g1)
                    elif rho == 1: g1 = g; g0 = rng.randrange(g1 + 1, h); g2 = rng.randrange(0, g1)
                    else: g2 = g; g1 = rng.randrange(g2 + 1, h - 1); g0 = rng.randrange(g1 + 1, h)
                    r0 = comb(g0, 3) + comb(g1, 2) + g2
                    yield [r0 * b3 + rng.randrange(b3) for _ in range(BS)]
    nb = 0
    def stream():
        for _ in range(4): yield slots_general(h, b, BS, rng)
        yield from fixed()
        yield from partners(3)
    for bt in stream():
        if all(g in done for g in nonflag) or (max_batches is not None and nb >= max_batches): break
        batch(bt); nb += 1
    left = [g for g in nonflag if g not in done]
    return dict(check='query-full', h=h, b=b, gates=len(gates), flag_gates=len(gates) - len(nonflag), batches=nb, max_batches=max_batches,
                slots_per_batch=BS, unresolved_nonflag=len(left), sample=left[:10], seconds=round(time.time() - t0, 1))


def flag_full(h, rank_batches=None):
    """Full standard on the finalized + rewritten flag circuit, outputs = the flag literals (a flag change is
    observable at the query circuit's outputs for suitable letters). Exhaustive over all ranks if rank_batches is
    None; otherwise 2^15-rank batches (boundary ranks first, then seeded), candidate sets refined across batches."""
    t0 = time.time()
    _, c, lits, size = pkg.build_flags(h)
    nodes = c.nodes; outs = {w for w, n in lits}
    reach, cons = graph(nodes, outs)
    gates = sorted(u for u in reach if nodes[u][0] == 'g'); wires = sorted(reach) + [-1]
    cap = comb(h, 3); rb = pkg.width(cap); rng = random.Random(h)
    if rank_batches is None:
        batches = [list(range(cap))]
    else:
        batches = [pkg.rank_sample(h, 1 << 15, h)] + [[rng.randrange(cap) for _ in range(1 << 15)] for _ in range(rank_batches - 1)]
    cand, done = {}, set()
    for ranks in batches:
        full = (1 << len(ranks)) - 1
        val = evaluate(nodes, dict(zip(c.inputs, pkg.slots_of(ranks, rb))), full)
        for g in gates:
            if g in done: continue
            v = val[g]; obs = observe(nodes, cons, outs, val, g, full)
            if not obs: continue
            vo = v & obs
            if g not in cand:
                dset = descendants(cons, g); ones = vo.bit_count(); zeros = obs.bit_count() - ones; cs = set()
                for w in wires:
                    if w == g or w in dset: continue
                    x = val[w] & obs; k = x.bit_count()
                    if k == ones and x == vo: cs.add((w, False))
                    elif k == zeros and x ^ obs == vo: cs.add((w, True))
                cand[g] = cs
            else:
                cand[g] = {(w, n) for w, n in cand[g] if ((val[w] ^ (full if n else 0)) & obs) == vo}
            if not cand[g]: done.add(g)
    left = [g for g in gates if g not in done]
    return dict(check='flag-full', h=h, flag_gates=size, exhaustive=rank_batches is None, ranks=sum(map(len, batches)),
                unresolved=len(left), never_observed=sum(1 for g in left if g not in cand),
                sample={str(g): sorted(cand.get(g, []))[:3] for g in left[:10]}, seconds=round(time.time() - t0, 1))


def odc_full(h, b, n, odc_path):
    t0 = time.time()
    sp = importlib.util.spec_from_file_location('odc', odc_path); odc = importlib.util.module_from_spec(sp); sp.loader.exec_module(odc)
    q = pkg.Query(h, b)
    slots = [v for bt in slots_cover(h, b, 2048, h * 1000003 + b) for v in bt][:n]
    rep = odc.scan_circuit_odc(q.circuit, q.q2 + q.state, q.index, slots, coin_wires=q.coins, full=True)
    return dict(check='odc-full', h=h, b=b, gates=q.gates, counted=rep['total_counted_gates'], idx_values=len(slots),
                const=rep['const_replaceable_count'], own_input=rep['input_wire_replaceable_count'],
                other_wire=rep.get('other_wire_replaceable_count', len(rep.get('other_wire_replaceable', []))),
                absorbable_not=rep['not_absorbable_count'], seconds=round(time.time() - t0, 1))


def composed_full():
    t0 = time.time(); out = []
    for case, queries in pkg.FULL_SCAN_CASES:
        n = pkg.scan_servers(*case, queries=queries, other_wires=True)
        out.append(dict(case=list(case), queries=queries, executions=n))
    return dict(check='composed-full', configurations=out, unrefuted=0, seconds=round(time.time() - t0, 1))


if __name__ == '__main__':
    cmd, args = sys.argv[1], sys.argv[2:]
    if cmd == 'query-restricted': res = query_restricted(int(args[0]), int(args[1]))
    elif cmd == 'query-full': res = query_full(int(args[0]), int(args[1]), max_batches=int(args[2]) if len(args) > 2 else None)
    elif cmd == 'flag-full': res = flag_full(int(args[0]), int(args[1]) if len(args) > 1 else None)
    elif cmd == 'odc-full': res = odc_full(int(args[0]), int(args[1]), int(args[2]), args[3])
    elif cmd == 'composed-full': res = composed_full()
    else: raise SystemExit(__doc__)
    print(json.dumps(res))
