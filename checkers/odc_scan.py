#!/usr/bin/env python3
"""Exact bit-sliced single-gate Observability-Don't-Care (ODC) §5 kind-3 scanner for Concrete DEPIR.

Implements the §5 kind-3 padding standard checker enforcement (rules.md rev 6.4):
  - Tests every reachable counted gate (not in verified `exempt_nodes`, e.g., D/E/M reference circuits)
    against single-gate replacement by {0, 1, a, ~a, b, ~b} (and optionally --full all non-descendant
    existing wires w / ~w).
  - Properly handles negative constant node IDs (`rc.ZERO = -1`, `rc.ONE = -2` in reference_circuits.py)
    as well as explicit `('c', 0/1)` constant nodes.
  - Primary-output & NOT-gate exactness:
      (a) A standalone NOT gate is flagged `absorb_not` ONLY if it is NOT a primary output AND every
          consumer is a 2-input gate (NOT gates feeding a primary output or read address are exempt from
          `absorb_not`).
      (b) A primary-output 2-input gate is NEVER flagged replaceable by `not_wire:w` (replacing a
          primary output with `~w` would require a new output NOT gate, saving 0 gates).
      (c) Every reachable NOT gate — including primary-output-only NOTs — IS tested against
          `{const:0, const:1, wire:a}` so constant/redundant output NOTs (e.g. `NOT(ZERO) == 1`) are caught.
  - Checks ALL primary outputs of the circuit across ALL valid executions, INCLUDING all coin assignments z,
    using exact algebraic reduction of pure single-output XOR-mask coins.
  - Includes `repair_circuit_odc_greedy()` for exact iterative 1-at-a-time replacement + dead-code
    elimination (DCE) so repaired gate counts are guaranteed sound even on overlapping redundancies.
"""
import argparse
import hashlib
import importlib.util
import json
import time
from pathlib import Path

RC_ZERO = -1
RC_ONE = -2


def load_mod(path):
    spec = importlib.util.spec_from_file_location("target_costs", str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def eval_g(t, a, b_, mask):
    out = 0
    if t & 1:
        out |= (~a) & (~b_)
    if t & 2:
        out |= (~a) & b_
    if t & 4:
        out |= a & (~b_)
    if t & 8:
        out |= a & b_
    return out & mask


def _is_pure_xor_xnor(t):
    return t in (6, 9)


def _flip_table_input(t, which):
    """Return 2-input truth table after negating input 0 (which=0) or input 1 (which=1)."""
    # Bit k = 2*a + b (k=0:(0,0), 1:(0,1), 2:(1,0), 3:(1,1))
    nt = 0
    for a in (0, 1):
        for b in (0, 1):
            src_a = (1 - a) if which == 0 else a
            src_b = (1 - b) if which == 1 else b
            if (t >> (2 * src_a + src_b)) & 1:
                nt |= 1 << (2 * a + b)
    return nt


def _is_const_id(u, nodes):
    return u < 0 or nodes[u][0] == "c"


def _const_val(u, nodes, mask):
    if u == RC_ZERO:
        return 0
    if u == RC_ONE:
        return mask
    if u < 0:
        raise ValueError(f"unknown negative node id: {u}")
    return mask if nodes[u][1] else 0


def _counted_reachable_gates(nodes, outputs):
    """Exact reachable counted gate count (2-input 'g' and standalone 'not' nodes, skipping negative constants)."""
    reach = set()
    stack = [u for u in outputs if u >= 0]
    while stack:
        u = stack.pop()
        if u < 0 or u in reach:
            continue
        reach.add(u)
        nd = nodes[u]
        if nd[0] == "g":
            if nd[2] >= 0:
                stack.append(nd[2])
            if nd[3] >= 0:
                stack.append(nd[3])
        elif nd[0] == "not":
            if nd[1] >= 0:
                stack.append(nd[1])
    return sum(1 for u in reach if nodes[u][0] in ("g", "not"))


def scan_circuit_odc(
    circuit,
    outputs,
    idx_wires,
    idx_values,
    *,
    coin_wires=(),
    exempt_nodes=(),
    full=False,
    max_exact_vectors=2_000_000,
):
    """Exact single-gate ODC scan over ALL outputs and ALL valid (idx, coin) executions."""
    t0 = time.time()
    out_list = list(outputs)
    out_set = set(out_list)
    exempt = set(exempt_nodes)
    coin_set = set(coin_wires)
    nodes = circuit.nodes

    # 1. Reachable subgraph from ALL outputs (skip negative rc.ZERO / rc.ONE constants!)
    reach = set()
    stack = [u for u in out_list if u >= 0]
    while stack:
        u = stack.pop()
        if u < 0 or u in reach:
            continue
        reach.add(u)
        nd = nodes[u]
        if nd[0] == "g":
            if nd[2] >= 0:
                stack.append(nd[2])
            if nd[3] >= 0:
                stack.append(nd[3])
        elif nd[0] == "not":
            if nd[1] >= 0:
                stack.append(nd[1])

    reach_sorted = sorted(reach)
    consumers = {u: [] for u in reach}
    for u in reach_sorted:
        nd = nodes[u]
        if nd[0] == "g":
            if nd[2] >= 0:
                consumers[nd[2]].append(u)
            if nd[3] >= 0:
                consumers[nd[3]].append(u)
        elif nd[0] == "not":
            if nd[1] >= 0:
                consumers[nd[1]].append(u)

    # Every reachable non-exempt 2-input gate AND every reachable non-exempt NOT gate is scanned!
    # (Output/read-address NOTs are exempt ONLY from `absorb_not`, NOT from const/wire redundancy!)
    gates = [u for u in reach_sorted if nodes[u][0] == "g" and u not in exempt]
    all_nots = [u for u in reach_sorted if nodes[u][0] == "not" and u not in exempt]
    total_counted = sum(1 for u in reach_sorted if nodes[u][0] in ("g", "not"))
    counted_exempt = sum(1 for u in reach_sorted if nodes[u][0] in ("g", "not") and u in exempt)

    # 2. Pure single-output XOR-mask coins (exact algebraic reduction)
    pure_mask_coin_owner = {}
    for zw in coin_wires:
        if zw < 0 or zw not in reach or zw in out_set:
            continue
        cs = consumers[zw]
        if len(cs) == 1:
            y = cs[0]
            nd = nodes[y]
            if nd[0] == "g" and _is_pure_xor_xnor(nd[1]) and y in out_set and not consumers[y]:
                pure_mask_coin_owner[zw] = y

    # 3. Forward descendants & reachable outputs
    desc_cache = {}
    reach_outs = {}
    for u in reach_sorted:
        if nodes[u][0] not in ("g", "not"):
            continue
        q = list(consumers[u])
        seen = set(q)
        while q:
            x = q.pop()
            for y in consumers[x]:
                if y not in seen:
                    seen.add(y)
                    q.append(y)
        desc_cache[u] = sorted(seen)
        reach_outs[u] = [w for w in out_list if w == u or w in seen]

    # Backward coin support (negative constants have empty coin support)
    back_coins = {}
    for u in reach_sorted:
        nd = nodes[u]
        if u in coin_set:
            back_coins[u] = frozenset((u,))
        elif nd[0] == "g":
            c2 = back_coins[nd[2]] if nd[2] >= 0 else frozenset()
            c3 = back_coins[nd[3]] if nd[3] >= 0 else frozenset()
            back_coins[u] = c2 | c3
        elif nd[0] == "not":
            back_coins[u] = back_coins[nd[1]] if nd[1] >= 0 else frozenset()
        else:
            back_coins[u] = frozenset()

    scan_targets = sorted(gates + all_nots)
    gate_coins = {}
    for g in scan_targets:
        cs = set(back_coins[g])
        for o in reach_outs[g]:
            if o >= 0:
                cs |= back_coins[o]
        cs = {zw for zw in cs if pure_mask_coin_owner.get(zw) in (None, g)}
        gate_coins[g] = tuple(sorted(cs))

    groups = {}
    for g in scan_targets:
        groups.setdefault(gate_coins[g], []).append(g)

    N_idx = len(idx_values)
    idx_list = list(idx_values)
    is_contiguous_range = isinstance(idx_values, range) and idx_values.start == 0 and idx_values.step == 1
    if not is_contiguous_range:
        is_contiguous_range = (idx_list == list(range(N_idx)))

    const_replaceable = []
    input_wire_replaceable = []
    other_wire_replaceable = []
    not_replaceable = []
    total_unique = set()

    def build_idx_columns(n_repeat):
        N_tot = N_idx * n_repeat
        cols = {}
        if is_contiguous_range:
            mask = (1 << N_tot) - 1
            for bit, w in enumerate(idx_wires):
                step = n_repeat << bit
                pat, plen = ((1 << step) - 1) << step, step << 1
                while plen < N_tot:
                    pat |= pat << plen
                    plen <<= 1
                cols[w] = pat & mask
            return cols, N_tot
        block_ones = (1 << n_repeat) - 1
        for bit, w in enumerate(idx_wires):
            col = 0
            for j, iv in enumerate(idx_list):
                if (iv >> bit) & 1:
                    col |= block_ones << (j * n_repeat)
            cols[w] = col
        return cols, N_tot

    def build_coin_columns(active_coins, N_tot):
        cols = {}
        mask = (1 << N_tot) - 1
        for bit, zw in enumerate(active_coins):
            step = 1 << bit
            pat, plen = ((1 << step) - 1) << step, step << 1
            while plen < N_tot:
                pat |= pat << plen
                plen <<= 1
            cols[zw] = pat & mask
        return cols

    MASK64 = (1 << 64) - 1
    avail_wires = [u for u in reach_sorted if nodes[u][0] != "c"]

    for active_coins, grp_gates in groups.items():
        n_coin = 1 << len(active_coins)
        N_tot = N_idx * n_coin
        if N_tot > max_exact_vectors:
            raise RuntimeError(
                f"Exact scan context needs {N_tot} vectors (N_idx={N_idx} x 2^{len(active_coins)} coins) "
                f"> max_exact_vectors={max_exact_vectors}"
            )
        mask = (1 << N_tot) - 1
        # Seed BOTH negative constants (rc.ZERO=-1, rc.ONE=-2) and explicit ('c', 0/1) nodes!
        val = {RC_ZERO: 0, RC_ONE: mask}
        for u in reach_sorted:
            if nodes[u][0] == "c":
                val[u] = mask if nodes[u][1] else 0
        idx_cols, _ = build_idx_columns(n_coin)
        val.update(idx_cols)
        for zw in coin_wires:
            if zw >= 0:
                val[zw] = 0
        if active_coins:
            val.update(build_coin_columns(active_coins, N_tot))

        sub_outs = sorted({o for g in grp_gates for o in reach_outs[g] if o >= 0})
        if full:
            eval_nodes = reach_sorted
        else:
            need = set()
            st = list(sub_outs) + list(grp_gates)
            while st:
                u = st.pop()
                if u < 0 or u in need:
                    continue
                need.add(u)
                nd = nodes[u]
                if nd[0] == "g":
                    if nd[2] >= 0:
                        st.append(nd[2])
                    if nd[3] >= 0:
                        st.append(nd[3])
                elif nd[0] == "not":
                    if nd[1] >= 0:
                        st.append(nd[1])
            eval_nodes = sorted(need)

        for u in eval_nodes:
            if u in val:
                continue
            nd = nodes[u]
            if nd[0] == "g":
                val[u] = eval_g(nd[1], val[nd[2]], val[nd[3]], mask)
            elif nd[0] == "not":
                val[u] = (~val[nd[1]]) & mask

        orig_out = {w: val[w] for w in sub_outs}

        def output_diff_mask(g, new_bits):
            if new_bits == val[g]:
                return 0
            mod_val = {g: new_bits}
            for u in desc_cache[g]:
                nd = nodes[u]
                if nd[0] == "g":
                    nv = eval_g(nd[1], mod_val.get(nd[2], val[nd[2]]), mod_val.get(nd[3], val[nd[3]]), mask)
                elif nd[0] == "not":
                    nv = (~mod_val.get(nd[1], val[nd[1]])) & mask
                else:
                    continue
                if nv != val[u]:
                    mod_val[u] = nv
            diff = 0
            for w in reach_outs[g]:
                if w < 0:
                    continue
                mv = mod_val.get(w, val[w])
                ov = orig_out[w]
                if mv != ov:
                    diff |= (mv ^ ov)
            return diff

        def gate_record(g, replacement, obs_bits):
            nd = nodes[g]
            return {
                "gate": g,
                "op": nd[0],
                "table": nd[1] if nd[0] == "g" else None,
                "inputs": [nd[2], nd[3]] if nd[0] == "g" else [nd[1]],
                "replacement": replacement,
                "ones_on_valid": val[g].bit_count(),
                "observable_vectors": obs_bits.bit_count(),
                "total_vectors": N_tot,
                "active_coins": len(active_coins),
                "consumers": [{"node": x, "op": list(nodes[x])} for x in consumers[g]],
            }

        if full:
            val64 = {u: val[u] & MASK64 for u in avail_wires}
            nval = {u: (~val[u]) & mask for u in avail_wires}
            nval64 = {u: nval[u] & MASK64 for u in avail_wires}

        for g in grp_gates:
            nd = nodes[g]
            obs = output_diff_mask(g, (~val[g]) & mask)
            vg = val[g]
            is_primary_out = g in out_set

            # (1) const 0 / const 1 (applies to BOTH 2-input gates AND ALL NOT gates, incl. output-only NOTs!)
            if (vg & obs) == 0:
                assert output_diff_mask(g, 0) == 0
                const_replaceable.append(gate_record(g, "const:0", obs))
                total_unique.add(g)
                continue
            if (((~vg) & mask) & obs) == 0:
                assert output_diff_mask(g, mask) == 0
                const_replaceable.append(gate_record(g, "const:1", obs))
                total_unique.add(g)
                continue

            if nd[0] == "not":
                a = nd[1]
                # (2a) Unnegated wire:a replacement (even for output-only NOTs!)
                if ((vg ^ val[a]) & obs) == 0:
                    assert output_diff_mask(g, val[a]) == 0
                    input_wire_replaceable.append(gate_record(g, f"wire:{a}", obs))
                    total_unique.add(g)
                    continue
                # (2b) Absorbable standalone NOT ONLY if NOT a primary output AND ALL consumers are 2-input gates!
                if (not is_primary_out) and consumers[g] and all(nodes[x][0] == "g" for x in consumers[g]):
                    not_replaceable.append(gate_record(g, f"absorb_not:{a}", obs))
                    total_unique.add(g)
                    continue
                continue

            # (2) 2-input gate: own input wires {a, b} always allowed; {~a, ~b} allowed ONLY if g is NOT a primary output!
            a, b_ = nd[2], nd[3]
            cand_inputs = [(f"wire:{a}", val[a]), (f"wire:{b_}", val[b_])]
            if not is_primary_out and all(nodes[x][0] == "g" for x in consumers[g]):
                cand_inputs = [
                    (f"wire:{a}", val[a]),
                    (f"not_wire:{a}", (~val[a]) & mask),
                    (f"wire:{b_}", val[b_]),
                    (f"not_wire:{b_}", (~val[b_]) & mask),
                ]
            hit_inp = False
            for lbl, bits in cand_inputs:
                if ((vg ^ bits) & obs) == 0:
                    assert output_diff_mask(g, bits) == 0
                    input_wire_replaceable.append(gate_record(g, lbl, obs))
                    total_unique.add(g)
                    hit_inp = True
                    break

            # (3) optional --full: any non-descendant existing wire w / ~w (~w only if absorbable!)
            if full and not hit_inp:
                desc_set = set(desc_cache[g]) | {g, a, b_}
                obs64 = obs & MASK64
                vg64 = vg & MASK64
                allow_neg = (not is_primary_out) and all(nodes[x][0] == "g" for x in consumers[g])
                for w in avail_wires:
                    if w in desc_set:
                        continue
                    if ((vg64 ^ val64[w]) & obs64) == 0 and ((vg ^ val[w]) & obs) == 0:
                        assert output_diff_mask(g, val[w]) == 0
                        other_wire_replaceable.append(gate_record(g, f"wire:{w}", obs))
                        total_unique.add(g)
                        break
                    if allow_neg and ((vg64 ^ nval64[w]) & obs64) == 0 and ((vg ^ nval[w]) & obs) == 0:
                        assert output_diff_mask(g, nval[w]) == 0
                        other_wire_replaceable.append(gate_record(g, f"not_wire:{w}", obs))
                        total_unique.add(g)
                        break

    return {
        "valid_idx_count": N_idx,
        "coin_count": len(coin_wires),
        "coin_contexts": len(groups),
        "max_active_coins": max((len(k) for k in groups), default=0),
        "outputs_count": len(out_list),
        "total_counted_gates": total_counted,
        "scanned_gates": len(scan_targets),
        "exempt_nodes_count": counted_exempt,
        "scan_seconds": round(time.time() - t0, 3),
        "mode": "full" if full else "restricted_const_own_inputs",
        "total_odc_removable": len(total_unique),
        "const_replaceable_count": len(const_replaceable),
        "input_wire_replaceable_count": len(input_wire_replaceable),
        "other_wire_replaceable_count": len(other_wire_replaceable),
        "not_absorbable_count": len(not_replaceable),
        "const_replaceable": const_replaceable,
        "input_wire_replaceable": input_wire_replaceable,
        "other_wire_replaceable": other_wire_replaceable,
        "not_absorbable": not_replaceable,
    }


def _apply_single_replacement(nodes, outputs, g, replacement):
    """Apply one verified single-gate replacement cleanly in a copied node list + outputs list."""
    nodes = [tuple(nd) for nd in nodes]
    outputs = list(outputs)
    if replacement == "const:0":
        target, neg = RC_ZERO, False
    elif replacement == "const:1":
        target, neg = RC_ONE, False
    elif replacement.startswith("wire:"):
        target, neg = int(replacement.split(":", 1)[1]), False
    elif replacement.startswith("not_wire:"):
        target, neg = int(replacement.split(":", 1)[1]), True
    elif replacement.startswith("absorb_not:"):
        target, neg = int(replacement.split(":", 1)[1]), True
    else:
        raise ValueError(f"unsupported replacement: {replacement}")

    if neg:
        assert g not in outputs, f"cannot apply negated replacement {replacement} to primary output {g}"
        for u, nd in enumerate(nodes):
            if nd[0] == "g":
                t, a, b_ = nd[1], nd[2], nd[3]
                changed = False
                if a == g:
                    a = target
                    t = _flip_table_input(t, 0)
                    changed = True
                if b_ == g:
                    b_ = target
                    t = _flip_table_input(t, 1)
                    changed = True
                if changed:
                    nodes[u] = ("g", t, a, b_)
            elif nd[0] == "not" and nd[1] == g:
                raise AssertionError(f"unexpected NOT consumer for negated replacement on {g}")
    else:
        outputs = [target if w == g else w for w in outputs]
        for u, nd in enumerate(nodes):
            if nd[0] == "g":
                a = target if nd[2] == g else nd[2]
                b_ = target if nd[3] == g else nd[3]
                if a != nd[2] or b_ != nd[3]:
                    nodes[u] = ("g", nd[1], a, b_)
            elif nd[0] == "not" and nd[1] == g:
                nodes[u] = ("not", target)
    return nodes, outputs


class _WrapCircuit:
    def __init__(self, nodes):
        self.nodes = nodes


def repair_circuit_odc_greedy(
    circuit,
    outputs,
    idx_wires,
    idx_values,
    *,
    coin_wires=(),
    exempt_nodes=(),
    max_rounds=256,
    time_budget_s=25.0,
    max_exact_vectors=2_000_000,
):
    """Iteratively apply one verified replacement at a time + DCE (via reachable count) until 0 findings.

    Guaranteed sound even when multiple gates are mutually redundant (e.g. 3-gate x0|x1 where all 3
    gates are individually removable, true minimum = 1 -> removes 2 gates, never 3!).
    """
    nodes = [tuple(nd) for nd in circuit.nodes]
    cur_outs = list(outputs)
    t_start = time.time()
    orig_gates = _counted_reachable_gates(nodes, cur_outs)
    steps = []
    budget_hit = False

    for _ in range(max_rounds):
        if time_budget_s is not None and (time.time() - t_start) >= time_budget_s:
            budget_hit = True
            break
        rep = scan_circuit_odc(
            _WrapCircuit(nodes),
            cur_outs,
            idx_wires,
            idx_values,
            coin_wires=coin_wires,
            exempt_nodes=exempt_nodes,
            full=False,
            max_exact_vectors=max_exact_vectors,
        )
        if rep["total_odc_removable"] == 0:
            break
        # Pick the first finding in deterministic priority order: const -> own_input -> absorb_not
        cand = (
            rep["const_replaceable"][:1]
            or rep["input_wire_replaceable"][:1]
            or rep["not_absorbable"][:1]
        )[0]
        nodes, cur_outs = _apply_single_replacement(nodes, cur_outs, cand["gate"], cand["replacement"])
        steps.append({"gate": cand["gate"], "replacement": cand["replacement"]})

    repaired_gates = _counted_reachable_gates(nodes, cur_outs)
    return {
        "orig_gates": orig_gates,
        "repaired_gates": repaired_gates,
        "actual_removed": orig_gates - repaired_gates,
        "repair_budget_hit": budget_hit,
        "repair_seconds": round(time.time() - t_start, 3),
        "repair_steps": steps,
    }


def scan_query_odc(costs_path, m, D, *, full=False):
    costs_bytes = Path(costs_path).read_bytes()
    costs_sha = hashlib.sha256(costs_bytes).hexdigest()
    mod = load_mod(costs_path)
    c, s_wires, z_wires, v_wires, q2_wires = mod.build_query(m, D)
    N = mod.comb(m, D)
    res = scan_circuit_odc(
        c,
        v_wires + q2_wires,
        s_wires,
        range(N),
        coin_wires=z_wires,
        full=full,
    )
    res.update({
        "costs_path": str(costs_path),
        "costs_sha256": costs_sha,
        "params": {"m": m, "D": D},
        "Q_total_gates": c.size(v_wires + q2_wires),
    })
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--costs", required=True)
    ap.add_argument("--m", type=int, default=23)
    ap.add_argument("--D", type=int, default=5)
    ap.add_argument("--full", "--all-wires", dest="full", action="store_true",
                    help="Also scan all non-descendant existing wires & negations")
    ap.add_argument("--json", default=None, help="Write full JSON report to path")
    args = ap.parse_args()

    report = scan_query_odc(args.costs, args.m, args.D, full=args.full)
    if args.json:
        Path(args.json).write_text(json.dumps(report, indent=2) + "\n")
    print(
        f"({args.m},{args.D}) [{report['mode']}] Q={report['Q_total_gates']} "
        f"(gates={report['total_counted_gates']}, ranks={report['valid_idx_count']}, "
        f"max_coins={report['max_active_coins']}, {report['scan_seconds']}s): "
        f"total={report['total_odc_removable']} "
        f"(const={report['const_replaceable_count']}, own_in={report['input_wire_replaceable_count']}, "
        f"other_wire={report['other_wire_replaceable_count']}, not_abs={report['not_absorbable_count']})"
    )


if __name__ == "__main__":
    main()
