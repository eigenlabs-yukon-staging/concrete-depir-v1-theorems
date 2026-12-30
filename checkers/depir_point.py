#!/usr/bin/env python3
"""Protected Yukon llm-verifier checker for Concrete DEPIR (rules.md rev 6.4).

Reads one JSON witness from stdin (all DEPIR integers encoded as decimal strings to avoid
JS Number.MAX_SAFE_INTEGER rounding in verifier.json), validates the declared cdp1 native
point(s) and conversion (pad / copies / direct_sum) at grid size n = 10^k using the
protected reference_circuits.py in /snapshot/files/checkers/reference_circuits.py, and
confirms that the computed exact (W, S, C, L, P) equal the declared claimed_scores.

When the optional `circuit_scan` object is supplied (the §5 kind-3 padding standard):
  - Runs the exact single-gate output-level ODC scan over {0, 1, a, ~a, b, ~b} (plus
    absorbable NOTs) across ALL outputs and ALL valid inputs (including coins z).
  - Reference-circuit exemption: rejects raw submitter-supplied `exempt_nodes`;
    accepts ONLY structured `exempt_refs` ({kind: "D"|"E"|"M", params, input_wires, output_wires})
    verified node-for-node against rebuilt `reference_circuits.py` DAGs!
  - Sound repaired costs: runs iterative greedy 1-at-a-time replacement + DCE
    (`actual_removed = orig_gates - repaired_gates`) per circuit, and applies a delta to
    `repaired_by_id[point_id]` ONLY when `is_point_circuit: true` is declared (and at most
    once per `(point_id, cost_field)`), preventing both overlapping-redundancy over-subtraction
    and small-case-from-headline subtraction!
"""
import copy
import importlib.util
import json
import os
import re
import sys

W = 32768
MAX_INT = 10 ** 60
MIN_ERR_K = 128
DEC_RE = re.compile(r"^(0|[1-9][0-9]{0,60})$")


def _load_sibling(mod_name, filename):
    for candidate in (
        f"/snapshot/files/checkers/{filename}",
        os.path.join(os.path.dirname(os.path.abspath(__file__)), filename),
    ):
        if os.path.isfile(candidate):
            spec = importlib.util.spec_from_file_location(mod_name, candidate)
            mod = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(mod)
            return mod
    raise RuntimeError(f"{filename} not found in protected checker bundle")


def _load_reference_circuits():
    return _load_sibling("depir_ref_circuits", "reference_circuits.py")


def _load_odc_scan():
    return _load_sibling("depir_odc_scan", "odc_scan.py")


def parse_uint(s, name, lo=0, hi=MAX_INT):
    if not isinstance(s, str) or not DEC_RE.match(s):
        raise ValueError(f"{name}: expected canonical decimal integer string")
    v = int(s)
    if v < lo or v > hi:
        raise ValueError(f"{name}: {v} out of range [{lo}, {hi}]")
    return v


def parse_err(v, name):
    if v == "p" or v == "perfect":
        return None
    return parse_uint(v, name, lo=MIN_ERR_K, hi=MAX_INT)


def err_le_2_128(k):
    return k is None or k >= MIN_ERR_K


def sum_err_le_2_128(k1, k2):
    if k1 is None:
        return err_le_2_128(k2)
    if k2 is None:
        return err_le_2_128(k1)
    return k1 >= MIN_ERR_K + 1 and k2 >= MIN_ERR_K + 1


def parse_server(arr, label):
    if not isinstance(arr, list) or len(arr) != 8:
        raise ValueError(f"{label}: expected 8-element server array [S,R,B,U,GA,GP,Cq,Ca]")
    names = ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")
    vals = {nm: parse_uint(arr[i], f"{label}.{nm}") for i, nm in enumerate(names)}
    if vals["B"] > vals["R"]:
        raise ValueError(f"{label}: B > R")
    if vals["U"] > vals["S"]:
        raise ValueError(f"{label}: U > S")
    return vals


def parse_native(pt, idx):
    n0 = parse_uint(pt["n0"], f"pts[{idx}].n0", lo=1)
    s1 = parse_server(pt["s1"], f"pts[{idx}].s1")
    s2 = parse_server(pt["s2"], f"pts[{idx}].s2") if pt.get("s2") is not None else dict(s1)
    gq = parse_uint(pt["gq"], f"pts[{idx}].gq")
    gr = parse_uint(pt["gr"], f"pts[{idx}].gr")
    kc = parse_err(pt["kc"], f"pts[{idx}].kc")
    kp = parse_err(pt["kp"], f"pts[{idx}].kp")
    return {
        "id": pt["id"],
        "n0": n0,
        "servers": [s1, s2],
        "GQ": gq,
        "GR": gr,
        "kc": kc,
        "kp": kp,
    }


def ceil_div(a, b):
    return (a + b - 1) // b


def align_up(s):
    return W * ceil_div(s, W)


def sel(pt, k):
    if k == 1:
        return pt["GR"]
    ca1 = pt["servers"][0]["Ca"]
    ca2 = pt["servers"][1]["Ca"]
    opt1 = pt["GR"] + 3 * (k - 1) * ca1 + 3 * (k - 1) * ca2
    opt2 = k * pt["GR"] + 3 * (k - 1)
    return opt1 if opt1 < opt2 else opt2


def costs_from_servers(servers, L):
    W_val = max(W * s["R"] + s["GA"] for s in servers)
    S_val = max(s["S"] for s in servers)
    C_val = max(s["Cq"] + s["Ca"] for s in servers)
    P_val = max(s["S"] + s["GP"] for s in servers)
    return {"W": W_val, "S": S_val, "C": C_val, "L": L, "P": P_val}


def storage_cap(n):
    return max(1000 * n, 10 ** 14)


def storage_floor(n):
    return (n + 1) // 2


def compute_candidate(rc, n, by_id, conv):
    kind = conv["kind"]
    if kind == "pad":
        pt = by_id[conv["x"]]
        if pt["n0"] < n:
            raise ValueError(f"pad requires n0 >= n ({pt['n0']} < {n})")
        servers = pt["servers"]
        L = pt["GQ"] + pt["GR"]
        kc, kp = pt["kc"], pt["kp"]
        if not (err_le_2_128(kc) and err_le_2_128(kp)):
            raise ValueError("error bound exceeds 2^-128")
    elif kind == "copies":
        pt = by_id[conv["x"]]
        if pt["n0"] >= n:
            raise ValueError(f"copies requires n0 < n ({pt['n0']} >= {n})")
        k = ceil_div(n, pt["n0"])
        if k > MAX_INT:
            raise ValueError("copy count exceeds 10^60")
        servers = []
        for s in pt["servers"]:
            servers.append({
                "S": (k - 1) * align_up(s["S"]) + s["S"],
                "R": k * s["R"],
                "B": k * s["B"],
                "U": k * s["U"],
                "GA": k * s["GA"],
                "GP": k * s["GP"],
                "Cq": s["Cq"],
                "Ca": k * s["Ca"],
            })
        L = pt["GQ"] + rc.D(n, pt["n0"]) + sel(pt, k)
        kc, kp = pt["kc"], pt["kp"]
        if not (err_le_2_128(kc) and err_le_2_128(kp)):
            raise ValueError("error bound exceeds 2^-128")
    elif kind == "direct_sum":
        px = by_id[conv["x"]]
        py = by_id[conv["y"]]
        a = parse_uint(conv["a"], "conversion.a", lo=1)
        b = parse_uint(conv["b"], "conversion.b", lo=1)
        if a * px["n0"] + b * py["n0"] < n:
            raise ValueError("direct_sum fails coverage a*n_X + b*n_Y >= n")
        if not (err_le_2_128(px["kc"]) and err_le_2_128(py["kc"])):
            raise ValueError("direct_sum correctness error exceeds 2^-128")
        if not sum_err_le_2_128(px["kp"], py["kp"]):
            raise ValueError("direct_sum privacy error sum exceeds 2^-128")
        servers = []
        for sx, sy in zip(px["servers"], py["servers"]):
            servers.append({
                "S": a * align_up(sx["S"]) + (b - 1) * align_up(sy["S"]) + sy["S"],
                "R": a * sx["R"] + b * sy["R"],
                "B": a * sx["B"] + b * sy["B"],
                "U": a * sx["U"] + b * sy["U"],
                "GA": a * sx["GA"] + b * sy["GA"],
                "GP": a * sx["GP"] + b * sy["GP"],
                "Cq": sx["Cq"] + sy["Cq"],
                "Ca": a * sx["Ca"] + b * sy["Ca"],
            })
        L = (
            px["GQ"] + py["GQ"]
            + rc.D(n, px["n0"])
            + rc.E(n, a * px["n0"])
            + rc.D(n, py["n0"])
            + sel(px, a)
            + sel(py, b)
            + 3
        )
    else:
        raise ValueError(f"unknown conversion kind: {kind}")

    for j, s in enumerate(servers):
        for nm, val in s.items():
            if val > MAX_INT:
                raise ValueError(f"server[{j}].{nm} exceeds 10^60")
    costs = costs_from_servers(servers, L)
    for nm, val in costs.items():
        if val > MAX_INT:
            raise ValueError(f"cost {nm} exceeds 10^60")
    lo, hi = storage_floor(n), storage_cap(n)
    if not (lo <= costs["S"] <= hi):
        raise ValueError(f"S={costs['S']} outside [{lo}, {hi}]")
    return costs


def _is_const_zero(u, nodes):
    return u == -1 or (u >= 0 and nodes[u][0] == "c" and nodes[u][1] == 0)


def _is_const_one(u, nodes):
    return u == -2 or (u >= 0 and nodes[u][0] == "c" and nodes[u][1] == 1)


def _build_reference_dag(rc, ref_spec):
    """Rebuild the canonical D, E, or M DAG from protected reference_circuits.py."""
    kind = ref_spec.get("kind")
    params = ref_spec.get("params") or {}
    c = rc.Circuit()
    if kind == "D":
        n_val = int(params["n"])
        m_val = int(params["m"])
        if n_val < 2 or m_val < 1:
            raise ValueError("exempt_refs D requires n >= 2, m >= 1")
        x = [c.input() for _ in range(rc.index_width(n_val))]
        q, r = rc.divmod_constant(c, x, m_val)
        return c.nodes, x, q + r
    if kind == "E":
        n_val = int(params["n"])
        m_val = int(params["m"])
        if n_val < 2 or m_val < 0:
            raise ValueError("exempt_refs E requires n >= 2, m >= 0")
        l_val = rc.index_width(n_val)
        x = [c.input() for _ in range(l_val)]
        out, ge = rc.add_constant(c, x, (1 << l_val) - (m_val % (1 << l_val)), l_val)
        if m_val >= (1 << l_val):
            ge = rc.ZERO
        elif m_val == 0:
            ge = rc.ONE
        return c.nodes, x, out + [ge]
    if kind == "M":
        k_val = int(params["k"])
        l_val = int(params["l"])
        if k_val < 1 or l_val < 1:
            raise ValueError("exempt_refs M requires k >= 1, l >= 1")
        t_bits = max(0, (k_val - 1).bit_length())
        strings = [[c.input() for _ in range(l_val)] for _ in range(k_val)]
        t_wires = [c.input() for _ in range(t_bits)]
        out = rc.build_mux_tree(c, strings, t_wires)
        flat_in = [u for row in strings for u in row] + t_wires
        return c.nodes, flat_in, out
    raise ValueError(f"exempt_refs: unsupported kind {kind!r} (expected 'D', 'E', or 'M')")


def verify_exempt_refs(rc, target_nodes, exempt_refs):
    """Verify each declared D/E/M instance node-for-node against reference_circuits.py and return exempt node IDs.

    Matching walks backward from `output_wires` against the rebuilt reference DAG, checking exact op/table
    and operand correspondence down to `input_wires` (and constants). Any mismatch raises ValueError.
    """
    verified_exempt = set()
    for idx, ref in enumerate(exempt_refs):
        ref_nodes, ref_in, ref_out = _build_reference_dag(rc, ref)
        sub_in = list(ref.get("input_wires") or [])
        sub_out = list(ref.get("output_wires") or [])
        if len(sub_in) != len(ref_in):
            raise ValueError(f"exempt_refs[{idx}]: input_wires len {len(sub_in)} != expected {len(ref_in)}")
        if len(sub_out) != len(ref_out):
            raise ValueError(f"exempt_refs[{idx}]: output_wires len {len(sub_out)} != expected {len(ref_out)}")

        ref_in_map = dict(zip(ref_in, sub_in))
        node_map = {}  # ref_u -> target_u

        def match(ru, tu):
            if ru == rc.ZERO:
                if not _is_const_zero(tu, target_nodes):
                    raise ValueError(f"exempt_refs[{idx}]: expected const 0 at target wire {tu}")
                return
            if ru == rc.ONE:
                if not _is_const_one(tu, target_nodes):
                    raise ValueError(f"exempt_refs[{idx}]: expected const 1 at target wire {tu}")
                return
            if ru in ref_in_map:
                if tu != ref_in_map[ru]:
                    raise ValueError(f"exempt_refs[{idx}]: input wire mismatch ref={ru} expected {ref_in_map[ru]} got {tu}")
                return
            if ru in node_map:
                if node_map[ru] != tu:
                    raise ValueError(f"exempt_refs[{idx}]: shared node mismatch ref={ru} ({node_map[ru]} != {tu})")
                return
            if tu < 0 or tu >= len(target_nodes):
                raise ValueError(f"exempt_refs[{idx}]: target node {tu} out of range")
            rnd = ref_nodes[ru]
            tnd = target_nodes[tu]
            if rnd[0] == "c":
                if (rnd[1] == 0 and _is_const_zero(tu, target_nodes)) or (rnd[1] == 1 and _is_const_one(tu, target_nodes)):
                    return
                raise ValueError(f"exempt_refs[{idx}]: const mismatch at target node {tu}")
            if rnd[0] != tnd[0]:
                raise ValueError(f"exempt_refs[{idx}]: op mismatch at target node {tu} ({tnd[0]} != {rnd[0]})")
            node_map[ru] = tu
            if rnd[0] == "not":
                match(rnd[1], tnd[1])
                verified_exempt.add(tu)
            elif rnd[0] == "g":
                if rnd[1] != tnd[1]:
                    raise ValueError(f"exempt_refs[{idx}]: gate table mismatch at target node {tu} ({tnd[1]} != {rnd[1]})")
                match(rnd[2], tnd[2])
                match(rnd[3], tnd[3])
                verified_exempt.add(tu)
            else:
                raise ValueError(f"exempt_refs[{idx}]: unexpected node op {rnd[0]!r}")

        for ro, to in zip(ref_out, sub_out):
            match(ro, to)
    return verified_exempt


class _SimpleCircuit:
    def __init__(self, nodes):
        self.nodes = [tuple(nd) for nd in nodes]


def run_circuit_scan(rc, n, by_id, conv, scan_spec):
    """Run the §5 kind-3 padding standard restricted single-gate ODC scan ({0, 1, a, ~a, b, ~b}).

    Security & soundness guarantees:
      - Exemption security: raw `exempt_nodes` is REJECTED; only `exempt_refs` verified node-for-node against
        protected `reference_circuits.py` (`D`, `E`, `M`) are exempted.
      - Sound repair: repaired gate counts come from exact iterative greedy 1-at-a-time replacement + DCE
        (`actual_removed = orig_gates - repaired_gates`). `repaired_by_id[point_id]` is updated ONLY
        when `is_point_circuit: true` is declared (and at most once per `(point_id, cost_field)`).
    """
    odc = _load_odc_scan()
    items = scan_spec["circuits"] if "circuits" in scan_spec else [scan_spec]
    repaired_by_id = copy.deepcopy(by_id)
    applied_point_fields = set()
    any_point_circuit_repaired = False
    circuit_reports = []
    total_findings = 0

    for item in items:
        if "exempt_nodes" in item and item["exempt_nodes"] is not None:
            raise ValueError(
                "raw exempt_nodes is not accepted: declare verified D/E/M instances under exempt_refs"
            )
        circ = _SimpleCircuit(item["nodes"])
        verified_exempt = verify_exempt_refs(rc, circ.nodes, item.get("exempt_refs") or [])
        if "idx_values" in item:
            idx_vals = item["idx_values"]
        else:
            idx_vals = range(int(item["idx_count"]))
        rep = odc.scan_circuit_odc(
            circ,
            item["outputs"],
            item["idx_wires"],
            idx_vals,
            coin_wires=item.get("coin_wires") or (),
            exempt_nodes=verified_exempt,
            full=False,
        )
        findings = []
        for cat, key in (
            ("const", "const_replaceable"),
            ("own_input", "input_wire_replaceable"),
            ("absorbable_not", "not_absorbable"),
        ):
            for rec in rep[key]:
                findings.append({
                    "gate": rec["gate"],
                    "category": cat,
                    "inputs": rec["inputs"],
                    "replacement": rec["replacement"],
                })
        n_hit = len(findings)
        total_findings += n_hit

        orig_gates = rep["total_counted_gates"]
        repaired_gates = orig_gates
        actual_removed = 0
        repair_budget_hit = False
        if n_hit > 0:
            greedy = odc.repair_circuit_odc_greedy(
                circ,
                item["outputs"],
                item["idx_wires"],
                idx_vals,
                coin_wires=item.get("coin_wires") or (),
                exempt_nodes=verified_exempt,
            )
            orig_gates = greedy["orig_gates"]
            repaired_gates = greedy["repaired_gates"]
            actual_removed = greedy["actual_removed"]
            repair_budget_hit = bool(greedy.get("repair_budget_hit"))

        # Only subtract from a declared native point when this circuit IS that exact point's circuit!
        pid = item.get("point_id")
        cfield = item.get("cost_field", "GQ")
        if actual_removed > 0 and item.get("is_point_circuit") is True and pid and pid in repaired_by_id:
            pf_key = (pid, cfield)
            if pf_key in applied_point_fields:
                raise ValueError(f"duplicate is_point_circuit repair for {pid}.{cfield}")
            applied_point_fields.add(pf_key)
            any_point_circuit_repaired = True
            pt = repaired_by_id[pid]
            if cfield in ("GQ", "GR"):
                pt[cfield] = max(0, pt[cfield] - actual_removed)
            elif cfield == "GA1":
                pt["servers"][0]["GA"] = max(0, pt["servers"][0]["GA"] - actual_removed)
            elif cfield == "GA2":
                pt["servers"][1]["GA"] = max(0, pt["servers"][1]["GA"] - actual_removed)
            elif cfield == "GP1":
                pt["servers"][0]["GP"] = max(0, pt["servers"][0]["GP"] - actual_removed)
            elif cfield == "GP2":
                pt["servers"][1]["GP"] = max(0, pt["servers"][1]["GP"] - actual_removed)

        circuit_reports.append({
            "label": item.get("label", "circuit"),
            "counted_gates": orig_gates,
            "repaired_gates": repaired_gates,
            "actual_removed": actual_removed,
            "repair_budget_hit": repair_budget_hit,
            "exempt_nodes": rep["exempt_nodes_count"],
            "valid_idx_count": rep["valid_idx_count"],
            "max_active_coins": rep["max_active_coins"],
            "scan_seconds": rep["scan_seconds"],
            "removable_count": n_hit,
            "const_count": rep["const_replaceable_count"],
            "own_input_count": rep["input_wire_replaceable_count"],
            "absorbable_not_count": rep["not_absorbable_count"],
            "findings": findings[:64],
            "findings_truncated": max(0, n_hit - 64),
        })

    any_budget_hit = any(cr.get("repair_budget_hit") for cr in circuit_reports)
    repaired_costs = None
    repaired_costs_note = None
    if total_findings > 0 and any_budget_hit:
        repaired_costs_note = "repaired cost: not computed within budget (25s greedy-repair cap reached; see per-gate findings list)"
    elif total_findings > 0 and any_point_circuit_repaired:
        try:
            rc_vals = compute_candidate(rc, n, repaired_by_id, conv)
            repaired_costs = {ax: str(rc_vals[ax]) for ax in ("W", "S", "C", "L", "P")}
        except Exception as exc:
            repaired_costs = {"error": str(exc)[:200]}

    return {
        "passed": total_findings == 0,
        "total_removable_gates": total_findings,
        "circuits": circuit_reports,
        "repaired_costs": repaired_costs,
        "repaired_costs_note": repaired_costs_note,
    }


def main():
    try:
        rc = _load_reference_circuits()
        data = json.load(sys.stdin)
        k = data["k"]
        if type(k) is not int or not (9 <= k <= 24):
            raise ValueError("k must be integer in 9..24")
        n = 10 ** k
        pts_raw = data["pts"]
        if not isinstance(pts_raw, list) or not pts_raw:
            raise ValueError("pts must be non-empty")
        by_id = {}
        for idx, pt in enumerate(pts_raw):
            parsed = parse_native(pt, idx)
            if not parsed["id"] or parsed["id"] in by_id:
                raise ValueError(f"duplicate or empty point id: {parsed['id']!r}")
            by_id[parsed["id"]] = parsed
        costs = compute_candidate(rc, n, by_id, data["conversion"])
        claimed = data["claimed_scores"]
        mismatches = []
        for ax in ("W", "S", "C", "L", "P"):
            want = parse_uint(claimed[ax], f"claimed_scores.{ax}")
            if want != costs[ax]:
                mismatches.append(f"{ax}: claimed {want} != computed {costs[ax]}")
        if mismatches:
            raise ValueError("score mismatch: " + "; ".join(mismatches))

        scan_report = None
        if data.get("circuit_scan") is not None:
            scan_report = run_circuit_scan(rc, n, by_id, data["conversion"], data["circuit_scan"])
            if not scan_report["passed"]:
                out = {
                    "passed": False,
                    "reason": (
                        f"padding_kind3_odc_scan: {scan_report['total_removable_gates']} "
                        f"single-gate removable gate(s) found (const/own-input/absorbable-NOT); see circuit_scan feedback"
                    ),
                    "W": str(costs["W"]),
                    "S": str(costs["S"]),
                    "C": str(costs["C"]),
                    "L": str(costs["L"]),
                    "P": str(costs["P"]),
                    "circuit_scan": scan_report,
                }
                print(json.dumps(out))
                return

        out = {
            "passed": True,
            "reason": "ok",
            "W": str(costs["W"]),
            "S": str(costs["S"]),
            "C": str(costs["C"]),
            "L": str(costs["L"]),
            "P": str(costs["P"]),
        }
        if scan_report is not None:
            out["circuit_scan"] = scan_report
        print(json.dumps(out))
    except Exception as exc:
        print(json.dumps({
            "passed": False,
            "reason": str(exc)[:300],
            "W": "0",
            "S": "0",
            "C": "0",
            "L": "0",
            "P": "0",
        }))


if __name__ == "__main__":
    main()
