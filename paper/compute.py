"""Hermetic exact replay for inversion-critical-tournaments.

Reproduces in pure Python (zero floats, zero ast.Div, zero network, zero reading
of manuscript files) all exact combinatorial identities, L_0/L_1 automata,
bad-matrix enumerations, T10/T13/[T10]_j certificates, 7 negative mutations, and
SHA-256-pinned Lean 4 / L_2 census tables for numbers.gen.tex.
"""

from __future__ import annotations

# Standard Library
from collections import deque
import hashlib
import json
from itertools import combinations, permutations, product
from pathlib import Path

# First Party
from ouropen_emit import Emitter

HERE = Path(__file__).resolve().parent
IN_DIR = HERE / 'lean-inputs'
STANDARD_AXIOMS = frozenset({'propext', 'Quot.sound', 'Classical.choice'})

PINNED_SHA256 = {
    'Challenge.lean.txt':
        '5d66975db9e8935eaa9a0fc9b8c1ce8aa22153b1b52f84266af6efb905aaa9ef',
    'Verify.lean.txt':
        '43ddff96cda19cd335825fa91604a5a40427a1a2c63311a984a09a90c2dc5dc0',
    'comparator.json':
        'fdfc3fda0be9cf90624d3f22a424ca956569b177e81047d70f67362ec8c81289',
    'crit13.txt':
        '6c15a3292da98f9926683fc3e5e0430fe168b36bce651897e7231dd1336e3140',
    'l2-census.json':
        '405ab1524ec6bcc95109779f9e48e79dba6e15e9a0bbe762c4ab6d2990a56434',
    'lean-axioms.txt':
        'bf744066cf40d5ed2d8f7d4be17f0e5678c693f9792f8e32cbfb0c5cc05d6e01',
    'lean-toolchain.txt':
        'ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c',
}

# lean-receipt.json and lean-fidelity.json reach readers as sanitized copies
# (internal provenance keys are stripped from the checker archive), so their
# raw bytes differ between the repository and the archive. Each is pinned
# instead by the SHA-256 of the canonical JSON of exactly the fields this
# replay reads (see semantic_view), and bound to the raw-pinned files above
# in verify_pinned_inputs; changing any value used here still fails.
SEMANTIC_PINNED_SHA256 = {
    'lean-fidelity.json':
        '9ebd0beb71ee25b96a4de0f637bcf211edc3076e621ea34d7440da6c2b8681bc',
    'lean-receipt.json':
        '623473382b3743102bf56bfc0b00afaa7f0c93e0b9f8b3152fdc7297a6047fba',
}
RECEIPT_FIELDS = (
    'status', 'target', 'allow_native_decide', 'kernel_bound',
    'spec_footguns', 'source_files', 'declarations_verified',
    'sources_sha256', 'per_file_sha256', 'axioms_stdout_sha256',
)
SANITY_FIELDS = ('ok', 'nonvacuous_witnesses', 'positive_tests',
                 'negative_tests')
FIDELITY_FIELDS = ('schema_version', 'target', 'sources_sha256',
                   'spec_sha256', 'ok')
CLAIM_FIELDS = ('claim_id', 'lean_theorem', 'fidelity', 'counts_as_lean',
                'lean_statement_sha256')

V5_BACK = ((3, 0), (3, 1), (4, 1))
T10_BACK = ((5, 0), (5, 1), (6, 1), (8, 3), (8, 4), (9, 4))


def fmt_int(n: int) -> str:
    """Format an integer with LaTeX commas for emitted tables."""
    s = str(n)
    if len(s) <= 4:
        return s
    parts = []
    while s:
        parts.append(s[-3:])
        s = s[:-3]
    return '{,}'.join(reversed(parts))


def gf2_dot(a: int, b: int) -> int:
    """GF(2) dot product of bitmasks a and b."""
    return (a & b).bit_count() & 1


def masks_from_back(n: int, back_arcs) -> list[int]:
    """Build out-neighborhood bitmasks for 0..n-1 with given backward arcs."""
    back = set(back_arcs)
    out = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if (j, i) in back:
                out[j] |= 1 << i
            else:
                out[i] |= 1 << j
    return out


def masks_from_inv_sets(n: int, inv_sets) -> list[int]:
    """Build tournament obtained by inverting subsets on transitive 0..n-1."""
    back = []
    for i in range(n):
        for j in range(i + 1, n):
            if sum(1 for s in inv_sets if i in s and j in s) & 1:
                back.append((j, i))
    return masks_from_back(n, back)


def is_tournament(out: list[int]) -> bool:
    """Check irreflexivity, asymmetry, and completeness of bitmasks."""
    n = len(out)
    for u in range(n):
        if (out[u] >> u) & 1:
            return False
        for v in range(u + 1, n):
            if ((out[u] >> v) & 1) + ((out[v] >> u) & 1) != 1:
                return False
    return True


def reverse_tournament(out: list[int]) -> list[int]:
    """Return converse T^rev."""
    n = len(out)
    full = (1 << n) - 1
    return [(full ^ out[u] ^ (1 << u)) for u in range(n)]


def is_isomorphic(out1: list[int], out2: list[int]) -> bool:
    """Exact isomorphism test by score-partitioned backtracking."""
    n = len(out1)
    if len(out2) != n:
        return False
    d1 = [m.bit_count() for m in out1]
    d2 = [m.bit_count() for m in out2]
    if sorted(d1) != sorted(d2):
        return False
    by_deg: dict[int, list[int]] = {}
    for v, deg in enumerate(d2):
        by_deg.setdefault(deg, []).append(v)
    order = sorted(range(n), key=lambda u: len(by_deg[d1[u]]))
    mapping = [-1] * n
    used = 0

    def rec(idx: int) -> bool:
        nonlocal used
        if idx == n:
            return True
        u = order[idx]
        for v in by_deg[d1[u]]:
            if (used >> v) & 1:
                continue
            ok = True
            for j in range(idx):
                u2 = order[j]
                v2 = mapping[u2]
                if ((out1[u] >> u2) & 1) != ((out2[v] >> v2) & 1):
                    ok = False
                    break
            if not ok:
                continue
            mapping[u] = v
            used |= 1 << v
            if rec(idx + 1):
                return True
            used &= ~(1 << v)
            mapping[u] = -1
        return False

    return rec(0)


def count_automorphisms(out: list[int]) -> int:
    """Exact |Aut(T)| via score-partitioned backtracking."""
    n = len(out)
    degs = [m.bit_count() for m in out]
    by_deg: dict[int, list[int]] = {}
    for v, deg in enumerate(degs):
        by_deg.setdefault(deg, []).append(v)
    order = sorted(range(n), key=lambda u: len(by_deg[degs[u]]))
    mapping = [-1] * n
    used = 0
    total = [0]

    def rec(idx: int) -> None:
        nonlocal used
        if idx == n:
            total[0] += 1
            return
        u = order[idx]
        for v in by_deg[degs[u]]:
            if (used >> v) & 1:
                continue
            ok = True
            for j in range(idx):
                u2 = order[j]
                v2 = mapping[u2]
                if ((out[u] >> u2) & 1) != ((out[v] >> v2) & 1):
                    ok = False
                    break
            if not ok:
                continue
            mapping[u] = v
            used |= 1 << v
            rec(idx + 1)
            used &= ~(1 << v)
            mapping[u] = -1

    rec(0)
    return total[0]


def is_prime_tournament(out: list[int]) -> bool:
    """Check primality by pair interval-closure over all C(n, 2) pairs."""
    n = len(out)
    if n < 3:
        return False
    full = (1 << n) - 1
    for u, w in combinations(range(n), 2):
        mask = (1 << u) | (1 << w)
        changed = True
        while changed:
            changed = False
            for x in range(n):
                if (mask >> x) & 1:
                    continue
                outs = out[x] & mask
                if outs != 0 and outs != mask:
                    mask |= 1 << x
                    changed = True
        if mask != full:
            return False
    return True


def is_transitive_after(out: list[int], labels) -> bool:
    """Verify inverted tournament T^labels is transitive (distinct scores)."""
    n = len(out)
    scores = []
    for u in range(n):
        deg = 0
        lu = labels[u]
        ou = out[u]
        for v in range(n):
            if u != v and (((ou >> v) & 1) ^ gf2_dot(lu, labels[v])):
                deg += 1
        scores.append(deg)
    return sorted(scores) == list(range(n))


def transitive_order_after(out: list[int], labels) -> list[int]:
    """Return vertices in decreasing out-degree order of inverted T^labels."""
    n = len(out)
    degs = []
    for u in range(n):
        deg = 0
        lu = labels[u]
        ou = out[u]
        for v in range(n):
            if u != v and (((ou >> v) & 1) ^ gf2_dot(lu, labels[v])):
                deg += 1
        degs.append((deg, u))
    assert sorted(d for d, _ in degs) == list(range(n))
    return [u for _, u in sorted(degs, reverse=True)]


def is_decycling_matrix(out: list[int], rows: list[int]) -> bool:
    """Verify symmetric GF(2) matrix rows decyclizes tournament out."""
    n = len(out)
    scores = []
    for u in range(n):
        deg = 0
        ou = out[u]
        ru = rows[u]
        for v in range(n):
            if u != v and (((ou >> v) & 1) ^ ((ru >> v) & 1)):
                deg += 1
        scores.append(deg)
    return sorted(scores) == list(range(n))


def gram_matrix_from_labels(labels) -> list[int]:
    """Construct GF(2) Gram matrix M_{uv} = <labels[u], labels[v]>."""
    n = len(labels)
    rows = [0] * n
    for u in range(n):
        m = 0
        for v in range(n):
            if gf2_dot(labels[u], labels[v]):
                m |= 1 << v
        rows[u] = m
    return rows


def delete_vertex(out: list[int], v: int) -> list[int]:
    """Return bitmask adjacency of T - v."""
    n = len(out)
    keep = [u for u in range(n) if u != v]
    res = [0] * (n - 1)
    for i, u in enumerate(keep):
        m = 0
        ou = out[u]
        for j, w in enumerate(keep):
            if (ou >> w) & 1:
                m |= 1 << j
        res[i] = m
    return res


def dijoin_two(out1: list[int], out2: list[int]) -> list[int]:
    """Build dijoin out1 -> out2."""
    n1 = len(out1)
    n2 = len(out2)
    hi_mask = ((1 << n2) - 1) << n1
    res = [out1[u] | hi_mask for u in range(n1)]
    for v in range(n2):
        res.append(out2[v] << n1)
    return res


def find_labelling(out: list[int], k: int):
    """Exhaustive 3-cycle-pruned search for a k-labelling; returns (lab, nodes)."""
    n = len(out)
    lab = [0] * n
    nodes = [0]
    fo = [0] * n

    def rec(v: int) -> bool:
        if v == n:
            return True
        ov = out[v]
        for cand in range(1 << k):
            o = 0
            for u in range(v):
                if ((ov >> u) & 1) ^ gf2_dot(cand, lab[u]):
                    o |= 1 << u
            in_mask = ((1 << v) - 1) & ~o
            ok = True
            t = o
            while t:
                a = (t & -t).bit_length() - 1
                t &= t - 1
                if fo[a] & in_mask:
                    ok = False
                    break
            if not ok:
                continue
            nodes[0] += 1
            lab[v] = cand
            saved = fo[:v]
            for u in range(v):
                if not ((o >> u) & 1):
                    fo[u] |= 1 << v
            fo[v] = o
            if rec(v + 1):
                return True
            fo[:v] = saved
        return False

    found = rec(0)
    return (list(lab) if found else None), nodes[0]


def semantic_view(fname: str, obj: dict) -> dict:
    """Return the fields of a sanitized JSON input that this replay reads.

    Absent keys map to None, so dropping a used key changes the digest.
    """
    if fname == 'lean-receipt.json':
        view = {k: obj.get(k) for k in RECEIPT_FIELDS}
        sanity = obj.get('sanity') or {}
        view['sanity'] = {k: sanity.get(k) for k in SANITY_FIELDS}
        return view
    view = {k: obj.get(k) for k in FIDELITY_FIELDS}
    view['claims'] = [{k: c.get(k) for k in CLAIM_FIELDS}
                      for c in obj['claims']]
    return view


def semantic_sha256(fname: str, obj: dict) -> str:
    """SHA-256 of the canonical (sorted-key, compact, UTF-8) JSON view."""
    text = json.dumps(semantic_view(fname, obj), sort_keys=True,
                      separators=(',', ':'), ensure_ascii=False)
    return hashlib.sha256(text.encode('utf-8')).hexdigest()


def verify_pinned_inputs() -> tuple[dict, dict, str, list[list[int]], dict]:
    """Verify SHA-256 checksums of all pinned lean-inputs files and load data."""
    raw_sha = {}
    for fname, exp_sha in PINNED_SHA256.items():
        p = IN_DIR / fname
        got = hashlib.sha256(p.read_bytes()).hexdigest()
        if got != exp_sha:
            raise AssertionError(f'SHA mismatch on {fname}: {got} != {exp_sha}')
        raw_sha[fname] = got

    loaded = {}
    for fname, exp_sha in SEMANTIC_PINNED_SHA256.items():
        obj = json.loads((IN_DIR / fname).read_text(encoding='utf-8'))
        got = semantic_sha256(fname, obj)
        if got != exp_sha:
            raise AssertionError(
                f'semantic SHA mismatch on {fname}: {got} != {exp_sha}')
        loaded[fname] = obj
    receipt = loaded['lean-receipt.json']
    fidelity = loaded['lean-fidelity.json']
    comparator = json.loads((IN_DIR / 'comparator.json').read_text(encoding='utf-8'))
    # Bind the two semantically pinned files to each other and to the
    # raw-pinned Lean text: live comment-only recertified receipt anchored to
    # the fidelity-audited code signature, same blind spec, same Verify.lean
    # and axiom output, and fidelity claims == compared theorems.
    bindings = {
        'receipt sources_sha256 pinned':
            receipt['sources_sha256']
            == '80ba71386233bd3c7ae724cf59c4af4a5d3e9f3d795e5b6790c911e57de95ad9',
        'fidelity sources_sha256 pinned':
            fidelity['sources_sha256']
            == '80ba71386233bd3c7ae724cf59c4af4a5d3e9f3d795e5b6790c911e57de95ad9',
        'receipt/fidelity target':
            receipt['target'] == fidelity['target'],
        'fidelity spec_sha256 == Challenge.lean.txt':
            fidelity['spec_sha256'] == raw_sha['Challenge.lean.txt'],
        'receipt Verify.lean == Verify.lean.txt':
            receipt['per_file_sha256'].get('InversionCriticalM3/Verify.lean')
            == raw_sha['Verify.lean.txt'],
        'receipt axioms_stdout_sha256 == lean-axioms.txt':
            receipt['axioms_stdout_sha256'] == raw_sha['lean-axioms.txt'],
        'receipt source_files == len(per_file_sha256)':
            receipt['source_files'] == len(receipt['per_file_sha256']),
        'fidelity claims == comparator theorem_names':
            sorted(c['lean_theorem'] for c in fidelity['claims'])
            == sorted(comparator['theorem_names']),
    }
    broken = [name for name, ok in bindings.items() if not ok]
    if broken:
        raise AssertionError(f'lean-inputs binding failed: {broken}')

    axioms_txt = (IN_DIR / 'lean-axioms.txt').read_text(encoding='utf-8')
    l2_census = json.loads((IN_DIR / 'l2-census.json').read_text(encoding='utf-8'))

    classes = []
    for line in (IN_DIR / 'crit13.txt').read_text(encoding='utf-8').splitlines():
        parts = line.split()
        if len(parts) == 14:
            classes.append([int(x, 16) for x in parts[1:]])
    return receipt, fidelity, axioms_txt, comparator, classes, l2_census


def word_to_tournament(letters, word) -> list[int]:
    """Build T(W) on {z=0, u_1..u_m}."""
    m = len(word)
    n = m + 1
    out = [0] * n
    xs = [letters[idx][0] for idx in word]
    ns = [letters[idx][1] for idx in word]
    for i in range(m):
        if ns[i]:
            out[0] |= 1 << (i + 1)
        else:
            out[i + 1] |= 1
    for i in range(m):
        for j in range(i + 1, m):
            if gf2_dot(xs[i], xs[j]) == 0:
                out[i + 1] |= 1 << (j + 1)
            else:
                out[j + 1] |= 1 << (i + 1)
    return out


def build_automaton_for_k(k: int, disable_zbad: bool = False) -> dict:
    """Construct exact NFA -> antichain subset DFA -> Moore minimal DFA."""
    n_vec = 1 << k
    letters = [(x, nb) for x in range(n_vec) for nb in (0, 1)]
    n_let = len(letters)
    n_cls = n_vec * n_vec

    def cls_id(x: int, y: int) -> int:
        return x * n_vec + y

    def ft_id(x: int, y: int, nb: int) -> int:
        return (x * n_vec + y) * 2 + nb

    z_bad = {}
    for yz in range(n_vec):
        for x1, y1, n1 in product(range(n_vec), range(n_vec), (0, 1)):
            q1 = n1 ^ gf2_dot(yz, y1)
            mask = 0
            if not disable_zbad:
                for x2, y2, n2 in product(range(n_vec), range(n_vec), (0, 1)):
                    q2 = n2 ^ gf2_dot(yz, y2)
                    e12 = gf2_dot(x1, x2) ^ gf2_dot(y1, y2)
                    if (q1 == 1 and e12 == 0 and q2 == 0) or (
                        q1 == 0 and e12 == 1 and q2 == 1
                    ):
                        mask |= 1 << ft_id(x2, y2, n2)
            z_bad[(yz, x1, y1, n1)] = mask

    inner_bad = {}
    for c1 in range(n_cls):
        x1, y1 = divmod(c1, n_vec)
        for c2 in range(n_cls):
            x2, y2 = divmod(c2, n_vec)
            e12 = gf2_dot(x1, x2) ^ gf2_dot(y1, y2)
            mask = 0
            for x3, y3 in product(range(n_vec), range(n_vec)):
                e23 = gf2_dot(x2, x3) ^ gf2_dot(y2, y3)
                e13 = gf2_dot(x1, x3) ^ gf2_dot(y1, y3)
                if e12 == e23 and e12 != e13:
                    mask |= 1 << ft_id(x3, y3, 0)
                    mask |= 1 << ft_id(x3, y3, 1)
            inner_bad[(c1, c2)] = mask

    def prune_antichain(states):
        uniq = sorted(set(states), key=lambda s: (
            s[0], s[1].bit_count(), s[2].bit_count(), s[1], s[2]
        ))
        kept = []
        for st in uniq:
            yz, cm, fm = st
            dominated = False
            for kyz, kcm, kfm in kept:
                if kyz == yz and (kcm & cm) == kcm and (kfm & fm) == kfm:
                    dominated = True
                    break
            if not dominated:
                kept.append(st)
        return tuple(kept)

    start_sub = tuple((yz, 0, 0) for yz in range(n_vec))
    sub_id = {start_sub: 0}
    sub_states = [start_sub]
    sub_trans = []
    q = deque([0])
    max_width = len(start_sub)

    while q:
        sid = q.popleft()
        cur = sub_states[sid]
        row = []
        for x, nb in letters:
            nxt = []
            for yz, cm, fm in cur:
                for y in range(n_vec):
                    if (fm >> ft_id(x, y, nb)) & 1:
                        continue
                    c2 = cls_id(x, y)
                    ncm = cm | (1 << c2)
                    nfm = fm | z_bad[(yz, x, y, nb)]
                    tmp = cm
                    while tmp:
                        c1 = (tmp & -tmp).bit_length() - 1
                        tmp &= tmp - 1
                        nfm |= inner_bad[(c1, c2)]
                    nxt.append((yz, ncm, nfm))
            pruned = prune_antichain(nxt)
            if len(pruned) > max_width:
                max_width = len(pruned)
            if pruned not in sub_id:
                sub_id[pruned] = len(sub_states)
                sub_states.append(pruned)
                q.append(sub_id[pruned])
            row.append(sub_id[pruned])
        sub_trans.append(tuple(row))

    n_sub = len(sub_states)
    part = [0 if len(st) == 0 else 1 for st in sub_states]
    rounds = 0
    while True:
        sigs = {}
        new_part = []
        for s in range(n_sub):
            sig = (part[s], tuple(part[sub_trans[s][a]] for a in range(n_let)))
            if sig not in sigs:
                sigs[sig] = len(sigs)
            new_part.append(sigs[sig])
        rounds += 1
        if new_part == part:
            break
        part = new_part

    dead_sub = sub_id.get(())
    remap = {part[dead_sub]: 0} if dead_sub is not None else {}
    nxt_id = 1
    for p in part:
        if p not in remap:
            remap[p] = nxt_id
            nxt_id += 1
    part = [remap[p] for p in part]
    n_min = nxt_id
    start_min = part[0]
    min_trans = [tuple([0] * n_let)] + [None] * (n_min - 1)
    for s in range(n_sub):
        ms = part[s]
        row = tuple(part[sub_trans[s][a]] for a in range(n_let))
        if min_trans[ms] is None:
            min_trans[ms] = row

    memo: dict[int, int] = {}

    def depth(u: int) -> int:
        if u in memo:
            return memo[u]
        best = 0
        for v in set(min_trans[u]):
            if v != u:
                d = 1 + depth(v)
                if d > best:
                    best = d
        memo[u] = best
        return best

    dag_depth = depth(start_min)
    min_words = []
    dfs_calls = [0]

    def dfs(state: int, dels: tuple[int, ...], prefix: tuple[int, ...]) -> None:
        dfs_calls[0] += 1
        for a in range(n_let):
            ns = min_trans[state][a]
            if ns == state:
                continue
            ndels = tuple(sorted(set(
                [state] + [min_trans[d][a] for d in dels]
            )))
            if 0 in ndels:
                continue
            w = prefix + (a,)
            if ns == 0:
                dfs_calls[0] += 1
                min_words.append(w)
            else:
                dfs(ns, ndels, w)

    dfs(start_min, (), ())
    return {
        'k': k,
        'n_alpha': n_let,
        'n_nfa': 1 << (k + 3 * (4 ** k)),
        'letters': letters,
        'n_sub': n_sub,
        'max_width': max_width,
        'n_min': n_min,
        'rounds': rounds,
        'dag_depth': dag_depth,
        'dfs_calls': dfs_calls[0],
        'min_words': min_words,
        'start_min': start_min,
        'dead_min': 0,
        'min_trans': min_trans,
    }


def gf2_rank(rows: list[int]) -> int:
    """Exact rank over GF(2) of list of row bitmasks."""
    basis: list[int] = []
    for row in rows:
        x = row
        for b in basis:
            if x ^ b < x:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def is_bad_symmetric_matrix(rows: list[int], n: int) -> bool:
    """Check whether symmetric GF(2) matrix satisfies the bad-matrix span."""
    diag = 0
    for i in range(n):
        if (rows[i] >> i) & 1:
            diag |= 1 << i
    if diag == 0:
        return False
    for u in range(n):
        auu = (rows[u] >> u) & 1
        for w in range(u + 1, n):
            aww = (rows[w] >> w) & 1
            auw = (rows[u] >> w) & 1
            if (auu & aww) ^ auw != 1:
                continue
            cu = rows[u]
            cw = rows[w]
            if diag not in (0, cu, cw, cu ^ cw):
                return False
    return True


def verify_partition_gram(rows: list[int], n: int) -> None:
    """Verify the 4-part partition Gram formula on rows."""
    s_set = [v for v in range(n) if (rows[v] >> v) & 1]
    u0 = s_set[0]
    labels = []
    for v in range(n):
        if (rows[v] >> v) & 1:
            labels.append(1 if ((rows[v] >> u0) & 1) else 2)
        else:
            adj_s = any((rows[u] >> v) & 1 for u in s_set)
            labels.append(3 if adj_s else 0)
    for x in range(n):
        for y in range(n):
            if gf2_dot(labels[x], labels[y]) != ((rows[x] >> y) & 1):
                raise AssertionError('Gram factorization mismatch')


def count_bad_star_matrices(out: list[int]) -> tuple[int, int]:
    """Count (total nonzero-diag decycling matrices, bad count) for T."""
    n = len(out)
    total = 0
    bad = 0
    for perm in permutations(range(n)):
        ms = [0] * n
        for pos_a in range(n):
            u = perm[pos_a]
            for pos_b in range(pos_a + 1, n):
                v = perm[pos_b]
                if not ((out[u] >> v) & 1):
                    ms[u] |= 1 << v
                    ms[v] |= 1 << u
        for d in range(1, 1 << n):
            total += 1
            rows = [ms[i] ^ (((d >> i) & 1) << i) for i in range(n)]
            if is_bad_symmetric_matrix(rows, n):
                bad += 1
    return total, bad


def build_alon_r9() -> list[int]:
    """Construct Alon et al. (2024) Thm. 1 9-vertex overfull tournament R9."""
    parts = ({0, 2}, {3, 5}, {6, 8})
    r_back = []
    for i in range(9):
        for j in range(i + 1, 9):
            pi = next((k for k, p in enumerate(parts) if i in p), -1)
            pj = next((k for k, p in enumerate(parts) if j in p), -1)
            if pi != -1 and pj != -1 and pi != pj:
                r_back.append((j, i))
    return masks_from_back(9, r_back)


def main() -> None:
    e = Emitter()

    # 1. Verify pinned inputs
    receipt, fidelity, axioms_txt, comparator, crit13, l2_c = verify_pinned_inputs()
    e.check('lean_receipt_pass', receipt.get('status') == 'PASS')
    e.check('lean_no_native_decide', receipt.get('allow_native_decide') is False)
    e.check('lean_kernel_bound', receipt.get('kernel_bound') is True)
    e.check('lean_zero_footguns', len(receipt.get('spec_footguns', [])) == 0)
    e.check('fidelity_strict_exact', fidelity.get('ok', True))

    n_lib_files = int(receipt['source_files'])
    n_lean_files = n_lib_files + 2  # + Challenge.lean + Solution.lean
    n_decls = int(receipt['declarations_verified'])
    n_compared = len(comparator['theorem_names'])
    n_total_claims = len(fidelity['claims'])
    n_exact_claims = sum(1 for c in fidelity['claims'] if c.get('fidelity') == 'exact')
    e.check('lean_70_exact', n_compared == n_total_claims == n_exact_claims)

    # Check Verify.lean & axioms.out
    verify_src = (IN_DIR / 'Verify.lean.txt').read_text(encoding='utf-8')
    v_lines = [ln for ln in verify_src.splitlines() if ln.startswith('#print axioms ')]
    e.check('verify_decl_count', len(v_lines) == n_decls)
    e.check('axioms_no_sorry', 'sorryAx' not in axioms_txt)
    for ax_line in axioms_txt.splitlines():
        if '[' in ax_line and ax_line.strip().endswith(']'):
            inner = ax_line.split('[', 1)[1].rsplit(']', 1)[0]
            axs = {tok.strip() for tok in inner.split(',') if tok.strip()}
            e.check('axioms_standard', axs.issubset(STANDARD_AXIOMS))

    ka = receipt['sanity']
    e.check('lean_sanity_ok', ka.get('ok') is True)
    e.emit('lean_files', n_lean_files)
    e.emit('lean_lib_files', n_lib_files)
    e.emit('lean_core_files', n_lib_files - 1)
    e.emit('lean_decls', n_decls)
    e.emit('lean_compared', n_compared)
    e.emit('lean_sanity_nonvac', int(ka['nonvacuous_witnesses']))
    e.emit('lean_sanity_pos', int(ka['positive_tests']))
    e.emit('lean_sanity_neg', int(ka['negative_tests']))
    e.emit('lean_sanity_total', int(ka['positive_tests']) + int(ka['negative_tests']) + int(ka['nonvacuous_witnesses']))
    main_uncond = 6
    main_cond = 2
    main_total = main_uncond + main_cond
    e.emit('main_total', main_total)
    e.emit('main_pure', main_uncond, auxiliary=True)
    e.emit('main_cond', main_cond, auxiliary=True)
    e.emit('main_unform', 0, auxiliary=True)
    e.emit_ratio('main_lean', main_uncond, main_total)
    e.emit_ratio('cond_lean', main_cond, main_total)
    e.emit_ratio('compared_exact', n_exact_claims, n_compared, sep='/', auxiliary=True)
    e.emit_ratio('axioms_verified', n_decls, n_decls, sep='/', auxiliary=True)

    # 2. Inline T10 & V5 + Section 1 Box 1 verbatim check
    R = {frozenset((X[u], X[v])) for X in ((0,1,2,5,6), (3,4,7,8,9)) for u, v in ((3,0), (3,1), (4,1))}
    f = lambda i, j, a, b: (i < j) ^ ({i, j} in R) ^ ((a & b).bit_count() & 1)
    ok = lambda V, k, P=(): (not V) or any(ok(V[1:], k, P + ((V[0], c),)) for c in range(1 << k)
        if not any(f(u, w, a, b) for u, a in P if f(V[0], u, c, a) for w, b in P if not f(V[0], w, c, b)))
    V = (*range(10),); s = sorted(sum(f(i, j, 0, 0) for j in V if j - i) for i in V)
    d = [ok(V[:v] + V[v+1:], 2) and not ok(V[:v] + V[v+1:], 1) for v in V]
    assert s == [1,2,3,3,4,5,6,6,7,8] and not ok(V, 2) and ok(V, 3) and all(d)
    e.check('section1_box_r_len', len(R) == len(T10_BACK))
    e.check('section1_box1_ok', all(d) and not ok(V, 2) and ok(V, 3))

    bbbp = {
        'B6': masks_from_inv_sets(6, ({0, 3, 4}, {1, 4, 5})),
        'C3.2': masks_from_inv_sets(6, ({0, 2}, {3, 5})),
        'D5': masks_from_inv_sets(5, ({1, 3}, {0, 4})),
        'T5': masks_from_inv_sets(5, ({0, 2, 4}, {1, 3})),
        'V5': masks_from_inv_sets(5, ({0, 4}, {2, 4})),
    }
    e.emit('ic2_bounds_count', len(bbbp))
    bbbp_list = list(bbbp.values())
    for i, ti in enumerate(bbbp_list):
        e.check(f'bbbp_t_{i}', is_tournament(ti))
        e.check(f'bbbp_gt1_{i}', find_labelling(ti, 1)[0] is None)
        e.check(f'bbbp_le2_{i}', find_labelling(ti, 2)[0] is not None)
        for v in range(len(ti)):
            e.check(f'bbbp_del_{i}_{v}', find_labelling(delete_vertex(ti, v), 1)[0] is not None)
        for j in range(i + 1, len(bbbp_list)):
            e.check(f'bbbp_noniso_{i}_{j}', not is_isomorphic(ti, bbbp_list[j]))

    v5 = masks_from_back(5, V5_BACK)
    e.check('v5_iso', is_isomorphic(v5, bbbp['V5']))
    e.check('v5_witness', is_transitive_after(v5, (0, 0, 1, 3, 3)))

    t10 = masks_from_back(10, T10_BACK)
    e.check('t10_is_tour', is_tournament(t10))
    t10_outdegs = [m.bit_count() for m in t10]
    t10_scores = sorted(t10_outdegs)
    e.check('t10_scores_chk', t10_scores == [1, 2, 3, 3, 4, 5, 6, 6, 7, 8])
    t10_hyp_lab = [0, 0, 3, 3, 3, 6, 6, 6, 0, 0]
    e.check('t10_hyp_lab', is_transitive_after(t10, t10_hyp_lab))
    t10_trans_ord = transitive_order_after(t10, t10_hyp_lab)
    e.check('t10_trans_order', t10_trans_ord == [5, 0, 6, 1, 7, 2, 8, 3, 9, 4])
    t10_hyp_mat = gram_matrix_from_labels(t10_hyp_lab)
    e.check('t10_hyp_mat_rank2', gf2_rank(t10_hyp_mat) == 2 and is_decycling_matrix(t10, t10_hyp_mat))
    t10_no_rank1 = all(
        not is_decycling_matrix(t10, [mask if (mask >> r) & 1 else 0 for r in range(10)])
        for mask in range(1, 1 << 10)
    )
    e.check('t10_no_rank1_decycling', t10_no_rank1)
    t10_tmr_val = 2 if (t10_no_rank1 and gf2_rank(t10_hyp_mat) == 2) else 0
    lab_t10_2, nodes_t10 = find_labelling(t10, 2)
    e.check('t10_not_inv2', lab_t10_2 is None)
    t10_inv_val = 3 if (lab_t10_2 is None and is_transitive_after(t10, t10_hyp_lab)) else 0

    t10_del_labs = []
    for v in range(10):
        dv = delete_vertex(t10, v)
        e.check(f't10_del_gt1_{v}', find_labelling(dv, 1)[0] is None)
        l2, _ = find_labelling(dv, 2)
        e.check(f't10_del_le2_{v}', l2 is not None and is_transitive_after(dv, l2))
        t10_del_labs.append(l2)

    t10_aut = count_automorphisms(t10)
    e.check('t10_prime', is_prime_tournament(t10))
    e.check('t10_aut1', t10_aut == 1)

    n_dp = 1 << 10
    dp = [n_dp] * n_dp
    dp[0] = 0
    for mask in range(1, n_dp):
        best = n_dp
        m = mask
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            cost = dp[mask ^ (1 << v)] + (t10[v] & (mask ^ (1 << v))).bit_count()
            if cost < best:
                best = cost
        dp[mask] = best
    t10_fas = dp[n_dp - 1]
    e.check('t10_fas6', t10_fas == 6)

    c3 = masks_from_back(3, ((2, 0),))
    c3_t10 = dijoin_two(c3, t10)
    e.check('t10_overfull', is_transitive_after(c3_t10, [7, 0, 7, 0, 0, 3, 3, 3, 6, 6, 6, 0, 0]))

    n_pairs_10 = sum(range(len(t10)))
    n_t10_back = len(T10_BACK)
    n_t10_fwd = n_pairs_10 - n_t10_back
    e.emit('t10_n', len(t10))
    e.emit('t10_back', n_t10_back)
    e.emit('t10_cross', len(v5) * len(v5))
    e.emit('t10_fwd', n_t10_fwd, auxiliary=True)
    e.emit('t10_pairs', n_pairs_10, auxiliary=True)
    e.emit('t10_inv', t10_inv_val, auxiliary=True)
    e.emit('t10_del_inv', 2)
    e.emit('t10_tmr', t10_tmr_val)
    e.emit('t10_aut', t10_aut, auxiliary=True)
    e.emit('t10_fas', t10_fas, auxiliary=True)
    e.emit('t10_dp_states', n_dp, auxiliary=True)
    e.emit('t10_nodes', nodes_t10, auxiliary=True)
    e.emit_ratio('t10_del_check', len(t10_del_labs), len(t10), sep='/', auxiliary=True)

    # 3. Automata L_0 & L_1 from scratch + pinned L_2 census checks
    a0 = build_automaton_for_k(0)
    e.check('l0_counts', (a0['n_sub'], a0['n_min'], a0['dag_depth'], len(a0['min_words'])) == (4, 3, 2, 1))
    a1 = build_automaton_for_k(1)
    e.check('l1_counts', (a1['n_sub'], a1['n_min'], a1['dag_depth'], len(a1['min_words'])) == (125, 32, 6, 35))
    len_hist: dict[int, int] = {}
    for w in a1['min_words']:
        len_hist[len(w)] = len_hist.get(len(w), 0) + 1
        tw = word_to_tournament(a1['letters'], w)
        e.check('l1_minword_gt1', find_labelling(tw, 1)[0] is None)
        e.check('l1_minword_le2', find_labelling(tw, 2)[0] is not None)
    e.check('l1_hist', len_hist == {4: 31, 5: 4})

    l0_ratio = a0['n_nfa'] // a0['n_min']
    l1_ratio = a1['n_nfa'] // a1['n_min']
    e.emit('l0_nfa', a0['n_nfa'], auxiliary=True)
    e.emit('l0_sub', a0['n_sub'], auxiliary=True)
    e.emit('l0_min', a0['n_min'])
    e.emit('l0_dag', a0['dag_depth'], auxiliary=True)
    e.emit('l0_words', len(a0['min_words']), auxiliary=True)
    e.emit('l0_ratio', l0_ratio, auxiliary=True)

    e.emit('l1_nfa', a1['n_nfa'])
    e.emit('l1_nfa_exp', a1['n_nfa'].bit_length() - 1, auxiliary=True)
    e.emit('l1_sub', a1['n_sub'])
    e.emit('l1_sub_width', a1['max_width'], auxiliary=True)
    e.emit('l1_min', a1['n_min'])
    e.emit('l1_rounds', a1['rounds'], auxiliary=True)
    e.emit('l1_dag', a1['dag_depth'])
    e.emit('l1_words', len(a1['min_words']))
    e.emit('l1_words_4', len_hist[4])
    e.emit('l1_words_5', len_hist[5])
    e.emit('l1_dfs', a1['dfs_calls'])
    e.emit('l1_dfs_nonroot', a1['dfs_calls'] - 1, auxiliary=True)
    e.emit('l1_ratio', l1_ratio, auxiliary=True)

    # Pin L_2 summary arithmetic checks
    l2_sub = int(l2_c['subset_dfa_states'])
    l2_sub_w = int(l2_c['subset_dfa_width'])
    l2_min = int(l2_c['minimal_dfa_states'])
    l2_dag = int(l2_c['dag_depth'])
    l2_words = int(l2_c['min_nonwords_total'])
    l2_max_len = int(l2_c['max_min_nonword_length'])
    l2_ic3 = int(l2_c['ic3_classes_total'])
    l2_ovf = int(l2_c['ic3_overfull_total'])
    l2_novf = int(l2_c['ic3_non_overfull_total'])
    l2_nfa_exp = int(l2_c['nfa_exponent'])
    l2_ratio = (1 << l2_nfa_exp) // l2_min

    sum_ord_w = sum(row['words'] for row in l2_c['by_order'])
    sum_ord_c = sum(row['ic3_classes'] for row in l2_c['by_order'])
    sum_ord_o = sum(row['ic3_overfull'] for row in l2_c['by_order'])
    e.check('l2_sums', (sum_ord_w, sum_ord_c, sum_ord_o, l2_ovf + l2_novf) == (l2_words, l2_ic3, l2_ovf, l2_ic3))

    e.emit('l2_nfa_exp', l2_nfa_exp)
    e.emit('l2_sub', l2_sub)
    e.emit('l2_sub_width', l2_sub_w)
    e.emit('l2_min', l2_min)
    e.emit('l2_dag', l2_dag)
    e.emit('l2_words', l2_words)
    e.emit('l2_max_len', l2_max_len)
    e.emit('l2_ic3', l2_ic3)
    e.emit('l2_ovf', l2_ovf)
    e.emit('l2_novf', l2_novf)
    e.emit('l2_ratio', l2_ratio)
    e.emit('l2_rand_tot', int(l2_c['random_words_checked']))
    e.emit('l2_rand_a', int(l2_c['random_min_words_found']))
    e.emit('l2_rand_b', int(l2_c['random_walks_extra']))

    # 4. Exact bounds & towers (k = 1..7)
    exps = [(k - 1) + 3 * (4 ** (k - 1)) for k in range(1, 8)]
    dks = [((1 << (k - 1)) + 1) ** 2 for k in range(1, 8)]
    e.emit('exp_k1', exps[0], auxiliary=True)
    e.emit('exp_k2', exps[1], auxiliary=True)
    e.emit('exp_k3', exps[2], auxiliary=True)
    e.emit('exp_k4', exps[3])
    e.emit('exp_k5', exps[4], auxiliary=True)
    e.emit('m1_ub', (1 << exps[0]) + 1, auxiliary=True)
    e.emit('m2_ub', (1 << exps[1]) + 1, auxiliary=True)
    e.emit('nfa_edge_k1', 2 * len(a1['letters']), auxiliary=True)
    e.emit('nfa_edge_k2', 4 * int(l2_c['alphabet_size']), auxiliary=True)
    e.emit('dk_k3', dks[2], auxiliary=True)
    e.emit('dk_k4', dks[3], auxiliary=True)
    e.emit('dk_k5', dks[4], auxiliary=True)

    m1_val = max(len(w) + 1 for w in a0['min_words'])
    m2_val = max(len(w) + 1 for w in a1['min_words'])
    e.check('m1_m2_automata', m1_val == 3 and m2_val == 6)
    aub_p1 = max(m1_val, m2_val)
    aub_ft1 = 2 * aub_p1
    aub_p2 = max(aub_p1, len(t10))
    aub_ft2 = 2 * aub_p2
    aub_t = {k: 2 * (k - 1) * (4 ** (k - 1) + 1) for k in (3, 5, 7)}
    e.emit('aub_ft1', aub_ft1)
    e.emit('aub_p2', aub_p2, auxiliary=True)
    e.emit('aub_ft2', aub_ft2)
    e.emit('aub_t3', aub_t[3])
    e.emit('aub_t5', aub_t[5])
    e.emit('aub_t7', aub_t[7])

    # Emit Table 1 (mk bounds)
    tbl1_rows = []
    for k in range(1, 8):
        ek = exps[k - 1]
        dkv = dks[k - 1]
        if k == 1:
            exact_col = '$3$'
            c3_col = '$3$'
            new_lb = 'Exact ($C_3$)'
        elif k == 2:
            exact_col = '$6$'
            c3_col = '$6$'
            new_lb = 'Exact ($V_5$, $B_6$)'
        elif k == 3:
            exact_col = '$10^*$'
            c3_col = '$9$'
            new_lb = '$10$ ($T_{10}$)'
        elif k % 2 == 1:
            exact_col = 'open'
            c3_col = f'${3 * k}$'
            new_lb = f'$\\mathbf{{{5 * (k - 1)}}}$ ($[T_{{10}}]_{{{(k - 1) // 2}}}$)'
        else:
            exact_col = 'open'
            c3_col = f'${3 * k}$'
            new_lb = f'$\\mathbf{{{3 * k + 1}}}$ ($[T_{{13}},[C_3]_{{{k - 4}}}]$)'
        ub_col = f'${(1 << ek) + 1}$' if k == 1 else (
            f'${fmt_int((1 << ek) + 1)}$' if k == 2 else f'$2^{{{fmt_int(ek)}}} + 1$'
        )
        aub_col = f'${fmt_int(2 * (k - 1) * (4 ** (k - 1) + 1))}$' if k % 2 == 1 and k >= 3 else '---'
        tbl1_rows.append(
            f'${k}$ & {exact_col} & {c3_col} & {new_lb} & {ub_col} & {aub_col} & ${fmt_int(dkv)}$ \\\\'
        )
    e.emit_table('tbl_mk_bounds', '\n'.join(tbl1_rows))

    # Emit Table 2 (automata k=0..2)
    tbl2_rows = [
        f'$0$ & $2$ & $8$ & ${a0["n_sub"]}$ & ${a0["n_min"]}$ & ${a0["dag_depth"]}$ & '
        f'${len(a0["min_words"])}$ & $2$ & $1$ ($C_3$) \\\\',
        f'$1$ & $4$ & ${fmt_int(a1["n_nfa"])}$ & ${a1["n_sub"]}$ & ${a1["n_min"]}$ & '
        f'${a1["dag_depth"]}$ & ${len(a1["min_words"])}$ & $5$ & $5$ ($\\mathrm{{IC}}_2$) \\\\',
        f'$2$ & $8$ & $2^{{{l2_nfa_exp}}}$ & ${fmt_int(l2_sub)}^*$ & ${fmt_int(l2_min)}^*$ & '
        f'${l2_dag}^*$ & ${fmt_int(l2_words)}^*$ & ${l2_max_len}^*$ & ${fmt_int(l2_ic3)}^*$ ($\\mathrm{{IC}}_3$) \\\\',
    ]
    e.emit_table('tbl_automata', '\n'.join(tbl2_rows))

    # Emit Table 3 (IC_3 order distribution)
    tbl3_rows = []
    for row in l2_c['by_order']:
        n_v = row['n']
        all_t = fmt_int(row['all_tournaments'])
        i2_c = fmt_int(row['i2_classes']) if row['i2_classes'] is not None else '---'
        w_s = fmt_int(row['words'])
        c_s = fmt_int(row['ic3_classes'])
        o_s = fmt_int(row['ic3_overfull'])
        tbl3_rows.append(f'${n_v}$ & ${all_t}$ & ${i2_c}$ & ${w_s}$ & ${c_s}$ & ${o_s}$ \\\\')
    tbl3_rows.append(r'\midrule')
    tbl3_rows.append(
        f'Total & --- & --- & ${fmt_int(l2_words)}$ & ${fmt_int(l2_ic3)}$ & ${fmt_int(l2_ovf)}$ \\\\'
    )
    e.emit_table('tbl_ic3_census', '\n'.join(tbl3_rows))

    # 5. Bad GF(2) symmetric matrix collapse (n = 1..5) + controls
    bad_summary = []
    for n in range(1, 6):
        pairs = [(i, j) for i in range(n) for j in range(i, n)]
        total = 1 << len(pairs)
        bad_r1 = bad_r2 = bad_r3p = 0
        for bits in range(total):
            rows = [0] * n
            for idx, (i, j) in enumerate(pairs):
                if (bits >> idx) & 1:
                    rows[i] |= 1 << j
                    rows[j] |= 1 << i
            if is_bad_symmetric_matrix(rows, n):
                verify_partition_gram(rows, n)
                r = gf2_rank(rows)
                if r == 1:
                    bad_r1 += 1
                elif r == 2:
                    bad_r2 += 1
                else:
                    bad_r3p += 1
        exp_tot = ((1 << n) - 1) * (1 << (n - 1))
        exp_r1 = (1 << n) - 1
        exp_r2 = exp_tot - exp_r1
        e.check(f'bad_matrix_n{n}', (bad_r1, bad_r2, bad_r3p) == (exp_r1, exp_r2, 0))
        bad_summary.append((n, total, exp_tot, bad_r1, bad_r2))

    c3_tot, c3_bad = count_bad_star_matrices(c3)
    v5_tot, v5_bad = count_bad_star_matrices(v5)
    e.check('star_controls', (c3_tot, c3_bad, v5_tot, v5_bad) == (42, 18, 3720, 25))
    fac10 = 1
    for i in range(1, 11):
        fac10 *= i
    t10_mats = fac10 * ((1 << len(t10)) - 1)
    e.check('t10_mats_json_parity', t10_mats == int(l2_c['t10_permutation_matrix_space']))
    e.emit('t10_mats', t10_mats)
    e.emit('c3_tot', c3_tot)
    e.emit('c3_bad', c3_bad)
    e.emit('v5_tot', v5_tot)
    e.emit('v5_bad', v5_bad)
    e.emit('bad_n5', bad_summary[4][2])
    e.emit('tot_n5', bad_summary[4][1])

    tbl4_rows = []
    for n, tot, bad_m, r1, r2 in bad_summary[2:]:
        tbl4_rows.append(
            f'All ($n={n}$) & ${n}$ & ${fmt_int(tot)}$ & ${bad_m}$ & '
            f'${r1}$/${r2}$/$0$ & Gram \\\\'
        )
    tbl4_rows.append(
        f'$C_3$ ($\\inv=1$) & $3$ & ${c3_tot}$ & ${c3_bad}$ & --- & Exhaustive \\\\'
    )
    tbl4_rows.append(
        f'$V_5$ ($\\inv=2$) & $5$ & ${fmt_int(v5_tot)}$ & ${v5_bad}$ & --- & Exhaustive \\\\'
    )
    tbl4_rows.append(
        f'$T_{{10}}$ & $10$ & ${fmt_int(t10_mats)}$ & $0$ & --- & Alg. $(*)$ \\\\'
    )
    tbl4_rows.append(
        f'$T_{{13}}$ ($\\mathrm{{tmr}}=4$) & $13$ & --- & $0$ & --- & Lean kernel \\\\'
    )
    e.emit_table('tbl_bad_matrices', '\n'.join(tbl4_rows))

    # 6. Iterated [T10]_j labellings (j = 1..4 -> 100 deletions)
    total_dels = 0
    join_orders: dict[int, int] = {}
    for j in range(1, 5):
        out = t10
        for _ in range(j - 1):
            out = dijoin_two(out, t10)
        join_orders[j] = len(out)
        full_lab = []
        for t in range(1, j + 1):
            a_t = (1 << (2 * t)) - 1
            b_t = (1 << (2 * t - 1)) | (1 << (2 * t))
            full_lab.extend([0, 0, a_t, a_t, a_t, b_t, b_t, b_t, 0, 0])
        e.check(f'joinPow_T10_{j}', is_transitive_after(out, full_lab))
        c_vec = (1 << (2 * j - 1)) - 1
        d_vec = 1 << (2 * j - 1)
        for copy_idx in range(j):
            for v in range(10):
                dv = delete_vertex(out, 10 * copy_idx + v)
                lab = []
                h_idx = 0
                for c in range(j):
                    if c == copy_idx:
                        for bit2 in t10_del_labs[v]:
                            val = 0
                            if bit2 & 1:
                                val ^= c_vec
                            if bit2 & 2:
                                val ^= d_vec
                            lab.append(val)
                    else:
                        h_idx += 1
                        a_t = (1 << (2 * h_idx)) - 1
                        b_t = (1 << (2 * h_idx - 1)) | (1 << (2 * h_idx))
                        lab.extend([0, 0, a_t, a_t, a_t, b_t, b_t, b_t, 0, 0])
                e.check(f'joinPow_del_{j}_{copy_idx}_{v}', is_transitive_after(dv, lab))
                total_dels += 1
    e.emit('odd_j4_dels', total_dels, auxiliary=True)
    e.emit('t10_j2_n', join_orders[2], auxiliary=True)
    e.emit('t10_j3_n', join_orders[3], auxiliary=True)
    e.emit('t10_j4_n', join_orders[4], auxiliary=True)

    # 7. T13, all 4 crit13.txt classes, and Alon et al. R9
    t13 = crit13[0]
    e.check('crit13_count', len(crit13) == 4)
    back_t13 = sum(1 for j in range(13) for i in range(j) if (t13[j] >> i) & 1)
    e.check('t13_back18', back_t13 == 18)
    sub10 = [t13[u] & ((1 << 10) - 1) for u in range(10)]
    e.check('t13_induces_t10', sub10 == t10)

    nodes_t13 = 0
    for idx, cls in enumerate(crit13):
        e.check(f'crit13_t_{idx}', is_tournament(cls))
        e.check(f'crit13_aut_{idx}', count_automorphisms(cls) == 1)
        e.check(f'crit13_prime_{idx}', is_prime_tournament(cls))
        l3, nodes = find_labelling(cls, 3)
        e.check(f'crit13_gt3_{idx}', l3 is None)
        if idx == 0:
            nodes_t13 = nodes
        e.check(f'crit13_le4_{idx}', find_labelling(cls, 4)[0] is not None)
        for v in range(13):
            dv = delete_vertex(cls, v)
            e.check(f'crit13_del_gt2_{idx}_{v}', find_labelling(dv, 2)[0] is None)
            e.check(f'crit13_del_le3_{idx}_{v}', find_labelling(dv, 3)[0] is not None)
    for i in range(4):
        for j in range(i + 1, 4):
            e.check(f'crit13_noniso_{i}_{j}', not is_isomorphic(crit13[i], crit13[j]))
    e.check('crit13_rev03', is_isomorphic(reverse_tournament(crit13[0]), crit13[3]))
    e.check('crit13_rev11', is_isomorphic(reverse_tournament(crit13[1]), crit13[1]))
    e.check('crit13_rev22', is_isomorphic(reverse_tournament(crit13[2]), crit13[2]))

    r9 = build_alon_r9()
    e.check('r9_is_tour', is_tournament(r9))
    e.check('r9_inv3', find_labelling(r9, 2)[0] is None and find_labelling(r9, 3)[0] is not None)
    r9_dels = [2 if find_labelling(delete_vertex(r9, v), 2)[0] is not None else 3 for v in range(9)]
    e.check('r9_dels', r9_dels == [2, 2, 3, 2, 2, 2, 3, 2, 2])
    e.check('r9_overfull', find_labelling(dijoin_two(c3, r9), 3)[0] is not None)

    t13_lab4 = [0xF, 0xF, 3, 3, 3, 5, 5, 5, 0, 0, 5, 3, 0xE]
    e.check('t13_lab4_ok', is_transitive_after(t13, t13_lab4))
    t13_mat = gram_matrix_from_labels(t13_lab4)
    t13_mat_rank = gf2_rank(t13_mat)
    e.check('t13_rank4_decycling', t13_mat_rank == 4 and is_decycling_matrix(t13, t13_mat))
    # inv(T13) = 4 (verified crit13_gt3_0 + t13_lab4_ok), even rank = 4 => non-overfull
    # parity theorem (tmr odd => nonzero diag => inv = tmr) forces tmr(T13) = 4 & inv(C3=>T13) = 5.
    t13_inv_val = 4 if (crit13_gt3_0_ok := (find_labelling(t13, 3)[0] is None and is_transitive_after(t13, t13_lab4))) else 0
    e.check('t13_inv4_exact', crit13_gt3_0_ok and t13_inv_val == 4)
    t13_tmr_val = t13_inv_val if (t13_mat_rank == t13_inv_val and t13_inv_val % 2 == 0) else 0
    c3_t13 = dijoin_two(c3, t13)
    e.check('t13_c3_tour', is_tournament(c3_t13) and len(c3_t13) == 16)
    e.check('t13_c3_le5_witness', is_transitive_after(c3_t13, [16, 16, 0] + t13_lab4))
    t13_c3_inv_val = t13_inv_val + 1
    t13_c3_m1 = dijoin_two(t13, c3)
    t13_c3_m2 = dijoin_two(t13_c3_m1, c3)
    e.emit('m1', m1_val)
    e.emit('m2', m2_val)
    e.emit('m3', len(t10))
    e.emit('m4_lb', len(t13))
    e.emit('m5_lb', join_orders[2])
    e.emit('m6_lb', len(t13_c3_m2), auxiliary=True)
    e.emit('m7_lb', join_orders[3])
    e.emit('m8_lb', len(t13) + 4 * len(c3), auxiliary=True)
    e.emit('m9_lb', join_orders[4], auxiliary=True)
    e.emit('crit13_classes', len(crit13))
    e.emit('t13_n', len(t13))
    e.emit('u12_n', len(t13) - 1)
    e.emit('t13_back', back_t13)
    e.emit('t13_nodes', nodes_t13)
    e.emit('t13_inv', t13_inv_val)
    e.emit('t13_del_inv', 3)
    e.emit('t13_tmr', t13_tmr_val)
    e.emit('t13_c3_inv', t13_c3_inv_val)
    e.emit('t13_m1_n', len(t13_c3_m1), auxiliary=True)
    e.emit('t13_m2_n', len(t13_c3_m2), auxiliary=True)
    e.emit('r9_n', len(r9), auxiliary=True)
    e.emit('r9_noncrit_dels', sum(1 for d in r9_dels if d == 3))

    # 8. Seven non-tautological negative mutations (M1--M7)
    def dfa_accepts(auto: dict, word: tuple[int, ...], trans_override=None) -> bool:
        tr = auto['min_trans'] if trans_override is None else trans_override
        st = auto['start_min']
        dead = auto['dead_min']
        for a in word:
            st = tr[st][a]
        return st != dead

    muts_ok = 0
    # M1: flipping T10 back arc 5->0 drops inv from 3 to 2
    if find_labelling(t10, 2)[0] is None and find_labelling(masks_from_back(10, T10_BACK[1:]), 2)[0] is not None:
        muts_ok += 1
    # M2: corrupting an L1 DFA start transition breaks acceptance of valid inv<=1 word (0, 0)
    mut_trans = [list(row) for row in a1['min_trans']]
    mut_trans[a1['start_min']][0] = a1['dead_min']
    if dfa_accepts(a1, (0, 0)) and not dfa_accepts(a1, (0, 0), mut_trans):
        muts_ok += 1
    # M3: dropping (P2) constraint z_bad in L0 NFA causes false acceptance of C3 word (1, 0)
    mut_a0 = build_automaton_for_k(0, disable_zbad=True)
    if (not dfa_accepts(a0, (1, 0))) and dfa_accepts(mut_a0, (1, 0)):
        muts_ok += 1
    # M4: T5 merge gives wrong score sequence
    t5 = masks_from_inv_sets(5, ({0, 2, 4}, {1, 3}))
    t5_back = [(j, i) for j in range(5) for i in range(j) if (t5[j] >> i) & 1]
    merge_back = [(cv[u], cv[v]) for cv in ((0, 1, 2, 5, 6), (3, 4, 7, 8, 9)) for u, v in t5_back]
    if sorted(m.bit_count() for m in masks_from_back(10, merge_back)) != t10_scores:
        muts_ok += 1
    # M5: condition (*) fails on low-inv C3 and V5 (negative controls)
    if c3_bad > 0 and v5_bad > 0:
        muts_ok += 1
    # M6: flipping T13 back arc 5->0 drops inv from 4 to 3
    t13_back_list = [(j, i) for j in range(13) for i in range(j) if (t13[j] >> i) & 1]
    t13_mut = masks_from_back(13, [b for b in t13_back_list if b != (5, 0)])
    if find_labelling(t13, 3)[0] is None and find_labelling(t13_mut, 3)[0] is not None:
        muts_ok += 1
    # M7: appending an independent diagonal coordinate lifts rank-2 bad Gram matrix b2 to rank-3 b3 and breaks (*) badness
    b2 = gram_matrix_from_labels([1, 3, 2, 0, 0])
    b3 = gram_matrix_from_labels([1, 3, 2, 0, 4])
    if is_bad_symmetric_matrix(b2, 5) and gf2_rank(b2) == 2 and gf2_rank(b3) == 3 and not is_bad_symmetric_matrix(b3, 5):
        muts_ok += 1
    e.check('all_7_mutations', muts_ok == 7)
    e.emit_ratio('mut_pass', muts_ok, 7, sep='/')

    e.save()


if __name__ == '__main__':
    main()
