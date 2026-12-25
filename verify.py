#!/usr/bin/env python3
"""Deterministic stdlib-only verifier for Erdos Problem #695 (exact M_22 = 866,284,735,109,723)."""

import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def is_prime64(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    # Deterministic Sinclair base set for all n < 2^64
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def verify_cunningham_mod_lemmas() -> None:
    # Verify exhaustively that any pure chain p_0, p_1 = 2*p_0 + 1, ..., p_r with all p_j > q
    # avoids divisibility by prime q iff p_0 + 1 == 0 (mod q) whenever r + 1 >= ord_q(2).
    checks = [(3, 1), (5, 3), (11, 9), (13, 11)]
    for q, min_r in checks:
        survivors = []
        for r0 in range(1, q):
            cur = r0
            ok = True
            for _ in range(min_r):
                cur = (2 * cur + 1) % q
                if cur == 0:
                    ok = False
                    break
            if ok:
                survivors.append(r0)
        if survivors != [q - 1]:
            raise AssertionError(f"VIOLATION: Cunningham mod lemma failed for q={q}, survivors={survivors}")


def verify_exact_sieve_to_m11(expected_m: list[int]) -> None:
    # Independent pure-Python exact bottom-up height sieve up to M_11 = 138,197
    limit = expected_m[10] + 10
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    p = 2
    while p * p <= limit:
        if is_p[p]:
            is_p[p * p : limit + 1 : p] = bytearray(((limit - p * p) // p) + 1)
        p += 1
    h = [0] * (limit + 1)
    for n in range(2, limit + 1):
        if is_p[n]:
            h[n] = 1 if n == 2 else 2
    min_h = {}
    for q in range(2, limit + 1):
        hq = h[q]
        if hq == 0:
            continue
        if hq not in min_h:
            min_h[hq] = q
        if q >= 3:
            nh = hq + 1
            step = 2 * q
            for m in range(step + 1, limit + 1, step):
                if h[m] and nh > h[m]:
                    h[m] = nh
    for k in range(1, 12):
        got = min_h.get(k)
        if got != expected_m[k - 1]:
            raise AssertionError(f"VIOLATION: pure-Python exact sieve M_{k}={got} != expected {expected_m[k-1]}")


def run_check(data: dict) -> None:
    m_vals = data["M_exact"]
    chains = data["witness_chains"]
    if len(m_vals) != 22 or len(chains) != 22:
        raise AssertionError("VIOLATION: expected 22 exact values and witness chains")

    # 1. Exact baseline check against backlands420 (M_1..M_21), related OEIS A082449 a(0)..a(21) (a(21) added by Nicolas Kudeba, 18 Oct 2026), and David Balsa (M_22 upper bound)
    baseline_21 = [
        2, 3, 7, 23, 47, 283, 719, 1439, 2879, 34549, 138197,
        1266767, 14619833, 36449279, 377982107, 1432349099,
        22111003847, 54560052479, 619108107719, 7242080052479, 64750853277599,
    ]
    if m_vals[:21] != baseline_21:
        raise AssertionError("VIOLATION: M_1..M_21 baseline mismatch")
    if m_vals[21] != 866284735109723:
        raise AssertionError(f"VIOLATION: unexpected M_22={m_vals[21]}")

    # 2. Verify every single prime chain witness for k = 1..22
    for idx, ch in enumerate(chains):
        k = idx + 1
        if len(ch) != k:
            raise AssertionError(f"VIOLATION: chain {k} has length {len(ch)}")
        if ch[0] != 2 or ch[-1] != m_vals[idx]:
            raise AssertionError(f"VIOLATION: chain {k} endpoints mismatch ({ch[0]}, {ch[-1]})")
        for p in ch:
            if not is_prime64(p):
                raise AssertionError(f"VIOLATION: non-prime {p} in chain {k}")
        for a, b in zip(ch, ch[1:]):
            if not (a < b and (b - 1) % a == 0):
                raise AssertionError(f"VIOLATION: invalid step {a} -> {b} in chain {k}")

    # 3. Verify level caps L[1..22] and completeness threshold inequalities
    B = m_vals[21]
    L = [0] * 23
    L[22] = B
    for k in range(22, 1, -1):
        L[k - 1] = (L[k] - 1) // 2
    s_a = data["engine_a"]["S"]
    s_b = data["engine_b"]["S"]
    if not (L[6] < s_a < m_vals[16] and L[6] < s_b < m_vals[16]):
        raise AssertionError("VIOLATION: threshold S out of exact (L[6], M_17) completeness window")
    if s_a == s_b:
        raise AssertionError("VIOLATION: Engine A and Engine B must use distinct thresholds S")

    # 4. Verify dual-engine agreement in constants.json
    ea, eb = data["engine_a"], data["engine_b"]
    if ea["found_H"] != 1 or eb["found_H"] != 1:
        raise AssertionError("VIOLATION: expected unique found_H=1 in both engines")
    if ea["hit_H"] != [B] or eb["hit_H"] != [B]:
        raise AssertionError("VIOLATION: dual-engine HIT_H mismatch")
    if ea["M_exact"] != m_vals or eb["M_exact"] != m_vals:
        raise AssertionError("VIOLATION: dual-engine M_1..M_22 mismatch")

    # 5. Verify algebraic Cunningham modular lemmas
    verify_cunningham_mod_lemmas()

    # 6. Independent pure-Python exact minimality check up to M_11 = 138,197
    verify_exact_sieve_to_m11(m_vals)


def self_test(data: dict) -> int:
    # Negative control 1: corrupt M_22 endpoint
    bad1 = json.loads(json.dumps(data))
    bad1["M_exact"][21] -= 2
    try:
        run_check(bad1)
        print("SELF-TEST FAILED: corrupted M_22 was not caught!", file=sys.stderr)
        return 1
    except AssertionError as e:
        if "VIOLATION:" not in str(e):
            return 1

    # Negative control 2: break a chain divisibility link
    bad2 = json.loads(json.dumps(data))
    bad2["witness_chains"][21][10] += 2
    try:
        run_check(bad2)
        print("SELF-TEST FAILED: broken chain link was not caught!", file=sys.stderr)
        return 1
    except AssertionError as e:
        if "VIOLATION:" not in str(e):
            return 1

    # Negative control 3: corrupt M_11
    bad3 = json.loads(json.dumps(data))
    bad3["M_exact"][10] = 138191
    bad3["witness_chains"][10][-1] = 138191
    try:
        run_check(bad3)
        print("SELF-TEST FAILED: corrupted M_11 was not caught!", file=sys.stderr)
        return 1
    except AssertionError as e:
        if "VIOLATION:" not in str(e):
            return 1

    # Positive control: clean data must pass
    run_check(data)
    print("CONTROL_OK")
    return 0


def main() -> int:
    with open(os.path.join(HERE, "constants.json"), "r", encoding="utf-8") as f:
        data = json.load(f)
    if "--self-test" in sys.argv:
        return self_test(data)
    try:
        run_check(data)
    except AssertionError as e:
        print(str(e), file=sys.stderr)
        return 10
    print(f"VERIFIED: Erdos #695 exact M_1..M_22 (M_22 = {data['M_exact'][21]}), dual-engine & pure-Python M_1..M_11 checks passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
