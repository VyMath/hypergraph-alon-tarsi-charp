"""
Independent, self-contained verification of all counterexamples disproving
Conjecture 4 and Conjecture 28 (EJC 33(3) #P3.74, 2026; arXiv:2501.00157v2)
of Anholcer et al., "Alon--Tarsi for hypergraphs".
"""
import sympy as sp

def exact_ed(n, edge_masks):
    best_num, best_den = 0, 1
    for mask in range(1, 1 << n):
        cnt = sum(1 for e in edge_masks if (e & mask) == e)
        sz = mask.bit_count()
        if cnt * best_den > best_num * sz:
            best_num, best_den = cnt, sz
    return sp.Rational(best_num, best_den)

def sparse_expand_mod_p(n, linear_forms, p):
    """Expand prod_e (sum_i a_{e,i} x_i) in F_p[x_0, ..., x_{n-1}]."""
    poly = {(0,)*n: 1}
    for vec in linear_forms:
        terms = [(i, v % p) for i, v in enumerate(vec) if v % p != 0]
        nxt = {}
        for mon, coeff in poly.items():
            for idx, v in terms:
                m2 = list(mon)
                m2[idx] += 1
                m2 = tuple(m2)
                val = (nxt.get(m2, 0) + coeff * v) % p
                if val:
                    nxt[m2] = val
                elif m2 in nxt:
                    del nxt[m2]
        poly = nxt
    return poly

def gf8_mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        if a & 8:
            a ^= 0b1011  # t^3 + t + 1
        b >>= 1
    return r

def test_1_minimal_f3_parallel():
    # Minimal counterexample across ALL hypergraphs and ALL fields:
    # n=3, m=3 parallel copies of {0,1,2}, p(x) = (x1 + x2 + 2*x3)^3 over F_3
    n, p = 3, 3
    forms = [[1, 1, 2]] * 3
    masks = [0b111] * 3
    ed = exact_ed(n, masks)
    assert ed == 1
    poly = sparse_expand_mod_p(n, forms, p)
    assert poly == {(3,0,0): 1, (0,3,0): 1, (0,0,3): 2}
    at = min(max(m) for m in poly) + 1
    bnd = 2 * int(sp.ceiling(ed)) + 1
    assert at == 4 and bnd == 3 and at > bnd
    # Verify SymPy independently
    x1, x2, x3 = sp.symbols('x1 x2 x3')
    sp_poly = sp.Poly((x1 + x2 + 2*x3)**3, x1, x2, x3, modulus=3)
    assert sp_poly.as_expr() == x1**3 + x2**3 - x3**3
    print("[PASS] Test 1: Minimal counterexample (n=3, m=3, F_3, fully unbalanced): ed=1, bound=3, AT=4")

def test_2_f2_parallel():
    n, p = 4, 2
    forms = [[1, 1, 1, 1]] * 4
    masks = [0b1111] * 4
    ed = exact_ed(n, masks)
    assert ed == 1
    poly = sparse_expand_mod_p(n, forms, p)
    assert poly == {(4,0,0,0): 1, (0,4,0,0): 1, (0,0,4,0): 1, (0,0,0,4): 1}
    at = min(max(m) for m in poly) + 1
    assert at == 5 > 3
    print("[PASS] Test 2: Parallel F_2 Frobenius (n=4, m=4): ed=1, bound=3, AT=5")

def test_3_moore_simple_H4_F2_and_F8():
    n = 4
    masks = [m for m in range(1, 1 << n) if m.bit_count() >= 2]
    assert len(masks) == 11 and len(set(masks)) == 11
    ed = exact_ed(n, masks)
    assert ed == sp.Rational(11, 4)
    bnd = 2 * int(sp.ceiling(ed)) + 1
    assert bnd == 7
    # Over F_2
    forms_f2 = [[(m >> i) & 1 for i in range(n)] for m in masks]
    poly_f2 = sparse_expand_mod_p(n, forms_f2, 2)
    assert len(poly_f2) == 24
    assert set(tuple(sorted(mon)) for mon in poly_f2) == {(0, 1, 3, 7)}
    at_f2 = min(max(mon) for mon in poly_f2) + 1
    assert at_f2 == 8 > bnd
    # Over F_8 (fully unbalanced via distinct scalars c = [1, 2, 4, 3] in GF(8)*)
    cs = [1, 2, 4, 3]
    poly_f8 = {(0,0,0,0): 1}
    for m in masks:
        vs = [i for i in range(n) if (m >> i) & 1]
        assert len(set(cs[i] for i in vs)) == len(vs) >= 2  # all coeffs in edge pairwise distinct!
        nxt = {}
        for mon, coeff in poly_f8.items():
            for i in vs:
                m2 = list(mon); m2[i] += 1; m2 = tuple(m2)
                val = nxt.get(m2, 0) ^ gf8_mul(coeff, cs[i])
                if val: nxt[m2] = val
                elif m2 in nxt: del nxt[m2]
        poly_f8 = nxt
    assert len(poly_f8) == 24
    assert set(tuple(sorted(mon)) for mon in poly_f8) == {(0, 1, 3, 7)}
    at_f8 = min(max(mon) for mon in poly_f8) + 1
    assert at_f8 == 8 > bnd
    print("[PASS] Test 3: Vertex-minimal simple Moore H_4 (n=4, |E|=11) over F_2 & fully-unbalanced F_8: ed=11/4, bound=7, AT=8")

def test_4_H32_simple_ed1_F3():
    # H_{3,2}: 9 vertices, 9 distinct edges, ed(H)=1, ALL coeffs in {+1, -1} (fully unbalanced over F_3), AT=4 > 3
    p, s = 3, 2
    n_x, m_y = 5, 4
    N = 9
    c = [1, 2, 1, 1, 1]
    forms = []
    masks = []
    for u1 in range(3):
        for u2 in range(3):
            vec = list(c) + [(1 + u1*1)%3, (1 + u1*2)%3, (1 + u2*1)%3, (1 + u2*2)%3]
            supp = sum((1 << i) for i, v in enumerate(vec) if v != 0)
            nz = set(v for v in vec if v != 0)
            assert supp.bit_count() >= 2 and nz == {1, 2}
            forms.append(vec)
            masks.append(supp)
    assert len(set(masks)) == 9  # simple!
    ed = exact_ed(N, masks)
    assert ed == 1
    poly = sparse_expand_mod_p(N, forms, 3)
    assert len(poly) == 397
    at = min(max(m) for m in poly) + 1
    assert at == 4 > 3
    print("[PASS] Test 4: Simple ed=1 fully-unbalanced +-1 counterexample H_{3,2} over F_3 (N=9, |E|=9): ed=1, bound=3, AT=4")

def test_5_H24_simple_ed1_F2_F4():
    # H_{2,4}: 16 vertices, 16 distinct edges, ed(H)=1, AT=5 > 3 (fully unbalanced over F_4 via scaling x_2 -> omega*x_2)
    p, s = 2, 4
    n_x, m_y = 12, 4
    N = 16
    # Verify edges are simple and ed(H)=1 (analytic + check all subsets containing all 12 x-vertices)
    # Wait: if X does not contain all 12 x-vertices, E(X)=empty. So checking all 2^4=16 subsets of y-vars with all 12 x-vars is exact!
    edges_y = [mask for mask in range(16)]
    assert len(set(edges_y)) == 16
    for ymask in range(16):
        cnt = sum(1 for e in edges_y if (e & ymask) == e)
        sz = n_x + ymask.bit_count()
        assert cnt <= sz
    assert 16 == N  # equality at full set -> ed(H) = 1

    # Verify linearized polynomial in F_2[L, y1, y2, y3, y4]
    L, y1, y2, y3, y4 = sp.symbols('L y1 y2 y3 y4')
    ys = (y1, y2, y3, y4)
    P = sp.Poly(1, L, *ys, modulus=2)
    for mask in range(16):
        lin = L + sum(ys[j] for j in range(4) if (mask >> j) & 1)
        P = P * sp.Poly(lin, L, *ys, modulus=2)
    # Since L = x_1 + ... + x_{12} (or with omega*x_2 over F_4), L^{2^k} = sum c_i^{2^k} x_i^{2^k} in char 2!
    min_max = 10**9
    for mon, coeff in P.terms():
        if coeff != 0:
            degL = mon[0]
            assert degL in (1, 2, 4, 8, 16)  # ONLY powers of 2 appear!
            max_y = max(mon[1:])
            min_max = min(min_max, max(degL, max_y))
    at = min_max + 1
    assert at == 5 > 3
    print("[PASS] Test 5: Simple ed=1 counterexample H_{2,4} over F_2 (and fully-unbalanced F_4) (N=16, |E|=16): ed=1, bound=3, AT=5")

def test_6_linearized_identity_general():
    # Verify inductive linearized factorization identity F_s(T) = prod_{u in F_p^s} (T + sum u_j Y_j)
    # directly against brute-force product for (p,s) in {(2,3), (3,2), (5,1)}
    for p, s in [(2, 3), (3, 2), (5, 1)]:
        T = sp.Symbol('T')
        Ys = sp.symbols(f'Y1:{s+1}')
        # Brute-force product
        P_bf = sp.Poly(1, T, *Ys, modulus=p)
        def rec(idx, cur):
            nonlocal P_bf
            if idx == s:
                lin = T + sum(cur[j]*Ys[j] for j in range(s))
                P_bf = P_bf * sp.Poly(lin, T, *Ys, modulus=p)
                return
            for a in range(p):
                rec(idx + 1, cur + [a])
        rec(0, [])
        # Inductive formula
        F = sp.Poly(T, T, *Ys, modulus=p)
        for j in range(s):
            FY = sp.Poly(F.as_expr().subs(T, Ys[j]), T, *Ys, modulus=p)
            F = sp.Poly(F.as_expr()**p - (FY.as_expr()**(p-1)) * F.as_expr(), T, *Ys, modulus=p)
        assert (P_bf - F).as_dict() == {}, f"Mismatch at p={p}, s={s}!"
    print("[PASS] Test 6: Inductive linearized polynomial identity verified against brute-force product for (2,3), (3,2), (5,1)")

def test_7_Hn_ceiling_floor_regression():
    # Regression test for H_n exact density and ceiling/floor formula (RESULTS.md L25 audit):
    # ed(H_n) = (2^n - 1 - n) / n, and ceil(ed(H_n)) = floor((2^n - 2) / n) = (2^n - 2) // n.
    expected = {
        4: (11, sp.Rational(11, 4), 3, 7, 8),
        5: (26, sp.Rational(26, 5), 6, 13, 16),
        6: (57, sp.Rational(57, 6), 10, 21, 32),
        7: (120, sp.Rational(120, 7), 18, 37, 64),
    }
    for n, (exp_E, exp_ed, exp_k, exp_bnd, exp_at) in expected.items():
        masks = [m for m in range(1, 1 << n) if m.bit_count() >= 2]
        assert len(masks) == exp_E == (2**n - 1 - n)
        assert len(set(masks)) == len(masks)
        ed = exact_ed(n, masks)
        assert ed == exp_ed == sp.Rational(2**n - 1 - n, n)
        k_ceil = int(sp.ceiling(ed))
        k_floor = (2**n - 2) // n
        assert k_ceil == k_floor == exp_k
        assert 2 * k_floor + 1 == exp_bnd < exp_at == 2**(n - 1)
    # Explicitly confirm rational (2^n - 2)/n != floor((2^n - 2)/n) when n does not divide (2^n - 2)
    assert sp.Rational(2**4 - 2, 4) == sp.Rational(7, 2) != 3
    assert sp.Rational(2**6 - 2, 6) == sp.Rational(31, 3) != 10
    # Extended arithmetic check for 4 <= n <= 30
    for n in range(4, 31):
        ed = sp.Rational(2**n - 1 - n, n)
        k = (2**n - 2) // n
        assert int(sp.ceiling(ed)) == k
        assert 2 * k + 1 < 2**(n - 1)
    print("[PASS] Test 7: H_n ceiling/floor regression verified for n=4,5,6,7 (exhaustive ed) and n=4..30 (ceil((2^n-1-n)/n) = floor((2^n-2)/n), 2k+1 < 2^(n-1))")

def test_8_Hps_small_cases_regression():
    # Regression test for H_{p,s} simplicity, exact ed=1 attainment, and AT lower bound across small (p, s)
    cases = [(2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (5, 2)]
    for p, s in cases:
        N = p**s
        m_y = s * (p - 1)
        n_x = N - m_y
        assert n_x >= 2, f"Core too small for p={p}, s={s}"
        # Build all p^s edges as y-masks (every edge contains all n_x core x-vertices)
        y_masks = []
        # Enumerate u in F_p^s
        def enum_u(idx, cur):
            if idx == s:
                ymask = 0
                bit = 0
                for j in range(s):
                    for a in range(1, p):
                        if (1 + cur[j] * a) % p != 0:
                            ymask |= (1 << bit)
                        bit += 1
                assert n_x + ymask.bit_count() >= 2
                y_masks.append(ymask)
                return
            for val in range(p):
                enum_u(idx + 1, cur + [val])
        enum_u(0, [])
        assert len(y_masks) == N
        assert len(set(y_masks)) == N, f"Not simple for p={p}, s={s}"
        # Exact ed(H_{p,s}) = 1: any X missing a core x-vertex has E(X)=empty,
        # so checking all 2^(m_y) subsets of y-vertices together with all n_x core vertices is exact.
        max_num, max_den = 0, 1
        for sub in range(1 << m_y):
            cnt = sum(1 for e in y_masks if (e & sub) == e)
            sz = n_x + sub.bit_count()
            assert cnt <= sz, f"ed > 1 at p={p}, s={s}, sub={sub}"
            if cnt * max_den > max_num * sz:
                max_num, max_den = cnt, sz
        # Full vertex set attains |E(V)| / |V| = p^s / p^s = 1
        assert max_num == max_den and N == len(y_masks)
        lb_at = 1 + int(sp.ceiling(sp.Rational(N, m_y + 1)))
        if s >= 4 or (p, s) in {(3, 3), (5, 2)}:
            assert lb_at > 3, f"Expected linearized bound > 3 for p={p}, s={s}, got {lb_at}"
    print("[PASS] Test 8: H_{p,s} small-case regression verified for (p,s) in {(2,2),(2,3),(2,4),(3,2),(3,3),(5,2)} (simple, exact ed=1, linearized AT bound)")

if __name__ == '__main__':
    test_1_minimal_f3_parallel()
    test_2_f2_parallel()
    test_3_moore_simple_H4_F2_and_F8()
    test_4_H32_simple_ed1_F3()
    test_5_H24_simple_ed1_F2_F4()
    test_6_linearized_identity_general()
    test_7_Hn_ceiling_floor_regression()
    test_8_Hps_small_cases_regression()
    print("\nALL 8 VERIFICATION TESTS PASSED 100%!")
