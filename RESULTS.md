# Mathematical Results Statement

## Problem
Let $H = (V, E)$ be a finite loop-free hypergraph ($|e| \ge 2$ for all $e \in E$), with edge density
$$\mathrm{ed}(H) = \max_{\emptyset \neq X \subseteq V} \frac{|E(X)|}{|X|},$$
where $E(X) = \{e \in E : e \subseteq X\}$. A *hypergraph polynomial* of $H$ over a field $\mathbb{F}$ is $p_H(x) = \prod_{e \in E} \sum_{v \in e} a_{e,v} x_v \in \mathbb{F}[x_v : v \in V]$ with $a_{e,v} \in \mathbb{F}^\times$; it is *fully unbalanced* if every edge $e \in E$ has two vertices with distinct coefficients. The Alon–Tarsi number $\mathrm{AT}(p_H)$ is $1 + \min\{\max_v \alpha_v : x^\alpha \in \mathrm{supp}(p_H)\}$.

Anholcer et al. (*Electron. J. Combin.* **33**(3) #P3.74, 2026; `arXiv:2501.00157v2`) posed:
- **Conjecture 4 (`\label{conj:1}`):** Over any field $\mathbb{F}$, $\mathrm{AT}(p_H) \le 2\lceil \mathrm{ed}(H) \rceil + 1$.
- **Conjecture 28 (`\label{conj:weak}`):** The same inequality when $p_H$ is fully unbalanced.

## Previous State of Knowledge
- **Parallel-edge $\mathbb{F}_3$ refutation (2026-10-17):** The Omega Institute (`the-omega-institute/trureturing`, commit `4d3f9387`, Oct 17, 2026) first refuted Conjectures 4 and 28 via the 3-parallel-edge multihypergraph $(x_1 + x_2 - x_3)^3$ over $\mathbb{F}_3$, explicitly noting that **simple-hypergraph** and **characteristic-zero** variants remained open. The same witness was reproduced in `lefttosolve2/open-math-agents` (Nov 29, 2026), `lean4human` (Dec 10, 2026), and `anthropics/crypto-notes` (Dec 22, 2026).
- **Characteristic zero proved (Dec 2026):** Conjecture 4 holds in characteristic zero (indeed $\mathrm{AT}(p_H) \le \lceil 2\,\mathrm{ed}(H)\rceil + 1$) via the resolution of Saxton's permanent conjecture (Davis, Dec 14/18, 2026; Wu–Yang, `arXiv:2612.29378`, Dec 17, 2026; Koutsoutis–Koutsoutis, `arXiv:2612.32632`, Dec 19, 2026; Lean 4 verified in `anthropics/crypto-notes`, Corollary 6.4, Dec 22, 2026).
- **Simple hypergraphs in positive characteristic:** No prior counterexamples were found across all searched channels (see [`PRIOR_ART.md`](PRIOR_ART.md)).

## Exact Theorems (All Formally Verified in `lean/MathProof/HypergraphAlonTarsi.lean`)
1. **Theorem A — Universal Simple $\mathrm{ed}(H) = 1$ Unbounded Family in Every Char $p > 0$ (`theorem2_universal_simple_disproof`, `theorem2_universal_simple_fullyUnbalanced`, `not_simpleConjecture4_charP`, `not_simpleConjecture28_charP`):**
   For every prime $p \ge 2$, every field $\mathbb{F}$ of characteristic $p$, and every integer $s \ge 2$, there exists a **simple** loop-free hypergraph $H_{p,s}$ on $p^s$ vertices with $p^s$ distinct edges and $\mathrm{ed}(H_{p,s}) = 1$ such that:
   - $\mathrm{AT}(p_{H_{p,s}}) \ge 1 + \lceil p^s / (s(p-1) + 1) \rceil \to \infty$ as $s \to \infty$;
   - whenever $|\mathbb{F}| \ge 3$ (equivalently, $\mathbb{F}$ has two distinct nonzero elements), $p_{H_{p,s}}$ can be chosen **fully unbalanced**;
   - consequently, `¬ SimpleConjecture4Over F` for every positive-characteristic field $\mathbb{F}$, and `¬ SimpleConjecture28Over F` whenever $|\mathbb{F}| \ge 3$ (while `Conjecture28Over (ZMod 2)` and `SimpleConjecture28Over (ZMod 2)` hold vacuously, proved in `conjecture28_vacuous_F2` and `simpleConjecture28_vacuous_F2`).
   - Additionally, `theorem2_H32_ZMod3_pm1` formally proves $\mathrm{AT}(p_{H_{3,2}}) > 3$ for the $9$-vertex $\pm 1$ simple fully unbalanced $\mathrm{ed}=1$ instance over $\mathbb{F}_3$ (exact value $\mathrm{AT} = 4$ verified in `scripts/verify_all.py`).
2. **Theorem B — Complete Simple Family $H_n$ in Char 2 & Provably Vertex-Minimal Simple Counterexample $H_4$ (`theorem3_completeSimple_disproof_all_n`, `theorem3_H4_GF8_fullyUnbalanced`, `no_simple_counterexample_cardV_le_three`):**
   - For every $n \ge 4$ and every characteristic-2 field $\mathbb{F}$, the complete simple hypergraph $H_n = ([n], \{e \subseteq [n] : |e| \ge 2\})$ with $p_{H_n}(x) = \prod_{|e|\ge 2} \sum_{i\in e} c_i x_i$ ($c_i \in \mathbb{F}^\times$) satisfies $|E| = 2^n - 1 - n$, $\mathrm{ed}(H_n) \le \lceil (2^n - 1 - n)/n \rceil = (2^n - 2)/n$, and $\mathrm{AT}(p_{H_n}) = 2^{n-1} > 2\lceil \mathrm{ed}(H_n)\rceil + 1$.
   - At $n = 4$, `theorem3_H4_GF8_fullyUnbalanced` gives a fully unbalanced simple counterexample over $\mathrm{GF}(8) = \texttt{GaloisField 2 3}$ with $|V| = 4$, $|E| = 11$, $\mathrm{ed}(H_4) = 11/4$, bound $= 7$, and $\mathrm{AT} = 8$.
   - `no_simple_counterexample_cardV_le_three` proves that for **every field $\mathbb{F}$ of arbitrary characteristic** and **every simple loop-free hypergraph $H$ with $|V| \le 3$**, $\mathrm{AT}(p_H) \le 2\lceil \mathrm{ed}(H)\rceil + 1$. Thus $|V| = 4$ is strictly vertex-minimal among all simple counterexamples.
3. **Proposition C — Background Parallel Frobenius Family & Multihypergraph Minimality (`theorem1_parallel_general`, `theorem1_parallel_fullyUnbalanced`, `theorem1_minimal_ZMod3`, `no_counterexample_small_V_or_E`):**
   For every char $p > 0$ and $p^r \ge 3$, $p^r$ parallel copies of $[p^r]$ give $\mathrm{ed} = 1$, $\mathrm{AT} = p^r + 1$; and `no_counterexample_small_V_or_E` proves no multihypergraph with $|V| < 3$ or $|E| < 3$ over any field violates Conjecture 4. *(The $(3,3)$ $\mathbb{F}_3$ instance is prior art of `trureturing`, 2026-10-17.)*

## Explicit Constructions
- **$H_{p,s}$:** Let $n = p^s - s(p-1) \ge 2$ and $V = \{x_1, \dots, x_n\} \sqcup \bigsqcup_{j=1}^s \{y_{j,1}, \dots, y_{j,p-1}\}$ ($|V| = p^s$). For each $u \in \mathbb{F}_p^s$, take $L_u(x, y) = \sum_{i=1}^n c_i x_i + \sum_{j=1}^s \sum_{a=1}^{p-1} (1 + u_j a) y_{j,a}$. Since $1 + u_j a = 0 \iff u_j \neq 0 \land a = -u_j^{-1}$, distinct $u \in \mathbb{F}_p^s$ yield distinct supports (so $H_{p,s}$ is simple), every edge contains $\{x_1, \dots, x_n\}$ (giving $\mathrm{ed}(H_{p,s}) = 1$), and $p_{H_{p,s}}$ is a linearized subspace polynomial whose monomials use at most $s(p-1) + 1$ variables of degree $p^s$.
- **$H_n$:** Complete simple hypergraph on $[n]$ over char 2; by the Moore determinant identity `moore_det_eq_prod_nonempty`, $p_{H_n}(x) = (\det(c_j^{2^{i-1}} x_j^{2^{i-1}})) / \prod_{j=1}^n c_j x_j$, every surviving monomial is a permutation of $(2^{n-1}-1, \dots, 1, 0)$, so $\mathrm{AT}(p_{H_n}) = 2^{n-1}$.

## Proof Mechanism & Formal Verification Scope
- **100% Lean 4 kernel-verified (`lean/MathProof/HypergraphAlonTarsi.lean`, 3,090 lines):** Theorems A, B, and Proposition C above (31 top-level theorems, `0 sorry`, `0 native_decide`, strictly `[propext, Classical.choice, Quot.sound]`).
- **Computational cross-check (`scripts/verify_all.py`):** Exact SymPy verification of 6 concrete finite instances ($H_{3,2}$ exact $\mathrm{AT}=4$, $H_{2,4}$ exact $\mathrm{AT}=5$, $H_4$ exact $\mathrm{AT}=8$, parallel examples, and linearized polynomial identities).

## Limitations
- Exact equality $\mathrm{AT}(p_{H_{3,2}}) = 4$ (vs. Lean's proved strict lower bound $\mathrm{AT} > 3$) is verified symbolically in `scripts/verify_all.py` rather than in Lean.
- For large prime characteristic $p$ relative to $|V|$ or $|E|$ (e.g., $p > |E|$), behavior depends on characteristic-vs-size thresholds (cf. Jafari–Moghaddamzadeh 2026); our constructions use $|V| = p^s \ge p^2$.
- `paper/main.tex` from v1.0.0 is archived solely as a historical draft with explicit errata markers; `RESULTS.md` and `lean/MathProof/HypergraphAlonTarsi.lean` are the authoritative definitions.

## References
1. M. Anholcer, B. Bosek, G. Gutowski, M. Lasoń, J. Przybyło, O. Serra, M. Tuczyński, L. Vena, and M. Zając, *Alon–Tarsi for hypergraphs*, Electron. J. Combin. **33**(3) (2026), #P3.74; doi:10.37236/15173; arXiv:2501.00157v2.
2. The Omega Institute (`trureturing`), commit `4d3f93874f81ae6061ee104d1a1b7982028948b9` (2026-10-17): https://github.com/the-omega-institute/trureturing/commit/4d3f93874f81ae6061ee104d1a1b7982028948b9.
3. C. Davis (2026-12-14/18), `1337isnot1337/solved-conjectures`; H. Wu and N. Yang, arXiv:2612.29378 (2026-12-17); A. Koutsoutis and J. Koutsoutis, arXiv:2612.32632 (2026-12-19); `anthropics/crypto-notes` (`notes/000214-list-1-2-3-conjecture`, Corollary 6.4, 2026-12-22).

## Date of Public Disclosure
- Initial public GitHub release (`v1.0.0`, commit `e37f954cac0903f517551df9375421b6e0eb3a2b`): **2026-12-29T14:44:04Z**.
- Revised archival release (`v2.0.0`, adding Lean minimality proofs, general-$n$ density, closed conjecture negations, prior-art attributions, and char-0 correction): **2026-12-29 UTC** (see [`CHANGELOG.md`](CHANGELOG.md)).
