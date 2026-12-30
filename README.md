# Simple Hypergraphs of Edge Density 1 with Unbounded Alon–Tarsi Number in Every Positive Characteristic

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25777468.svg)](https://doi.org/10.5281/zenodo.25777468)

This repository provides a **pure-kernel Lean 4 formal proof** (`lean/MathProof/HypergraphAlonTarsi.lean`, **3,115 lines**, plus Palomar-audited `lean/Challenge.lean` / `lean/Solution.lean`; `0 sorry` in proofs, `0 native_decide`, standard axioms only, independently verified by `lake comparator`, `nanoda_bin`, and `con-ron`) establishing that **Conjecture 4** and **Conjecture 28** of Anholcer et al. (*Alon–Tarsi for Hypergraphs*, *Electron. J. Combin.* **33**(3) #P3.74, 2026; `doi:10.37236/15173`; `arXiv:2501.00157v2`) fail **even for simple hypergraphs** in **every positive characteristic $p > 0$**, with unbounded gap at exact edge density $\mathrm{ed}(H) = 1$.

Combined with the December 2026 resolution of Conjecture 4 in characteristic zero via Saxton's permanent conjecture (Davis 2026; Wu–Yang `arXiv:2612.29378`; Koutsoutis–Koutsoutis `arXiv:2612.32632`; Lean-verified in `anthropics/crypto-notes`, Dec 22, 2026), these results establish a sharp **characteristic-zero vs. every-positive-characteristic dichotomy** even for simple hypergraphs of edge density $1$.

## Prior-Art Notice (Important Correction from v1.0.0)
- **Prior art for the $(3,3)$ parallel-edge $\mathbb{F}_3$ witness:** The parallel-edge multihypergraph counterexample $(x_1 + x_2 - x_3)^3 \in \mathbb{F}_3[x_1, x_2, x_3]$ refuting Conjectures 4 and 28 was **first published on 2026-10-17** by The Omega Institute (`the-omega-institute/trureturing`, commit [`4d3f9387`](https://github.com/the-omega-institute/trureturing/commit/4d3f93874f81ae6061ee104d1a1b7982028948b9)), and also appeared in `lefttosolve2/open-math-agents` (2026-11-29), `lean4human` (2026-12-10), and `anthropics/crypto-notes` (2026-12-22). `trureturing` explicitly left **simple-hypergraph variants** open. We make **no** first-discovery claim for the $(3,3)$ parallel-edge $\mathbb{F}_3$ example.
- **Characteristic zero is solved (not open):** v1.0.0 erroneously stated that characteristic zero remains open; this has been corrected across all current documents (see [`PRIOR_ART.md`](PRIOR_ART.md) and [`CHANGELOG.md`](CHANGELOG.md)).

## Main Original Contributions (All Formally Verified in Lean 4)
1. **Universal Simple, Exact $\mathrm{ed}(H) = 1$, Fully Unbalanced Family in Every Positive Characteristic (`unbounded_simple_ed1_charP`, `unbounded_simple_ed1_fullyUnbalanced_charP`, `Hps_edgeDensity_eq_one`, `theorem2_universal_simple_disproof`, `theorem2_universal_simple_fullyUnbalanced`, `not_simpleConjecture4_charP`, `not_simpleConjecture28_charP`):**
   For every prime $p \ge 2$, every field $\mathbb{F}$ of characteristic $p$, and every $s \ge 2$, we construct a **simple** hypergraph $H_{p,s}$ on $p^s$ vertices with $p^s$ distinct edges, exact edge density $\mathrm{ed}(H_{p,s}) = 1$ (both the upper bound `EdgeDensityLe 1` and exact attainment $|E(V)| = |V| = p^s > 0$ at $X = V$), fixed nonzero coefficients making $p_{H_{p,s}}$ fully unbalanced whenever $|\mathbb{F}| \ge 3$, and
   $$\mathrm{AT}(p_{H_{p,s}}) \ge 1 + \left\lceil \frac{p^s}{s(p-1) + 1} \right\rceil \xrightarrow{s \to \infty} \infty.$$
   In particular, Conjecture 4 fails for simple hypergraphs over every positive-characteristic field, and Conjecture 28 fails for simple hypergraphs over every positive-characteristic field with $|\mathbb{F}| \ge 3$ (while holding vacuously over $\mathbb{F}_2$, proved in `conjecture28_vacuous_F2`). The minimal $\pm 1$ simple $\mathrm{ed}=1$ instance $H_{3,2}$ ($|V|=|E|=9$) is also proved in Lean (`theorem2_H32_ZMod3_pm1`: $\mathrm{AT} > 3$).
2. **Vertex-Minimal Simple Counterexample & General-$n$ Complete Simple Family in Char 2 (`completeSimple_char2_disproof_all_n`, `theorem3_completeSimple_disproof_all_n`, `theorem3_H4_GF8_fullyUnbalanced`, `simple_alonTarsi_le_of_cardV_le_three`, `no_simple_counterexample_cardV_le_three`):**
   Using the Moore determinant, the complete simple hypergraph $H_n = ([n], \{e \subseteq [n] : |e| \ge 2\})$ over any characteristic-2 field satisfies $|E| = 2^n - 1 - n$, exact $\mathrm{ed}(H_n) = (2^n - 1 - n)/n$ with ceiling $\lceil \mathrm{ed}(H_n)\rceil = \lfloor (2^n - 2)/n \rfloor$, and $\mathrm{AT}(p_{H_n}) = 2^{n-1} > 2\lceil \mathrm{ed}(H_n)\rceil + 1$ for all $n \ge 4$. At $n = 4$ (over $\mathbb{F}_2$ and fully unbalanced over $\mathbb{F}_8 = \mathrm{GF}(2^3)$), $|V| = 4$ is **provably vertex-minimal among all simple counterexamples over every field of arbitrary characteristic** (`simple_alonTarsi_le_of_cardV_le_three` / `no_simple_counterexample_cardV_le_three`).
3. **Background / Comparison (Parallel Frobenius & Multihypergraph Minimality):**
   We also formalize the general char-$p$ parallel Frobenius family $(\sum c_i x_i)^{p^r}$ and prove true multihypergraph minimality `no_counterexample_small_V_or_E` (no counterexample exists with $|V| < 3$ or $|E| < 3$ over any field).

## Key Documents
- [`docs/THEOREM_EXPLAINER_EN.md`](docs/THEOREM_EXPLAINER_EN.md) — 1-screen mathematical explainer, concrete examples, proof mechanism, and boundary notes.
- [`RESULTS.md`](RESULTS.md) — Exact mathematical statements, Lean declarations, scope, and limitations.
- [`PRIOR_ART.md`](PRIOR_ART.md) — Detailed chronological prior-art audit and A–F originality classification.
- [`VERIFICATION.md`](VERIFICATION.md) — Clean-room Lean 4 build, Palomar Comparator (`nanoda_bin` + `con-ron`), and `#print axioms` record.
- [`REPRODUCIBILITY.md`](REPRODUCIBILITY.md) — Independent verification instructions.
- [`CHANGELOG.md`](CHANGELOG.md) — Full version history and errata.
- [`AUTHORS.md`](AUTHORS.md) — Authorship and AI-assistance disclosure.
- [`lean/Challenge.lean`](lean/Challenge.lean), [`lean/Solution.lean`](lean/Solution.lean), [`lean/comparator.json`](lean/comparator.json), [`lean/formalization.yaml`](lean/formalization.yaml) — Palomar-ready Challenge/Solution interface and v0.4 metadata.
- [`SHA256SUMS`](SHA256SUMS) — Cryptographic digests of all tracked files.

## Quick Verification
```bash
cd lean && lake exe cache get && lake build
cd ../scripts && python3 verify_all.py
```
