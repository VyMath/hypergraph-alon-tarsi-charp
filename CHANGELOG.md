# Changelog

Git history and `v1.0.0` are preserved unmodified. All corrections are recorded publicly via new commits and versioned releases.

## [2.1.0] - 2026-12-30
- Fixed `RESULTS.md` line 25 and three Lean docstrings to write exact ceiling `⌈(2^n - 1 - n)/n⌉ = ⌊(2^n - 2)/n⌋` (matching Lean's natural-number division `(2 ^ n - 2) / n`; e.g., `n = 4` gives `k = 3`, not `14/4 = 3.5`), and added regression Tests 7–8 in `scripts/verify_all.py`.
- Proved exact full-vertex-set density attainment `Hps_edgeDensity_eq_one` in Lean 4 (`|E(V)| = |V| = p^s > 0` alongside `EdgeDensityLe 1`).
- Ported all Lean files to Lean 4 `module` syntax and added Palomar-compatible `lean/Challenge.lean` (201 lines, Mathlib-only imports), `lean/Solution.lean`, `lean/comparator.json`, `lean/formalization.yaml` (`agent-reviewed`), `docs/THEOREM_EXPLAINER_EN.md`, and `.github/workflows/palomar-preflight.yml`.
- Updated `AUTHORS.md`, `formalization.yaml`, and `.zenodo.json` to transparently state that mathematical exploration, proof construction, formalization, and technical auditing were primarily performed by AI agents under human project organization and maintenance (`Haotian Wang`), with no human mathematician peer review.

## [Unreleased - local/palomar-audit-2026-12-30] - 2026-12-30
### Mathematical Statement & Regression Audit
- **Fixed `RESULTS.md` line 25 ceiling/floor misstatement:** Corrected $\lceil (2^n - 1 - n)/n \rceil = (2^n - 2)/n$ to exact edge density $\mathrm{ed}(H_n) = (2^n - 1 - n)/n$ and exact ceiling $\lceil \mathrm{ed}(H_n) \rceil = \lceil (2^n - 1 - n)/n \rceil = \lfloor (2^n - 2)/n \rfloor$ (Lean natural-number division `(2 ^ n - 2) / n`; e.g., at $n = 4$, $\lceil 11/4 \rceil = 3 = \lfloor 14/4 \rfloor \neq 14/4 = 3.5$). Clarified the corresponding three docstrings in `lean/MathProof/HypergraphAlonTarsi.lean`.
- **Proved explicit exact `ed(H_{p,s}) = 1` attainment theorem in Lean (`Hps_edgeDensity_eq_one`):** Combined the upper bound `EdgeDensityLe 1` with `0 < Fintype.card (Vps p s)` and `((Hps p s hs).edgesIn Finset.univ).card = Fintype.card (Vps p s)` so exact edge density $\mathrm{ed}(H_{p,s}) = 1$ (attained at $X = V$) is formally packaged alongside `EdgeDensityLe 1`.
- **Expanded `scripts/verify_all.py` (6 → 8 tests):** Fixed comment mismatch in Test 6 and added Test 7 ($H_n$ ceiling/floor regression for $n = 4,5,6,7$ exhaustive $\mathrm{ed}$ and $4 \le n \le 30$) and Test 8 ($H_{p,s}$ small-case simplicity and exact $\mathrm{ed}=1$ verification for $(p,s) \in \{(2,2),(2,3),(2,4),(3,2),(3,3),(5,2)\}$).

### Palomar Registry Adaptation & Multi-Kernel Verification
- Ported all Lean files (`lean/MathProof.lean`, `lean/MathProof/HypergraphAlonTarsi.lean`, `lean/Challenge.lean`, `lean/Solution.lean`) to Lean 4's `module` system (`check-lean-sources.py`: 0 violations; `lean --deps-json`: `isModule: true` on all files).
- Added self-contained Mathlib-only `lean/Challenge.lean` (201 lines, 11.4 KiB), matching `lean/Solution.lean` (98 lines), `lean/comparator.json` (4 headline theorems, no `external_kernels` key), and v0.4 `lean/formalization.yaml` (MIT license, validated arXiv/MSC2020 taxonomies, honest `original-proof` + prior-art provenance).
- Verified with `lake comparator` inside `bwrap` sandbox using Lean's default kernel, `nanoda_bin`, and `con-ron` (`judgement: "accepted"`, `con-ron: accepted 19495 declarations (--verified)`).
- Added 1-screen mathematical explainer `docs/THEOREM_EXPLAINER_EN.md` and refreshed `VERIFICATION.md`, `REPRODUCIBILITY.md`, `.github/workflows/verify.yml`, and `SHA256SUMS`.

## [2.0.1] - 2026-12-30
- Transferred repository from `Vvynot/hypergraph-alon-tarsi-charp` to `VyMath/hypergraph-alon-tarsi-charp` (GitHub permanently redirects the original URL; full commit and prior release history preserved unchanged).
- Added `.zenodo.json` (`upload_type: "software"`, MIT license, scope boundaries, provenance, and AI-role disclosure) and updated `CITATION.cff` / `README.md` / `REPRODUCIBILITY.md` to canonical `VyMath` URLs for permanent Zenodo DOI archival.
- Regenerated `SHA256SUMS`. No changes to Lean 4 proofs, C++ provers/verifiers, or mathematical theorems.

## [2.0.0] - 2026-12-29
### Scientific Corrections & Prior-Art Attribution
- **Acknowledged prior art** for the $(3,3)$ parallel-edge $\mathbb{F}_3$ witness $(x_1+x_2-x_3)^3$: The Omega Institute (`the-omega-institute/trureturing`, commit `4d3f9387`, **2026-10-17**), plus `lefttosolve2/open-math-agents` (2026-11-29), `lean4human` (2026-12-10), and `anthropics/crypto-notes` (2026-12-22). Revoked any priority claim on the parallel-edge $\mathbb{F}_3$ witness.
- **Corrected factual error on characteristic zero:** Removed the outdated v1.0.0 statement that characteristic zero remained open; cited the December 2026 characteristic-zero proofs (Davis 2026; Wu–Yang `arXiv:2612.29378`; Koutsoutis–Koutsoutis `arXiv:2612.32632`; `anthropics/crypto-notes` Lean Corollary 6.4, Dec 22, 2026).
- **Reframed headline around original simple-hypergraph results:** Elevated Theorem A (universal simple $\mathrm{ed}(H)=1$ unbounded family $H_{p,s}$ in every char $p \ge 2$) and Theorem B (Moore-determinant complete simple family $H_n$ & vertex-minimal $H_4$) as the repository's primary contributions.

### Formal Verification Upgrades (`lean/MathProof/HypergraphAlonTarsi.lean`, 2,075 → 3,090 lines)
- Added explicit closed conjecture predicates (`Conjecture4Over`, `SimpleConjecture4Over`, `Conjecture28Over`, `SimpleConjecture28Over`) and direct negations (`not_simpleConjecture4_charP`, `not_simpleConjecture28_charP`, `conjecture28_vacuous_F2`).
- Formally proved **true vertex-minimality over every field** (`no_simple_counterexample_cardV_le_three`: no simple counterexample on $|V| \le 3$ vertices in any characteristic) and multihypergraph minimality (`no_counterexample_small_V_or_E`: no counterexample with $|V| < 3$ or $|E| < 3$).
- Formally proved exact edge count and density bound for `H_n` for **all $n \ge 4$** (`theorem3_completeSimple_disproof_all_n`), concrete `GF(8)` instantiation (`theorem3_H4_GF8_fullyUnbalanced`), and purely algebraic char-3 disproof of `H_{3,2}` (`theorem2_H32_ZMod3_pm1`).
- Updated `scripts/verify_all.py` docstring from v1 numbering (Conj. 1 / 16) to EJC 2026 / v2 numbering (Conj. 4 / 28).
- Added standardized archival suite (`RESULTS.md`, `PRIOR_ART.md`, `VERIFICATION.md`, `REPRODUCIBILITY.md`, `AUTHORS.md`, `CHANGELOG.md`, `SHA256SUMS`, clean-room logs, GitHub Actions CI). Marked `paper/main.tex` as historical draft superseded by `RESULTS.md`.

## [1.0.0] - 2026-12-29 (Historical Initial Release)
- Commit: `e37f954cac0903f517551df9375421b6e0eb3a2b` (GitHub release published `2026-12-29T14:44:04Z`).
- Known errata in v1.0.0 (corrected in v2.0.0): omitted prior art for the $(3,3)$ parallel $\mathbb{F}_3$ example (`trureturing`, 2026-10-17); erroneously stated characteristic zero was still open; did not formalize minimality or general-$n$ density of $H_n$ in Lean; `scripts/RESULT.md` referenced 5 unbundled exploratory scripts.
