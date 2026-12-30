# Independent Verification Record

## Lean 4 Clean-Room & Palomar Comparator Verification (2026-12-30)
- **Toolchain:** `leanprover/lean4:v4.37.1` (Lake `5.0.0`)
- **Mathlib4 revision:** pinned in `lean/lake-manifest.json` (`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, matching `leanprover/lean4:v4.37.1`)
- **Lean `module` system & source audit (`check-lean-sources.py` + `lean --deps-json`):**
  - Every committed `.lean` file uses Lean 4's `module` header (`isModule: true`) and is strictly under 10,000 physical lines:
    - `lean/Challenge.lean`: 201 lines, 11,415 bytes (imports only `Init` and 5 `Mathlib.*` modules; zero project-specific imports in transitive closure).
    - `lean/Solution.lean`: 98 lines, 4,774 bytes.
    - `lean/MathProof.lean`: 3 lines, 52 bytes.
    - `lean/MathProof/HypergraphAlonTarsi.lean`: 3,115 lines, 151,409 bytes.
- **Clean-room build:** Rebuilt `Challenge`, `MathProof.HypergraphAlonTarsi`, `MathProof`, and `Solution` from scratch with zero precompiled project `.olean` files (`0` warnings in `MathProof` and `Solution`; only the 4 deliberate statement `sorry`s in `Challenge.lean`). Full log archived in [`verification/cleanroom_lean_build.log`](verification/cleanroom_lean_build.log).
- **Real `lake comparator` + multi-kernel check (Linux `bwrap` sandbox):**
  - Executed `lake comparator --config <runtime-config> --json` (mirroring Palomar's `verify-comparator.sh`, attaching bundled `nanoda_bin` and `con-ron` while keeping committed `lean/comparator.json` free of `external_kernels`):
    - `judgement`: **`"accepted"`** (`sandboxed: true`)
    - `resolve_dependencies`, `build_challenge`, `build_solution`, `export_challenge`, `export_solution`, `compare_statements`, `check_axioms`: all **`"success"`**
    - `Lean default`: **`"success"`**
    - `nanoda` (`nanoda_bin`): **`"success"`**
    - `con-ron`: **`"success"`** (`con-ron: accepted 19495 declarations (--verified)`)
- **Forbidden-token scan:** Zero occurrences of `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, or `implemented_by` in `lean/MathProof/HypergraphAlonTarsi.lean` and `lean/Solution.lean`.
- **Definition fidelity:** Audited word-for-word against Section 2 of `doi:10.37236/15173` (`arXiv:2501.00157v2`; *EJC* **33**(3) #P3.74, 2026) (`Hypergraph`, `IsSimple`, `EdgeDensityLe`, `Hps_edgeDensity_eq_one`, `HypergraphCoeffs`, `IsFullyUnbalanced`, `AlonTarsiGt`, `alonTarsiNumber`, `Conjecture4Over`, `SimpleConjecture4Over`, `Conjecture28Over`, `SimpleConjecture28Over`).

### `#print axioms` Summary (All Strictly Standard Axioms)
Every audited top-level theorem depends strictly on `[propext, Classical.choice, Quot.sound]`:
- Compared Palomar headline theorems (`Solution`):
  - `unbounded_simple_ed1_charP`, `unbounded_simple_ed1_fullyUnbalanced_charP`
  - `completeSimple_char2_disproof_all_n`, `simple_alonTarsi_le_of_cardV_le_three`
- Supporting & library theorems (`MathProof.HypergraphAlonTarsi`):
  - `Hps_edgeDensity_eq_one`
  - `not_simpleConjecture4_charP`, `not_simpleConjecture28_charP`, `not_simpleConjecture28_charP_of_card`
  - `conjecture28_vacuous_F2`, `simpleConjecture28_vacuous_F2`
  - `theorem2_universal_simple_disproof`, `theorem2_universal_simple_fullyUnbalanced`, `theorem2_H32_ZMod3_pm1`
  - `theorem3_completeSimple_disproof_all_n`, `theorem3_H4_GF8_fullyUnbalanced`
  - `no_simple_counterexample_cardV_le_three`, `no_counterexample_small_V_or_E`, `theorem1_minimal_ZMod3`

## Python Symbolic Cross-Check & Regression Suite
- Executed `scripts/verify_all.py` (log archived in [`verification/verify_all_py.log`](verification/verify_all_py.log)): **8/8 tests passed**, confirming exact $\mathrm{AT}(p_{H_{3,2}}) = 4$, $\mathrm{AT}(p_{H_{2,4}}) = 5$, $\mathrm{AT}(p_{H_4}) = 8$, linearized polynomial identities, $H_n$ ceiling/floor regression for $n = 4,5,6,7$ (exhaustive $\mathrm{ed}$) and $4 \le n \le 30$, and $H_{p,s}$ small-case simplicity and exact $\mathrm{ed}=1$ attainment for $(p,s) \in \{(2,2),(2,3),(2,4),(3,2),(3,3),(5,2)\}$.
