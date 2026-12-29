# Independent Verification Record

## Lean 4 Clean-Room Verification (v2.0.0)
- **Toolchain:** `leanprover/lean4:v4.37.1` (Lake `5.0.0`)
- **Mathlib4 revision:** pinned in `lean/lake-manifest.json` (`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`)
- **Clean-room build:** Rebuilt `MathProof.HypergraphAlonTarsi` from scratch in an isolated directory with zero precompiled `MathProof/*.olean` files. Full log archived in [`verification/cleanroom_lean_build.log`](verification/cleanroom_lean_build.log).
- **Forbidden-token scan:** Zero occurrences of `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, or `implemented_by` in `MathProof/HypergraphAlonTarsi.lean` (3,090 lines).
- **Definition fidelity:** Audited word-for-word against Section 2 of `arXiv:2501.00157v2` / *EJC* **33**(3) #P3.74 (2026) (`Hypergraph`, `IsSimple`, `EdgeDensityLe`, `HypergraphCoeffs`, `IsFullyUnbalanced`, `AlonTarsiGt`, `alonTarsiNumber`, `Conjecture4Over`, `SimpleConjecture4Over`, `Conjecture28Over`, `SimpleConjecture28Over`).

### `#print axioms` Summary (All Strictly Standard Axioms)
Every audited top-level theorem depends strictly on `[propext, Classical.choice, Quot.sound]`:
- `not_simpleConjecture4_charP`, `not_simpleConjecture28_charP`, `not_simpleConjecture28_charP_of_card`
- `conjecture28_vacuous_F2`, `simpleConjecture28_vacuous_F2`
- `theorem2_universal_simple_disproof`, `theorem2_universal_simple_fullyUnbalanced`, `theorem2_H32_ZMod3_pm1`
- `theorem3_completeSimple_disproof_all_n`, `theorem3_H4_GF8_fullyUnbalanced`
- `no_simple_counterexample_cardV_le_three`, `no_counterexample_small_V_or_E`, `theorem1_minimal_ZMod3`

## Python Symbolic Cross-Check
- Executed `scripts/verify_all.py` (log archived in [`verification/verify_all_py.log`](verification/verify_all_py.log)): 6/6 tests passed (confirming exact $\mathrm{AT}(p_{H_{3,2}}) = 4$, $\mathrm{AT}(p_{H_{2,4}}) = 5$, $\mathrm{AT}(p_{H_4}) = 8$, and linearized polynomial identities).
