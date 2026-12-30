module

public import MathProof.HypergraphAlonTarsi

public section

/-!
# Proved Solution for Hypergraph Alon–Tarsi in Positive Characteristic

This module supplies the complete, axiom-clean proofs of the four headline theorems stated in
`Challenge.lean`, invoking the proof development in `MathProof.HypergraphAlonTarsi`.
-/

namespace HypergraphAlonTarsi

theorem unbounded_simple_ed1_charP
    (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] (B : ℕ) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq V)
      (H : Hypergraph V E) (a : HypergraphCoeffs H F),
      H.IsSimple ∧
      H.EdgeDensityLe 1 ∧
      0 < Fintype.card V ∧
      (H.edgesIn Finset.univ).card = Fintype.card V ∧
      AlonTarsiGt a.poly B ∧
      B < alonTarsiNumber a.poly := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  rcases exists_s_exceeding_bound p (max B 1) hp with ⟨s, hs, hlt⟩
  let a := HpsCoeffs p s hs (fun _ => (1 : F)) (fun _ => one_ne_zero)
  have hgt1 : AlonTarsiGt a.poly (max B 1) := theorem2_Hps_alonTarsiGt p s hs _ _ (max B 1) hlt
  have hgt : AlonTarsiGt a.poly B := hgt1.mono (le_max_left B 1)
  have hat : B < alonTarsiNumber a.poly := by
    have hlt1 := ((alonTarsiGt_iff_lt_alonTarsiNumber (le_max_right B 1)).mp hgt1).2
    exact lt_of_le_of_lt (le_max_left B 1) hlt1
  rcases Hps_edgeDensity_eq_one p s hs with ⟨hed, hpos, htight⟩
  exact ⟨Vps p s, Fin s → ZMod p, inferInstance, inferInstance, inferInstance,
    Hps p s hs, a, Hps_isSimple p s hs, hed, hpos, htight, hgt, hat⟩

theorem unbounded_simple_ed1_fullyUnbalanced_charP
    (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p]
    (hcard : ∃ c₁ c₂ : F, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ c₁ ≠ c₂) (B : ℕ) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq V)
      (H : Hypergraph V E) (a : HypergraphCoeffs H F),
      H.IsSimple ∧
      H.EdgeDensityLe 1 ∧
      0 < Fintype.card V ∧
      (H.edgesIn Finset.univ).card = Fintype.card V ∧
      a.IsFullyUnbalanced ∧
      AlonTarsiGt a.poly B ∧
      B < alonTarsiNumber a.poly := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  rcases hcard with ⟨c₁, c₂, hc₁, hc₂, hneq⟩
  rcases exists_s_exceeding_bound p (max B 1) hp with ⟨s, hs, hlt⟩
  let c : Fin (p ^ s - s * (p - 1)) → F := fun i => if i.val = 0 then c₁ else c₂
  have hc : ∀ i, c i ≠ 0 := by intro i; dsimp [c]; split_ifs <;> assumption
  let a := HpsCoeffs p s hs c hc
  have hgt1 : AlonTarsiGt a.poly (max B 1) := theorem2_Hps_alonTarsiGt p s hs c hc (max B 1) hlt
  have hgt : AlonTarsiGt a.poly B := hgt1.mono (le_max_left B 1)
  have hat : B < alonTarsiNumber a.poly := by
    have hlt1 := ((alonTarsiGt_iff_lt_alonTarsiNumber (le_max_right B 1)).mp hgt1).2
    exact lt_of_le_of_lt (le_max_left B 1) hlt1
  rcases Hps_edgeDensity_eq_one p s hs with ⟨hed, hpos, htight⟩
  exact ⟨Vps p s, Fin s → ZMod p, inferInstance, inferInstance, inferInstance,
    Hps p s hs, a, Hps_isSimple p s hs, hed, hpos, htight,
    HpsCoeffs_isFullyUnbalanced p s hs c hc (by simpa [c] using hneq), hgt, hat⟩

theorem completeSimple_char2_disproof_all_n
    (n : ℕ) (hn : 4 ≤ n) (F : Type*) [Field F] [CharP F 2]
    (c : Fin n → F) (hc : ∀ i, c i ≠ 0) :
    ∃ (E : Type) (_ : Fintype E) (H : Hypergraph (Fin n) E) (a : HypergraphCoeffs H F),
      let k := (2 ^ n - 2) / n
      H.IsSimple ∧
      (H.edgesIn Finset.univ).card = 2 ^ n - 1 - n ∧
      (∀ X : Finset (Fin n), n * (H.edgesIn X).card ≤ X.card * (2 ^ n - 1 - n)) ∧
      H.EdgeDensityLe k ∧
      2 * k + 1 < 2 ^ (n - 1) ∧
      AlonTarsiGt a.poly (2 * k + 1) ∧
      alonTarsiNumber a.poly = 2 ^ (n - 1) ∧
      (Function.Injective c → a.IsFullyUnbalanced) := by
  rcases theorem3_completeSimple_disproof_all_n n hn c hc with
    ⟨hsimp, hcard, hed, hlt, hgt, heq⟩
  exact ⟨{e : Finset (Fin n) // 2 ≤ e.card}, inferInstance,
    completeSimpleHypergraph n, completeSimpleCoeffs n c hc,
    hsimp, hcard, completeSimpleHypergraph_edgesIn_density_exact n,
    hed, hlt, hgt, heq, fun hinj => completeSimpleCoeffs_isFullyUnbalanced n c hc hinj⟩

theorem simple_alonTarsi_le_of_cardV_le_three
    {V E F : Type*} [Fintype V] [Fintype E] [DecidableEq V] [Field F]
    (H : Hypergraph V E) (a : HypergraphCoeffs H F) (k : ℕ)
    (hsimp : H.IsSimple) (hed : H.EdgeDensityLe k)
    (hV : Fintype.card V ≤ 3) :
    alonTarsiNumber a.poly ≤ 2 * k + 1 ∧ ¬ AlonTarsiGt a.poly (2 * k + 1) := by
  have hnot := no_simple_counterexample_cardV_le_three H a k hsimp hed hV
  refine ⟨?_, hnot⟩
  by_contra hlt
  push Not at hlt
  exact hnot ((alonTarsiGt_iff_lt_alonTarsiNumber (by omega)).mpr ⟨a.poly_ne_zero, hlt⟩)

end HypergraphAlonTarsi
