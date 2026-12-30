module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

public section

/-!
# Disproof of the Hypergraph Alon–Tarsi Conjectures in Every Positive Characteristic

This file formally disproves **Conjecture 4** (`\label{conj:1}`) and **Conjecture 28**
(`\label{conj:weak}`, the weaker fully-unbalanced version) of
M. Anholcer, B. Bosek, G. Gutowski, M. Lasoń, J. Przybyło, O. Serra, M. Tuczyński, L. Vena,
and M. Zając, *"Alon–Tarsi for hypergraphs"*, *Electron. J. Combin.* **33**(3) (2026), #P3.74
(`doi:10.37236/15173`; `arXiv:2501.00157v2`), over every field of positive characteristic `p > 0`.

**Prior-art note:** The parallel-edge witness `(x₀ + x₁ - x₂)³` over `F₃` refuting Conjectures 4
and 28 was first published by The Omega Institute (`the-omega-institute/trureturing`, commit
`4d3f9387`, 2026-10-17), which explicitly left simple-hypergraph and characteristic-zero variants
open; Conjecture 4 in characteristic zero was proved in December 2026 (see `PRIOR_ART.md`).
The primary original contributions formalized here are the universal **simple** `ed(H) = 1`
unbounded family `H_{p,s}` (Theorem 2), the char-2 Moore-determinant complete simple family `H_n`
(Theorem 3), and the all-field vertex-minimality theorem (`|V| ≤ 3`).

* **Theorem 1** (`theorem1_parallel_general`, `theorem1_parallel_fullyUnbalanced`,
  `theorem1_minimal_ZMod3`): Parallel-edge family (background comparison extending the
  `trureturing` `(3,3)` witness) with `ed(H) = 1` and `AT(p_H) = p^r + 1 → ∞`
  over every field of characteristic `p > 0` (refuting Conjecture 4), and fully unbalanced
  whenever `|F| ≥ 3` (refuting Conjecture 28; note that Conjecture 28 is vacuous over `F₂`
  because `F₂ˣ = {1}`), including the strictly minimal multihypergraph counterexample
  `(x₀ + x₁ + 2x₂)³` over `ZMod 3` (`|V| = 3, |E| = 3`, fully unbalanced, `ed(H) = 1`, `AT = 4 > 3`).
* **Theorem 2** (`theorem2_Hps_monomial_bound`, `theorem2_Hps_alonTarsiGt`,
  `Hps_edgeDensity_eq_one`, `theorem2_universal_simple_disproof`,
  `theorem2_universal_simple_fullyUnbalanced`, `theorem2_Hps_s4_disproof`):
  Universal **simple** hypergraph family `H_{p,s}` with exact `ed(H_{p,s}) = 1`
  (`EdgeDensityLe 1` and `|E(V)| = |V| = p^s > 0`),
  `AT(p_{H_{p,s}}) ≥ 1 + ⌈p^s / (s*(p-1) + 1)⌉ → ∞` in every positive characteristic `p`
  (refuting Conjecture 4 for simple hypergraphs of edge density 1), and fully unbalanced
  whenever `|F| ≥ 3` (refuting Conjecture 28 for simple hypergraphs of edge density 1).
* **Theorem 3** (`moore_det_eq_prod_nonempty`, `theorem3_completeSimple_alonTarsiGt`,
  `theorem3_H4_ZMod2`, `theorem3_H4_fullyUnbalanced`): Complete simple hypergraph `H_n` in
  characteristic 2 via the Moore determinant identity, yielding `AT(p_{H_n}) = 2^(n-1)`, and
  in particular the vertex-minimal simple counterexample `H_4` (`|V| = 4, |E| = 11,
  ed(H_4) = 11/4 ≤ 3, AT(p_{H_4}) = 8 > 7 = 2⌈ed(H_4)⌉ + 1`), fully unbalanced over
  `GaloisField 2 3 = GF(8)` (`theorem3_H4_GF8_fullyUnbalanced`), and strictly violating
  Conjecture 4 for ALL `n ≥ 4` (`theorem3_completeSimple_disproof_all_n`).
* **Closed Conjectures & Direct Negations** (`Conjecture4Over`, `SimpleConjecture4Over`,
  `Conjecture28Over`, `SimpleConjecture28Over`, `not_simpleConjecture4_charP`,
  `not_conjecture4_charP`, `not_simpleConjecture28_charP`, `not_simpleConjecture28_charP_of_card`,
  `not_conjecture28_charP`, `not_isFullyUnbalanced_ZMod2`, `conjecture28_vacuous_F2`).
* **Universal Minimality Theorems** (arbitrary field, arbitrary characteristic):
  `no_counterexample_small_V_or_E` (no counterexample with `|V| < 3` or `|E| < 3`) and
  `no_simple_counterexample_cardV_le_three` (no simple counterexample with `|V| ≤ 3`).
* **Algebraic `H_{3,2}` Disproof** (`theorem2_H32_alonTarsiGt`, `theorem2_H32_ZMod3_pm1`):
  9 vertices, 9 distinct edges, `ed = 1`, `{+1, -1}` fully unbalanced over `ZMod 3`, `AT > 3`.
-/

namespace HypergraphAlonTarsi

open MvPolynomial

/-! ## Section 0: Exact Definitions (matching `arXiv:2501.00157`, Section 2) -/

/-- A finite (multi-)hypergraph on vertex type `V` with edges indexed by `E`,
where every edge has size at least 2 (no loops). -/
structure Hypergraph (V E : Type*) where
  edge : E → Finset V
  card_ge_two : ∀ e : E, 2 ≤ (edge e).card

/-- A hypergraph is *simple* if it has no repeated (parallel) edges. -/
@[expose] def Hypergraph.IsSimple {V E : Type*} (H : Hypergraph V E) : Prop :=
  Function.Injective H.edge

/-- The edges of `H` contained in a vertex subset `X ⊆ V`, counted with multiplicity. -/
@[expose] def Hypergraph.edgesIn {V E : Type*} [Fintype E] [DecidableEq V]
    (H : Hypergraph V E) (X : Finset V) : Finset E :=
  Finset.univ.filter (fun e => H.edge e ⊆ X)

/-- `ed(H) ≤ k` (equivalently `⌈ed(H)⌉ ≤ k`): for every nonempty `X ⊆ V`, `|E(X)| ≤ k * |X|`. -/
@[expose] def Hypergraph.EdgeDensityLe {V E : Type*} [Fintype E] [DecidableEq V]
    (H : Hypergraph V E) (k : ℕ) : Prop :=
  ∀ X : Finset V, X.Nonempty → (H.edgesIn X).card ≤ k * X.card

/-- A nonzero coefficient assignment `a_{e,v} ∈ Fˣ` (`v ∈ e`) defining a hypergraph polynomial. -/
structure HypergraphCoeffs {V E : Type*} (H : Hypergraph V E) (F : Type*) [Semiring F] where
  coeff : E → V → F
  coeff_ne_zero : ∀ e : E, ∀ v ∈ H.edge e, coeff e v ≠ 0

/-- The linear factor `∑_{v ∈ e} a_{e,v} x_v` for edge `e`. -/
@[expose] noncomputable def HypergraphCoeffs.linearForm {V E F : Type*} [CommRing F]
    {H : Hypergraph V E} (a : HypergraphCoeffs H F) (e : E) : MvPolynomial V F :=
  ∑ v ∈ H.edge e, C (a.coeff e v) * X v

/-- The hypergraph polynomial `p_H(x) = ∏_{e ∈ E} (∑_{v ∈ e} a_{e,v} x_v)`. -/
@[expose] noncomputable def HypergraphCoeffs.poly {V E F : Type*} [Fintype E] [CommRing F]
    {H : Hypergraph V E} (a : HypergraphCoeffs H F) : MvPolynomial V F :=
  ∏ e : E, a.linearForm e

/-- An edge `e` is *unbalanced* in `a` if not all its coefficients are equal
(Section 2, L158/L244 of `arXiv:2501.00157`). -/
@[expose] def HypergraphCoeffs.IsEdgeUnbalanced {V E F : Type*} [Semiring F]
    {H : Hypergraph V E} (a : HypergraphCoeffs H F) (e : E) : Prop :=
  ∃ u ∈ H.edge e, ∃ v ∈ H.edge e, a.coeff e u ≠ a.coeff e v

/-- A hypergraph polynomial is *fully unbalanced* if every edge is unbalanced. -/
@[expose] def HypergraphCoeffs.IsFullyUnbalanced {V E F : Type*} [Semiring F]
    {H : Hypergraph V E} (a : HypergraphCoeffs H F) : Prop :=
  ∀ e : E, a.IsEdgeUnbalanced e

/-- `AlonTarsiGt p B` asserts `p ≠ 0` and every nonzero monomial `m ∈ p.support` has some
variable `v` with exponent `m v ≥ B`, i.e., `AT(p) > B` (for homogeneous `p`). -/
@[expose] def AlonTarsiGt {V F : Type*} [CommRing F] (p : MvPolynomial V F) (B : ℕ) : Prop :=
  p ≠ 0 ∧ ∀ m ∈ p.support, ∃ v : V, B ≤ m v

/-- The Alon–Tarsi number `AT(p) = 1 + min_{m ∈ supp(p)} max_{v ∈ V} m(v)`
(for a nonzero homogeneous polynomial `p`, where `S(p) = p.support`). -/
@[expose] noncomputable def alonTarsiNumber {V F : Type*} [Fintype V] [CommRing F]
    (p : MvPolynomial V F) : ℕ :=
  if h : p.support.Nonempty then
    p.support.inf' h (fun m => Finset.univ.sup (fun v => m v)) + 1
  else 0

/-! ### Core helper lemmas -/

lemma zmod_ringHom_eq {p : ℕ} [NeZero p] {R : Type*} [Ring R]
    (f g : ZMod p →+* R) (a : ZMod p) : f a = g a := by
  rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast]

lemma finsupp_finset_sum_apply {α β ι : Type*} [AddCommMonoid β] (s : Finset ι)
    (f : ι → (α →₀ β)) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, add_apply, ih]

lemma mvPoly_coeff_X_single {V F : Type*} [CommSemiring F] (v w : V) [Decidable (w = v)] :
    (X w : MvPolynomial V F).coeff (Finsupp.single v 1) = if w = v then 1 else 0 := by
  classical
  change (MvPolynomial.monomial (Finsupp.single w 1) (1 : F)).coeff (Finsupp.single v 1) = _
  rw [MvPolynomial.coeff_monomial]
  by_cases hwv : w = v
  · subst hwv; simp
  · have hne : Finsupp.single v 1 ≠ Finsupp.single w 1 := by
      intro h
      have := congrArg (fun f : V →₀ ℕ => f w) h
      simp [Ne.symm hwv] at this
    simp [hwv, hne]

lemma mvPoly_finset_sum_coeff {V F ι : Type*} [CommSemiring F] (s : Finset ι)
    (f : ι → MvPolynomial V F) (m : V →₀ ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (AddMonoidAlgebra.coeff_add (f a) (∑ x ∈ s, f x) ▸ rfl :
      (f a + ∑ x ∈ s, f x).coeff m = (f a).coeff m + (∑ x ∈ s, f x).coeff m).trans
      (congrArg ((f a).coeff m + ·) ih)

lemma poly_finset_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  have h := map_sum (Polynomial.lcoeff R d) f s
  simpa only [Polynomial.lcoeff_apply] using h

lemma HypergraphCoeffs.linearForm_coeff_single {V E F : Type*} [CommRing F]
    {H : Hypergraph V E} (a : HypergraphCoeffs H F) (e : E) {v : V} (hv : v ∈ H.edge e) :
    (a.linearForm e).coeff (Finsupp.single v 1) = a.coeff e v := by
  classical
  unfold HypergraphCoeffs.linearForm
  rw [mvPoly_finset_sum_coeff]
  have hterm : ∀ w : V,
      (C (a.coeff e w) * (X w : MvPolynomial V F)).coeff (Finsupp.single v 1) =
        if w = v then a.coeff e w else 0 := by
    intro w
    rw [MvPolynomial.coeff_C_mul, mvPoly_coeff_X_single]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' (H.edge e) v (fun w => a.coeff e w)]
  simp [hv]

lemma HypergraphCoeffs.linearForm_ne_zero {V E F : Type*} [CommRing F]
    {H : Hypergraph V E} (a : HypergraphCoeffs H F) (e : E) :
    a.linearForm e ≠ 0 := by
  have hne : (H.edge e).Nonempty := Finset.card_pos.mp (by have := H.card_ge_two e; omega)
  rcases hne with ⟨v, hv⟩
  intro h0
  have hc := congrArg (fun p : MvPolynomial V F => p.coeff (Finsupp.single v 1)) h0
  rw [a.linearForm_coeff_single e hv] at hc
  simp only [AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply] at hc
  exact a.coeff_ne_zero e v hv hc

lemma HypergraphCoeffs.poly_ne_zero {V E F : Type*} [Fintype E] [CommRing F] [IsDomain F]
    {H : Hypergraph V E} (a : HypergraphCoeffs H F) :
    a.poly ≠ 0 := by
  unfold HypergraphCoeffs.poly
  exact Finset.prod_ne_zero_iff.mpr (fun e _ => a.linearForm_ne_zero e)

lemma HypergraphCoeffs.linearForm_isHomogeneous {V E F : Type*} [CommRing F]
    {H : Hypergraph V E} (a : HypergraphCoeffs H F) (e : E) :
    (a.linearForm e).IsHomogeneous 1 := by
  unfold HypergraphCoeffs.linearForm
  refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun v _ => ?_)
  have h1 : (C (a.coeff e v) : MvPolynomial V F).IsHomogeneous 0 := MvPolynomial.isHomogeneous_C _ _
  have h2 : (X v : MvPolynomial V F).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X _ _
  simpa using h1.mul h2

lemma HypergraphCoeffs.poly_isHomogeneous {V E F : Type*} [Fintype E] [CommRing F]
    {H : Hypergraph V E} (a : HypergraphCoeffs H F) :
    a.poly.IsHomogeneous (Fintype.card E) := by
  unfold HypergraphCoeffs.poly
  have h := MvPolynomial.IsHomogeneous.prod Finset.univ (fun e => a.linearForm e) (fun _ => 1)
    (fun e _ => a.linearForm_isHomogeneous e)
  simpa using h

lemma alonTarsiGt_iff_lt_alonTarsiNumber {V F : Type*} [Fintype V] [CommRing F]
    {p : MvPolynomial V F} {B : ℕ} (hB : 1 ≤ B) :
    AlonTarsiGt p B ↔ p ≠ 0 ∧ B < alonTarsiNumber p := by
  unfold AlonTarsiGt alonTarsiNumber
  constructor
  · rintro ⟨hp, hsup⟩
    have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
    refine ⟨hp, ?_⟩
    simp only [hne, ↓reduceDIte, Nat.lt_succ_iff, Finset.le_inf'_iff]
    intro m hm
    rcases hsup m hm with ⟨v, hv⟩
    exact le_trans hv (Finset.le_sup (f := fun v : V => m v) (Finset.mem_univ v))
  · rintro ⟨hp, hlt⟩
    have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
    simp only [hne, ↓reduceDIte, Nat.lt_succ_iff, Finset.le_inf'_iff] at hlt
    refine ⟨hp, fun m hm => ?_⟩
    have hle : B ≤ Finset.univ.sup (fun v : V => m v) := hlt m hm
    have hVne : (Finset.univ : Finset V).Nonempty := by
      by_contra hV
      rw [Finset.not_nonempty_iff_eq_empty] at hV
      rw [hV, Finset.sup_empty, Nat.bot_eq_zero] at hle
      omega
    rcases Finset.exists_mem_eq_sup Finset.univ hVne (fun v : V => m v) with ⟨v, _, hv⟩
    exact ⟨v, hv ▸ hle⟩

lemma sum_pow_char_pow {R ι : Type*} [CommSemiring R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (k : ℕ) (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ (p ^ k) = ∑ i ∈ s, (f i) ^ (p ^ k) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [zero_pow (pow_ne_zero k (Fact.out : p.Prime).ne_zero)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_char_pow, ih, Finset.sum_insert ha]

lemma zmod_pow_prime_pow (p : ℕ) [Fact p.Prime] (k : ℕ) (a : ZMod p) :
    a ^ (p ^ k) = a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, ZMod.pow_card]

lemma castHom_pow_prime_pow {R : Type*} [Ring R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (k : ℕ) (a : ZMod p) :
    (ZMod.castHom (dvd_refl p) R a) ^ (p ^ k) = ZMod.castHom (dvd_refl p) R a := by
  rw [← map_pow, zmod_pow_prime_pow]

/-! ## Section 1: Theorem 1 (Parallel Edges in Every Positive Characteristic & Minimal `ZMod 3`) -/

/-- The parallel-edge hypergraph on `Fin n` consisting of `n` copies of the full edge `Finset.univ`. -/
@[expose] def parallelHypergraph (n : ℕ) (hn : 2 ≤ n) : Hypergraph (Fin n) (Fin n) where
  edge _ := Finset.univ
  card_ge_two _ := by simpa using hn

theorem parallelHypergraph_edgeDensityLe (n : ℕ) (hn : 2 ≤ n) :
    (parallelHypergraph n hn).EdgeDensityLe 1 := by
  intro X _
  unfold Hypergraph.edgesIn parallelHypergraph
  by_cases hX : X = Finset.univ
  · subst hX
    simp
  · have hsub : ¬ (Finset.univ ⊆ X) := by
      intro h
      exact hX (Finset.Subset.antisymm (Finset.subset_univ X) h)
    have hemp : (Finset.univ.filter (fun _ : Fin n => Finset.univ ⊆ X)) = ∅ := by
      ext e; simp [hsub]
    rw [hemp]
    simp

theorem parallelHypergraph_edgeDensity_tight (n : ℕ) (hn : 2 ≤ n) :
    ((parallelHypergraph n hn).edgesIn Finset.univ).card = Fintype.card (Fin n) := by
  unfold Hypergraph.edgesIn parallelHypergraph
  simp

/-- Uniform coefficient assignment `c : Fin n → F` on all `n` parallel copies. -/
@[expose] def parallelCoeffs {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Semiring F]
    (c : Fin n → F) (hc : ∀ i, c i ≠ 0) :
    HypergraphCoeffs (parallelHypergraph n hn) F where
  coeff _ v := c v
  coeff_ne_zero _ v _ := hc v

lemma parallelCoeffs_poly_eq {n : ℕ} (hn : 2 ≤ n) {F : Type*} [CommRing F]
    (c : Fin n → F) (hc : ∀ i, c i ≠ 0) :
    (parallelCoeffs hn c hc).poly = (∑ v : Fin n, C (c v) * X v) ^ n := by
  unfold HypergraphCoeffs.poly HypergraphCoeffs.linearForm parallelCoeffs parallelHypergraph
  simp

/-- **Theorem 1 (General positive characteristic, unbounded gap — refuting Conjecture 4):**
For every prime `p`, field `F` of characteristic `p`, and `r` with `p^r ≥ 2`, the hypergraph of
`n = p^r` parallel copies of `Fin n` has `ed(H) = 1` and `AT(p_H) = p^r + 1`. -/
theorem theorem1_parallel_general
    (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [CharP F p]
    (r : ℕ) (hr : 2 ≤ p ^ r) (c : Fin (p ^ r) → F) (hc : ∀ i, c i ≠ 0) :
    let H := parallelHypergraph (p ^ r) hr
    let a := parallelCoeffs hr c hc
    H.EdgeDensityLe 1 ∧
      AlonTarsiGt a.poly (p ^ r) ∧
      alonTarsiNumber a.poly = p ^ r + 1 := by
  intro H a
  have hpoly : a.poly =
      ∑ v : Fin (p ^ r), MvPolynomial.monomial (Finsupp.single v (p ^ r)) (c v ^ (p ^ r)) := by
    rw [parallelCoeffs_poly_eq, sum_pow_char_pow p r]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [mul_pow, ← map_pow, MvPolynomial.C_mul_X_pow_eq_monomial]
  have hmem : ∀ m ∈ a.poly.support, ∃ v : Fin (p ^ r), m = Finsupp.single v (p ^ r) := by
    intro m hm
    rw [hpoly] at hm
    have hsub := MvPolynomial.support_sum hm
    rw [Finset.mem_biUnion] at hsub
    rcases hsub with ⟨v, _, hv⟩
    have hv' := MvPolynomial.support_monomial_subset hv
    rw [Finset.mem_singleton] at hv'
    exact ⟨v, hv'⟩
  have hATgt : AlonTarsiGt a.poly (p ^ r) := by
    refine ⟨a.poly_ne_zero, fun m hm => ?_⟩
    rcases hmem m hm with ⟨v, rfl⟩
    exact ⟨v, by simp⟩
  have hATeq : alonTarsiNumber a.poly = p ^ r + 1 := by
    have hne : a.poly.support.Nonempty := MvPolynomial.support_nonempty.mpr a.poly_ne_zero
    unfold alonTarsiNumber
    simp only [hne, ↓reduceDIte]
    have hinf : a.poly.support.inf' hne (fun m => Finset.univ.sup (fun v => m v)) = p ^ r := by
      apply le_antisymm
      · rcases hne with ⟨m₀, hm₀⟩
        refine le_trans (Finset.inf'_le _ hm₀) ?_
        rcases hmem m₀ hm₀ with ⟨v₀, rfl⟩
        rw [Finset.sup_le_iff]
        intro w _
        by_cases hw : w = v₀
        · subst hw; simp
        · simp [hw]
      · rw [Finset.le_inf'_iff]
        intro m hm
        rcases hmem m hm with ⟨v, rfl⟩
        have hv : p ^ r ≤ (Finsupp.single v (p ^ r)) v := by simp
        exact le_trans hv (Finset.le_sup (f := fun w => (Finsupp.single v (p ^ r)) w) (Finset.mem_univ v))
    rw [hinf]
  exact ⟨parallelHypergraph_edgeDensityLe (p ^ r) hr, hATgt, hATeq⟩

/-- **Theorem 1 (Fully unbalanced corollary for `|F| ≥ 3`, refuting Conjecture 28):**
Whenever `F` has two distinct nonzero elements and `p^r ≥ 3`, there is a fully unbalanced
hypergraph polynomial with `ed(H) = 1` and `AT(p_H) = p^r + 1 > 3`. -/
theorem theorem1_parallel_fullyUnbalanced
    (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [CharP F p]
    (r : ℕ) (hr : 3 ≤ p ^ r)
    (c₁ c₂ : F) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hneq : c₁ ≠ c₂) :
    ∃ a : HypergraphCoeffs (parallelHypergraph (p ^ r) (by omega)) F,
      (parallelHypergraph (p ^ r) (by omega)).EdgeDensityLe 1 ∧
      a.IsFullyUnbalanced ∧
      AlonTarsiGt a.poly (p ^ r) ∧
      3 < alonTarsiNumber a.poly ∧
      alonTarsiNumber a.poly = p ^ r + 1 := by
  let c : Fin (p ^ r) → F := fun i => if i.val = 0 then c₁ else c₂
  have hc : ∀ i, c i ≠ 0 := by
    intro i; dsimp [c]; split_ifs <;> assumption
  let a := parallelCoeffs (by omega : 2 ≤ p ^ r) c hc
  rcases theorem1_parallel_general p r (by omega) c hc with ⟨hed, hgt, heq⟩
  refine ⟨a, hed, ?_, hgt, by dsimp [a]; omega, heq⟩
  intro e
  refine ⟨⟨0, by omega⟩, Finset.mem_univ _, ⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
  simpa [a, parallelCoeffs, c] using hneq

/-- **Theorem 1 (Strictly minimal counterexample over `ZMod 3`):**
`p(x₀, x₁, x₂) = (x₀ + x₁ + 2x₂)³ ∈ (ZMod 3)[x₀, x₁, x₂]` has `|V| = 3, |E| = 3, ed(H) = 1`,
is fully unbalanced, and has `AT(p) = 4 > 3`. -/
theorem theorem1_minimal_ZMod3 :
    let H := parallelHypergraph 3 (by decide)
    let c : Fin 3 → ZMod 3 := ![1, 1, 2]
    let hc : ∀ i : Fin 3, c i ≠ 0 := by intro i; fin_cases i <;> decide
    let a := parallelCoeffs (by decide : 2 ≤ 3) c hc
    H.EdgeDensityLe 1 ∧
      a.IsFullyUnbalanced ∧
      a.poly = (X 0 + X 1 + C (2 : ZMod 3) * X 2) ^ 3 ∧
      AlonTarsiGt a.poly 3 ∧
      alonTarsiNumber a.poly = 4 := by
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  intro H c hc a
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rcases theorem1_parallel_general 3 1 (by decide) c hc with ⟨hed, hgt, heq⟩
  have hunbal : a.IsFullyUnbalanced := by
    intro e
    exact ⟨0, Finset.mem_univ _, 2, Finset.mem_univ _, h12⟩
  have hpoly : a.poly = (X 0 + X 1 + C (2 : ZMod 3) * X 2) ^ 3 := by
    rw [parallelCoeffs_poly_eq, Fin.sum_univ_three]
    simp [c, add_assoc]
  exact ⟨hed, hunbal, hpoly, hgt, heq⟩

/-! ## Section 2: Linearized Subspace Polynomial Identity & Theorem 2 (`H_{p,s}`) -/

/-- Univariate identity in `(ZMod p)[X]`: `∏_{a ∈ F_p} (X - a) = X^p - X`. -/
lemma prod_X_sub_C_zmod (p : ℕ) [Fact p.Prime] :
    ∏ a : ZMod p, (Polynomial.X - Polynomial.C a) =
      Polynomial.X ^ p - Polynomial.X := by
  have hp : p.Prime := Fact.out
  set q : Polynomial (ZMod p) := Polynomial.X ^ p - Polynomial.X
  have hdeg1 : (Polynomial.X : Polynomial (ZMod p)).degree < (Polynomial.X ^ p : Polynomial (ZMod p)).degree := by
    rw [Polynomial.degree_X, Polynomial.degree_X_pow]
    exact_mod_cast hp.one_lt
  have hmonic : q.Monic := (Polynomial.monic_X_pow p).sub_of_left hdeg1
  have hnatdeg : q.natDegree = p := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow p
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      exact hp.one_lt
  have hne : q ≠ 0 := hmonic.ne_zero
  have hsub : (Finset.univ : Finset (ZMod p)).val ≤ q.roots := by
    rw [Multiset.le_iff_count]
    intro a
    have hcnt : Multiset.count a (Finset.univ : Finset (ZMod p)).val = 1 := by
      rw [Multiset.count_eq_one_of_mem (Finset.univ.nodup) (Finset.mem_univ a)]
    rw [hcnt]
    have hmem : a ∈ q.roots := by
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      simp [q, ZMod.pow_card]
    exact Multiset.one_le_count_iff_mem.mpr hmem
  have hcard_le : p ≤ q.roots.card := by
    have := Multiset.card_le_card hsub
    simpa [ZMod.card] using this
  have hcard_ge : q.roots.card ≤ p :=
    calc q.roots.card ≤ q.natDegree := Polynomial.card_roots' q
      _ = p := hnatdeg
  have hcard_eq : q.roots.card = p := le_antisymm hcard_ge hcard_le
  have hroots_eq : q.roots = (Finset.univ : Finset (ZMod p)).val :=
    (Multiset.eq_of_le_of_card_le hsub (by simpa [ZMod.card] using hcard_ge)).symm
  have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic
    (hcard_eq.trans hnatdeg.symm)
  rw [hroots_eq] at hprod
  exact hprod

/-- Univariate identity with plus sign: `∏_{a ∈ F_p} (X + a) = X^p - X`. -/
lemma prod_X_add_C_zmod (p : ℕ) [Fact p.Prime] :
    ∏ a : ZMod p, (Polynomial.X + Polynomial.C a) =
      Polynomial.X ^ p - Polynomial.X := by
  have h := prod_X_sub_C_zmod p
  have hcomp :
      ∏ a : ZMod p, (Polynomial.X + Polynomial.C a) =
        ∏ a : ZMod p, (Polynomial.X - Polynomial.C a) := by
    refine Fintype.prod_equiv (Equiv.neg (ZMod p)) _ _ (fun a => ?_)
    simp [sub_eq_add_neg]
  rw [hcomp, h]

/-- Universal homogenized identity over ANY commutative ring `R` of prime characteristic `p`:
`∏_{a ∈ F_p} (U + a * V) = U^p - U * V^(p - 1)`. -/
lemma prod_add_zmod_mul {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (U V : R) :
    ∏ a : ZMod p, (U + ZMod.castHom (dvd_refl p) R a * V) = U ^ p - U * V ^ (p - 1) := by
  have hp : p.Prime := Fact.out
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  let A := MvPolynomial (Fin 2) (ZMod p)
  let K := FractionRing A
  have hinj : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  have hA : (∏ a : ZMod p, ((X 0 : A) + C a * X 1)) = (X 0 : A) ^ p - (X 0 : A) * (X 1 : A) ^ (p - 1) := by
    apply hinj
    rw [map_prod, map_sub, map_pow, map_mul, map_pow]
    set u : K := algebraMap A K (X 0)
    set v : K := algebraMap A K (X 1)
    have hv : v ≠ 0 := by
      intro h0
      have : (X 1 : A) = 0 := hinj (by simpa [v] using h0)
      exact MvPolynomial.X_ne_zero 1 this
    have hphi : ∀ a : ZMod p, algebraMap A K (C a) = ZMod.castHom (dvd_refl p) K a :=
      fun a => zmod_ringHom_eq ((algebraMap A K).comp C) (ZMod.castHom (dvd_refl p) K) a
    have hfact :
        (∏ a : ZMod p, algebraMap A K ((X 0 : A) + C a * X 1)) =
          v ^ p * ∏ a : ZMod p, (u / v + ZMod.castHom (dvd_refl p) K a) := by
      have hrew : ∀ a : ZMod p,
          algebraMap A K ((X 0 : A) + C a * X 1) =
            v * (u / v + ZMod.castHom (dvd_refl p) K a) := by
        intro a
        rw [map_add, map_mul, hphi]
        field_simp [hv]
        ring
      simp_rw [hrew, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ZMod.card]
    rw [hfact]
    have heval := congrArg (Polynomial.eval₂RingHom (ZMod.castHom (dvd_refl p) K) (u / v))
      (prod_X_add_C_zmod p)
    simp only [map_prod, map_add, map_sub, map_pow, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, Polynomial.eval₂_C] at heval
    rw [heval]
    have hvp : v ^ p = v ^ (p - 1) * v := by
      rw [← pow_succ, hp1]
    rw [div_pow, mul_sub, mul_div_cancel₀ _ (pow_ne_zero p hv)]
    congr 1
    rw [hvp, mul_assoc, mul_div_cancel₀ _ hv, mul_comm]
  have hspec := congrArg (MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl p) R) ![U, V]) hA
  simp only [map_prod, map_sub, map_pow, map_mul, map_add, MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_C, Matrix.cons_val_zero, Matrix.cons_val_one] at hspec
  exact hspec

/-- A polynomial in `MvPolynomial (α ⊕ β) F` depends only on the right (`β`) variables. -/
@[expose] def IsRightOnly {α β F : Type*} [CommRing F] (q : MvPolynomial (α ⊕ β) F) : Prop :=
  ∀ m ∈ q.support, ∀ i : α, m (Sum.inl i) = 0

lemma isRightOnly_zero {α β F : Type*} [CommRing F] :
    IsRightOnly (0 : MvPolynomial (α ⊕ β) F) := by
  intro m hm; simp at hm

lemma isRightOnly_C {α β F : Type*} [CommRing F] (c : F) :
    IsRightOnly (C c : MvPolynomial (α ⊕ β) F) := by
  intro m hm i
  rw [MvPolynomial.C_apply] at hm
  have hm0 := MvPolynomial.support_monomial_subset hm
  rw [Finset.mem_singleton] at hm0
  subst hm0; simp

lemma isRightOnly_one {α β F : Type*} [CommRing F] :
    IsRightOnly (1 : MvPolynomial (α ⊕ β) F) := by
  simpa using (isRightOnly_C (α := α) (β := β) (1 : F))

lemma isRightOnly_X_inr {α β F : Type*} [CommRing F] (b : β) :
    IsRightOnly (X (Sum.inr b) : MvPolynomial (α ⊕ β) F) := by
  intro m hm i
  change m ∈ (MvPolynomial.monomial (Finsupp.single (Sum.inr b) 1) (1 : F)).support at hm
  have hm0 := MvPolynomial.support_monomial_subset hm
  rw [Finset.mem_singleton] at hm0
  subst hm0; simp

lemma IsRightOnly.add {α β F : Type*} [CommRing F] {q₁ q₂ : MvPolynomial (α ⊕ β) F}
    (h₁ : IsRightOnly q₁) (h₂ : IsRightOnly q₂) : IsRightOnly (q₁ + q₂) := by
  classical
  intro m hm i
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact h₁ m h i
  · exact h₂ m h i

lemma IsRightOnly.neg {α β F : Type*} [CommRing F] {q : MvPolynomial (α ⊕ β) F}
    (h : IsRightOnly q) : IsRightOnly (-q) := by
  intro m hm i
  rw [MvPolynomial.support_neg] at hm
  exact h m hm i

lemma IsRightOnly.sub {α β F : Type*} [CommRing F] {q₁ q₂ : MvPolynomial (α ⊕ β) F}
    (h₁ : IsRightOnly q₁) (h₂ : IsRightOnly q₂) : IsRightOnly (q₁ - q₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

lemma IsRightOnly.mul {α β F : Type*} [CommRing F] {q₁ q₂ : MvPolynomial (α ⊕ β) F}
    (h₁ : IsRightOnly q₁) (h₂ : IsRightOnly q₂) : IsRightOnly (q₁ * q₂) := by
  classical
  intro m hm i
  have hmem := MvPolynomial.support_mul q₁ q₂ hm
  rw [Finset.mem_add] at hmem
  rcases hmem with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  simp [h₁ m₁ hm₁ i, h₂ m₂ hm₂ i]

lemma IsRightOnly.pow {α β F : Type*} [CommRing F] {q : MvPolynomial (α ⊕ β) F}
    (h : IsRightOnly q) (k : ℕ) : IsRightOnly (q ^ k) := by
  induction k with
  | zero => simpa using isRightOnly_one
  | succ k ih => rw [pow_succ]; exact ih.mul h

lemma isRightOnly_sum {α β F ι : Type*} [CommRing F] (s : Finset ι)
    (f : ι → MvPolynomial (α ⊕ β) F) (hf : ∀ j ∈ s, IsRightOnly (f j)) :
    IsRightOnly (∑ j ∈ s, f j) := by
  classical
  intro m hm i
  have hmem := MvPolynomial.support_sum hm
  rw [Finset.mem_biUnion] at hmem
  rcases hmem with ⟨j, hj, hmj⟩
  exact hf j hj m hmj i

/-- **Linearized Subspace Polynomial Lemma (Step 3 of Theorem 2):**
For any prime `p`, field `F` of characteristic `p`, and homogeneous degree-1 right-only
polynomials `Y : Fin t → MvPolynomial (α ⊕ β) F`, the subspace product decomposes as
`∏_{u ∈ F_p^t} (T + ∑_j u_j Y_j) = ∑_{k=0}^t D_k * T^(p^k)`,
where each `D_k` is right-only and homogeneous of degree `p^t - p^k`. -/
lemma linearized_subspace_decomp
    (p : ℕ) [Fact p.Prime] {α β F : Type*} [Field F] [CharP F p] :
    ∀ (t : ℕ) (Y : Fin t → MvPolynomial (α ⊕ β) F),
      (∀ j : Fin t, IsRightOnly (Y j) ∧ (Y j).IsHomogeneous 1) →
      ∃ D : ℕ → MvPolynomial (α ⊕ β) F,
        (∀ k ≤ t, IsRightOnly (D k)) ∧
        (∀ k ≤ t, (D k).IsHomogeneous (p ^ t - p ^ k)) ∧
        ∀ T : MvPolynomial (α ⊕ β) F,
          (∏ u : Fin t → ZMod p,
            (T + ∑ j : Fin t, C (ZMod.castHom (dvd_refl p) F (u j)) * Y j)) =
            ∑ k ∈ Finset.range (t + 1), D k * T ^ (p ^ k) := by
  have hp : p.Prime := Fact.out
  intro t
  induction t with
  | zero =>
    intro Y _
    refine ⟨fun k => if k = 0 then 1 else 0, ?_, ?_, ?_⟩
    · intro k _; dsimp only; split_ifs
      · exact isRightOnly_one
      · exact isRightOnly_zero
    · intro k hk
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      simpa using MvPolynomial.isHomogeneous_one (α ⊕ β) F
    · intro T
      simp
  | succ t ih =>
    intro Y hY
    let Y' : Fin t → MvPolynomial (α ⊕ β) F := fun j => Y j.succ
    have hY' : ∀ j : Fin t, IsRightOnly (Y' j) ∧ (Y' j).IsHomogeneous 1 :=
      fun j => hY j.succ
    rcases ih Y' hY' with ⟨D', hD'R, hD'H, hD'eq⟩
    let F' : MvPolynomial (α ⊕ β) F → MvPolynomial (α ⊕ β) F :=
      fun T => ∑ k ∈ Finset.range (t + 1), D' k * T ^ (p ^ k)
    let A : MvPolynomial (α ⊕ β) F := (F' (Y 0)) ^ (p - 1)
    have hFY0_R : IsRightOnly (F' (Y 0)) := by
      refine isRightOnly_sum _ _ (fun k hk => ?_)
      have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact (hD'R k hkt).mul ((hY 0).1.pow (p ^ k))
    have hFY0_H : (F' (Y 0)).IsHomogeneous (p ^ t) := by
      refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun k hk => ?_)
      have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hle : p ^ k ≤ p ^ t := Nat.pow_le_pow_right hp.pos hkt
      have h1 : (D' k).IsHomogeneous (p ^ t - p ^ k) := hD'H k hkt
      have h2 : ((Y 0) ^ (p ^ k)).IsHomogeneous (p ^ k) := by
        simpa using (hY 0).2.pow (p ^ k)
      have h3 := h1.mul h2
      rwa [Nat.sub_add_cancel hle] at h3
    have hA_R : IsRightOnly A := hFY0_R.pow (p - 1)
    have hA_H : A.IsHomogeneous ((p - 1) * p ^ t) := by
      simpa [mul_comm] using hFY0_H.pow (p - 1)
    let D : ℕ → MvPolynomial (α ⊕ β) F := fun k =>
      match k with
      | 0 => -(A * D' 0)
      | k + 1 =>
        (if k ≤ t then (D' k) ^ p else 0) -
        (if k + 1 ≤ t then A * D' (k + 1) else 0)
    refine ⟨D, ?_, ?_, ?_⟩
    · intro k hk
      cases k with
      | zero =>
        exact (hA_R.mul (hD'R 0 (Nat.zero_le t))).neg
      | succ k =>
        dsimp [D]
        apply IsRightOnly.sub
        · split_ifs with hkt
          · exact (hD'R k hkt).pow p
          · exact isRightOnly_zero
        · split_ifs with hk1t
          · exact hA_R.mul (hD'R (k + 1) hk1t)
          · exact isRightOnly_zero
    · intro k hk
      cases k with
      | zero =>
        dsimp [D]
        have h1 : (A * D' 0).IsHomogeneous ((p - 1) * p ^ t + (p ^ t - p ^ 0)) :=
          hA_H.mul (hD'H 0 (Nat.zero_le t))
        have hdeg : (p - 1) * p ^ t + (p ^ t - p ^ 0) = p ^ (t + 1) - p ^ 0 := by
          have hp1 : 1 ≤ p := hp.pos
          have hpt : 1 ≤ p ^ t := Nat.one_le_pow t p hp.pos
          have hmul : (p - 1) * p ^ t + p ^ t = p ^ (t + 1) := by
            rw [pow_succ', ← Nat.add_one_mul, Nat.sub_add_cancel hp1]
          simp only [pow_zero]
          omega
        rw [hdeg] at h1
        exact h1.neg
      | succ k =>
        dsimp [D]
        have hkt : k ≤ t := Nat.succ_le_succ_iff.mp hk
        simp only [hkt, ↓reduceIte]
        have hleft : ((D' k) ^ p).IsHomogeneous (p ^ (t + 1) - p ^ (k + 1)) := by
          have h1 := (hD'H k hkt).pow p
          have hdeg : (p ^ t - p ^ k) * p = p ^ (t + 1) - p ^ (k + 1) := by
            rw [Nat.sub_mul, ← pow_succ, ← pow_succ]
          rwa [hdeg] at h1
        split_ifs with hk1t
        · have hright : (A * D' (k + 1)).IsHomogeneous (p ^ (t + 1) - p ^ (k + 1)) := by
            have h1 := hA_H.mul (hD'H (k + 1) hk1t)
            have hdeg : (p - 1) * p ^ t + (p ^ t - p ^ (k + 1)) = p ^ (t + 1) - p ^ (k + 1) := by
              have hp1 : 1 ≤ p := hp.pos
              have hle : p ^ (k + 1) ≤ p ^ t := Nat.pow_le_pow_right hp.pos hk1t
              have hmul : (p - 1) * p ^ t + p ^ t = p ^ (t + 1) := by
                rw [pow_succ', ← Nat.add_one_mul, Nat.sub_add_cancel hp1]
              omega
            rwa [hdeg] at h1
          exact hleft.sub hright
        · simpa using hleft
    · intro T
      let φ : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
      let e : (ZMod p × (Fin t → ZMod p)) ≃ (Fin (t + 1) → ZMod p) :=
        Fin.consEquiv (fun _ => ZMod p)
      have hsplit :
          (∏ u : Fin (t + 1) → ZMod p,
              (T + ∑ j : Fin (t + 1), C (φ (u j)) * Y j)) =
            ∏ a : ZMod p, ∏ u' : Fin t → ZMod p,
              ((T + C (φ a) * Y 0) + ∑ j : Fin t, C (φ (u' j)) * Y' j) := by
        calc (∏ u : Fin (t + 1) → ZMod p, (T + ∑ j : Fin (t + 1), C (φ (u j)) * Y j))
            = ∏ x : ZMod p × (Fin t → ZMod p),
                (T + ∑ j : Fin (t + 1), C (φ (e x j)) * Y j) :=
              (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm
          _ = ∏ a : ZMod p, ∏ u' : Fin t → ZMod p,
                (T + ∑ j : Fin (t + 1), C (φ (e (a, u') j)) * Y j) :=
              Fintype.prod_prod_type _
          _ = _ := by
              refine Finset.prod_congr rfl (fun a _ => Finset.prod_congr rfl (fun u' _ => ?_))
              rw [Fin.sum_univ_succ]
              simp [e, Y', add_assoc]
      rw [hsplit]
      have hinner : ∀ a : ZMod p,
          (∏ u' : Fin t → ZMod p,
              ((T + C (φ a) * Y 0) + ∑ j : Fin t, C (φ (u' j)) * Y' j)) =
            F' T + ZMod.castHom (dvd_refl p) (MvPolynomial (α ⊕ β) F) a * F' (Y 0) := by
        intro a
        rw [hD'eq (T + C (φ a) * Y 0)]
        have hCphi : C (φ a) = ZMod.castHom (dvd_refl p) (MvPolynomial (α ⊕ β) F) a :=
          zmod_ringHom_eq (C.comp φ) (ZMod.castHom (dvd_refl p) (MvPolynomial (α ⊕ β) F)) a
        dsimp [F']
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        have hpow : (ZMod.castHom (dvd_refl p) (MvPolynomial (α ⊕ β) F) a) ^ (p ^ k) =
            ZMod.castHom (dvd_refl p) (MvPolynomial (α ⊕ β) F) a :=
          castHom_pow_prime_pow p k a
        rw [add_pow_char_pow, mul_pow, hCphi, hpow]
        simp only [ZMod.castHom_apply]
        ring
      simp_rw [hinner]
      rw [prod_add_zmod_mul p (F' T) (F' (Y 0))]
      have hFp : (F' T) ^ p = ∑ k ∈ Finset.range (t + 1), (D' k) ^ p * T ^ (p ^ (k + 1)) := by
        have h1 := sum_pow_char_pow p 1 (Finset.range (t + 1)) (fun k => D' k * T ^ (p ^ k))
        simp only [pow_one] at h1
        rw [h1]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [mul_pow, ← pow_mul, ← pow_succ]
      rw [hFp]
      symm
      rw [Finset.sum_range_succ']
      dsimp [D]
      have hsplit_sum :
          (∑ k ∈ Finset.range (t + 1),
              ((if k ≤ t then D' k ^ p else 0) - (if k + 1 ≤ t then A * D' (k + 1) else 0)) *
                T ^ (p ^ (k + 1))) =
            (∑ k ∈ Finset.range (t + 1), D' k ^ p * T ^ (p ^ (k + 1))) -
              (∑ k ∈ Finset.range (t + 1),
                (if k + 1 ≤ t then A * D' (k + 1) else 0) * T ^ (p ^ (k + 1))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp only [hkt, ↓reduceIte, sub_mul]
      rw [hsplit_sum]
      have htail :
          (∑ k ∈ Finset.range (t + 1),
              (if k + 1 ≤ t then A * D' (k + 1) else 0) * T ^ (p ^ (k + 1))) +
            A * D' 0 * T ^ (p ^ 0) =
          F' T * A := by
        have h1 :
            (∑ k ∈ Finset.range (t + 1),
                (if k + 1 ≤ t then A * D' (k + 1) else 0) * T ^ (p ^ (k + 1))) =
              ∑ k ∈ Finset.range t, (A * D' (k + 1)) * T ^ (p ^ (k + 1)) := by
          rw [Finset.sum_range_succ]
          have hlast : ¬ (t + 1 ≤ t) := by omega
          simp only [hlast, ↓reduceIte, zero_mul, add_zero]
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hle : k + 1 ≤ t := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
          simp only [hle, ↓reduceIte]
        rw [h1]
        dsimp [F']
        rw [Finset.sum_mul, Finset.sum_range_succ']
        have hcong :
            (∑ k ∈ Finset.range t, (A * D' (k + 1)) * T ^ (p ^ (k + 1))) =
              ∑ k ∈ Finset.range t, D' (k + 1) * T ^ (p ^ (k + 1)) * A := by
          refine Finset.sum_congr rfl (fun k _ => by ring)
        rw [hcong]
        ring
      have hsub : ∀ x y z w : MvPolynomial (α ⊕ β) F, y + z = w → (x - y) + (-z) = x - w := by
        intro x y z w h; rw [← h]; ring
      simpa [neg_mul] using hsub _ _ _ _ htail

/-! ### Construction of the Universal Simple `ed = 1` Family `H_{p,s}` -/

/-- The nonzero elements of `ZMod p` (cardinality `p - 1`). -/
abbrev NZ (p : ℕ) := {z : ZMod p // z ≠ 0}

lemma card_NZ (p : ℕ) [Fact p.Prime] : Fintype.card (NZ p) = p - 1 := by
  classical
  have h1 : Fintype.card {z : ZMod p // z ≠ 0} =
      (Finset.univ.filter (fun z : ZMod p => z ≠ 0)).card := Fintype.card_subtype _
  rw [h1]
  have h2 : (Finset.univ.filter (fun z : ZMod p => z ≠ 0)) = Finset.univ.erase (0 : ZMod p) := by
    ext z; simp [and_comm]
  rw [h2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

lemma s_mul_sub_add_two_le_pow (p s : ℕ) (hp : 2 ≤ p) (hs : 2 ≤ s) :
    s * (p - 1) + 2 ≤ p ^ s := by
  induction s, hs using Nat.le_induction with
  | base =>
    have h1 : 2 * (p - 1) + 2 = 2 * p := by omega
    rw [h1, pow_two]
    exact Nat.mul_le_mul_right p hp
  | succ k hk ih =>
    rw [pow_succ]
    have hstep : (k * (p - 1) + 2) * p ≤ p ^ k * p := Nat.mul_le_mul_right p ih
    have hcmp : (k + 1) * (p - 1) + 2 ≤ (k * (p - 1) + 2) * p := by
      have h1 : (k + 1) * (p - 1) + 2 = k * (p - 1) + p + 1 := by
        rw [add_mul, one_mul]; omega
      have h2 : (k * (p - 1) + 2) * p = k * (p - 1) * p + 2 * p := by ring
      have h3 : k * (p - 1) ≤ k * (p - 1) * p := Nat.le_mul_of_pos_right _ (by omega)
      omega
    exact le_trans hcmp hstep

lemma n_ge_two (p s : ℕ) (hp : 2 ≤ p) (hs : 2 ≤ s) :
    2 ≤ p ^ s - s * (p - 1) := by
  have := s_mul_sub_add_two_le_pow p s hp hs
  omega

/-- Vertex type of `H_{p,s}`: `n = p^s - s(p - 1)` core `x`-vertices and `s` blocks of
`p - 1` `y`-vertices indexed by `NZ p`. Total vertex count is `p^s`. -/
abbrev Vps (p s : ℕ) := Fin (p ^ s - s * (p - 1)) ⊕ (Fin s × NZ p)

lemma card_Vps (p s : ℕ) [Fact p.Prime] (hs : 2 ≤ s) :
    Fintype.card (Vps p s) = p ^ s := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hle : s * (p - 1) ≤ p ^ s := by
    have := s_mul_sub_add_two_le_pow p s hp hs; omega
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, card_NZ]
  omega

/-- Decidable membership predicate for edges of `H_{p,s}`. -/
@[expose] def hpsMem (p s : ℕ) (u : Fin s → ZMod p) : Vps p s → Prop
  | Sum.inl _ => True
  | Sum.inr (j, a) => 1 + u j * a.val ≠ 0

instance (p s : ℕ) (u : Fin s → ZMod p) : DecidablePred (hpsMem p s u) := by
  intro v
  cases v with
  | inl _ => exact isTrue trivial
  | inr jb =>
    rcases jb with ⟨j, a⟩
    exact inferInstanceAs (Decidable (1 + u j * a.val ≠ 0))

/-- The universal simple hypergraph `H_{p,s}` on `p^s` vertices with `p^s` edges. -/
@[expose] def Hps (p s : ℕ) [Fact p.Prime] (hs : 2 ≤ s) : Hypergraph (Vps p s) (Fin s → ZMod p) where
  edge u := Finset.univ.filter (hpsMem p s u)
  card_ge_two u := by
    have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
    let S : Finset (Vps p s) := Finset.univ.image Sum.inl
    have hsub : S ⊆ Finset.univ.filter (hpsMem p s u) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      simp [hpsMem]
    have hcard : S.card = p ^ s - s * (p - 1) := by
      rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
    calc 2 ≤ p ^ s - s * (p - 1) := n_ge_two p s hp hs
      _ = S.card := hcard.symm
      _ ≤ _ := Finset.card_le_card hsub

@[simp] lemma mem_Hps_edge_inl (p s : ℕ) [Fact p.Prime] (hs : 2 ≤ s)
    (u : Fin s → ZMod p) (i : Fin (p ^ s - s * (p - 1))) :
    Sum.inl i ∈ (Hps p s hs).edge u := by
  simp [Hps, hpsMem]

@[simp] lemma mem_Hps_edge_inr (p s : ℕ) [Fact p.Prime] (hs : 2 ≤ s)
    (u : Fin s → ZMod p) (j : Fin s) (a : NZ p) :
    Sum.inr (j, a) ∈ (Hps p s hs).edge u ↔ 1 + u j * a.val ≠ 0 := by
  simp [Hps, hpsMem]

/-- **Step 1 of Theorem 2:** `H_{p,s}` is simple (all `p^s` edges are pairwise distinct). -/
theorem Hps_isSimple (p s : ℕ) [Fact p.Prime] (hs : 2 ≤ s) :
    (Hps p s hs).IsSimple := by
  intro u u' h
  funext j
  by_cases huj : u j = 0
  · by_contra hu'j
    have hu'j_ne : u' j ≠ 0 := fun h0 => hu'j (huj.trans h0.symm)
    let a : NZ p := ⟨-(u' j)⁻¹, neg_ne_zero.mpr (inv_ne_zero hu'j_ne)⟩
    have hmem : Sum.inr (j, a) ∈ (Hps p s hs).edge u := by
      rw [mem_Hps_edge_inr, huj, zero_mul, add_zero]
      exact one_ne_zero
    rw [h, mem_Hps_edge_inr] at hmem
    apply hmem
    dsimp [a]
    rw [mul_neg, mul_inv_cancel₀ hu'j_ne, add_neg_cancel]
  · let a : NZ p := ⟨-(u j)⁻¹, neg_ne_zero.mpr (inv_ne_zero huj)⟩
    have hnotmem : Sum.inr (j, a) ∉ (Hps p s hs).edge u := by
      rw [mem_Hps_edge_inr, not_not]
      dsimp [a]
      rw [mul_neg, mul_inv_cancel₀ huj, add_neg_cancel]
    rw [h, mem_Hps_edge_inr, not_not] at hnotmem
    have h1 : u' j * (u j)⁻¹ = 1 := by
      have : 1 + -(u' j * (u j)⁻¹) = 0 := by simpa [a, mul_neg] using hnotmem
      exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using this)).symm
    have h2 := congrArg (· * u j) h1
    simpa [mul_assoc, inv_mul_cancel₀ huj] using h2.symm

lemma pow_add_le_pow_add (p r k : ℕ) (hp : 2 ≤ p) : p ^ r + k ≤ p ^ (r + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, pow_succ]
    have h1 : 1 ≤ p ^ (r + k) := Nat.one_le_pow _ _ (by omega)
    have h2 : p ^ (r + k) + 1 ≤ p ^ (r + k) * 2 := by omega
    have h3 : p ^ (r + k) * 2 ≤ p ^ (r + k) * p := Nat.mul_le_mul_left _ hp
    omega

/-- **Step 2 of Theorem 2:** `ed(H_{p,s}) ≤ 1` (with equality at `X = Finset.univ`). -/
theorem Hps_edgeDensityLe (p s : ℕ) [Fact p.Prime] (hs : 2 ≤ s) :
    (Hps p s hs).EdgeDensityLe 1 := by
  classical
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  intro X _
  rw [one_mul]
  by_cases hcore : ∀ i : Fin (p ^ s - s * (p - 1)), Sum.inl i ∈ X
  · let M : Fin s → Finset (NZ p) := fun j => Finset.univ.filter (fun a => Sum.inr (j, a) ∉ X)
    let A : Fin s → Finset (ZMod p) := fun j =>
      Finset.univ.filter (fun z => ∀ a ∈ M j, 1 + z * a.val = 0)
    have hedges : (Hps p s hs).edgesIn X = Fintype.piFinset A := by
      ext u
      simp only [Hypergraph.edgesIn, Finset.mem_filter, Finset.mem_univ, true_and,
        Fintype.mem_piFinset, A, M]
      constructor
      · intro hsub j a ha
        by_contra hne
        exact ha (hsub ((mem_Hps_edge_inr p s hs u j a).mpr hne))
      · intro hall v hv
        cases v with
        | inl i => exact hcore i
        | inr jb =>
          rcases jb with ⟨j, b⟩
          rw [mem_Hps_edge_inr] at hv
          by_contra hbX
          exact hv (hall j b hbX)
    rw [hedges, Fintype.card_piFinset]
    by_cases hbig : ∃ j : Fin s, 2 ≤ (M j).card
    · rcases hbig with ⟨j₀, hj₀⟩
      have hA0 : A j₀ = ∅ := by
        ext z
        simp only [Finset.notMem_empty, iff_false, A, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hz
        rcases Finset.one_lt_card.mp (by omega : 1 < (M j₀).card) with ⟨a₁, ha₁, a₂, ha₂, hne⟩
        have h1 := hz a₁ ha₁
        have h2 := hz a₂ ha₂
        have hz0 : z ≠ 0 := by
          intro h0; rw [h0, zero_mul, add_zero] at h1; exact one_ne_zero h1
        have heq : a₁.val = a₂.val := by
          have : z * a₁.val = z * a₂.val := add_left_cancel (h1.trans h2.symm)
          exact mul_left_cancel₀ hz0 this
        exact hne (Subtype.ext heq)
      have hprod0 : (∏ j : Fin s, (A j).card) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hA0, Finset.card_empty])
      omega
    · push Not at hbig
      have hMle1 : ∀ j : Fin s, (M j).card ≤ 1 := fun j => Nat.lt_succ_iff.mp (hbig j)
      have hAcard : ∀ j : Fin s, (A j).card = if (M j).card = 0 then p else 1 := by
        intro j
        by_cases h0 : (M j).card = 0
        · simp only [h0, ↓reduceIte]
          have hMe : M j = ∅ := Finset.card_eq_zero.mp h0
          have hAu : A j = Finset.univ := by ext z; simp [A, hMe]
          rw [hAu, Finset.card_univ, ZMod.card]
        · simp only [h0, ↓reduceIte]
          have h1 : (M j).card = 1 := by have := hMle1 j; omega
          rcases Finset.card_eq_one.mp h1 with ⟨a, ha⟩
          have hAs : A j = {-(a.val)⁻¹} := by
            ext z
            simp only [A, ha, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, forall_eq]
            constructor
            · intro hz
              have hzm : z * a.val = -1 := eq_neg_of_add_eq_zero_right hz
              have := congrArg (· * a.val⁻¹) hzm
              simpa [mul_assoc, mul_inv_cancel₀ a.property] using this
            · intro hz
              subst hz
              rw [neg_mul, inv_mul_cancel₀ a.property, add_neg_cancel]
          rw [hAs, Finset.card_singleton]
      let Z := Finset.univ.filter (fun j : Fin s => (M j).card = 0)
      let r := Z.card
      have hr_le : r ≤ s := by
        simpa [r] using Finset.card_le_univ Z
      have hprod_eq : (∏ j : Fin s, (A j).card) = p ^ r := by
        simp_rw [hAcard]
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      have hcompl_eq : Xᶜ.card = ∑ j : Fin s, (M j).card := by
        have hbi : Xᶜ = Finset.univ.biUnion (fun j : Fin s => (M j).image (fun a => Sum.inr (j, a))) := by
          ext v
          cases v with
          | inl i => simp [hcore i]
          | inr jb =>
            rcases jb with ⟨j, b⟩
            simp only [Finset.mem_compl, Finset.mem_biUnion, Finset.mem_univ, true_and,
              Finset.mem_image, M, Finset.mem_filter, Sum.inr.injEq, Prod.mk.injEq]
            constructor
            · intro hb; exact ⟨j, b, hb, rfl, rfl⟩
            · rintro ⟨j', b', hb', rfl, rfl⟩; exact hb'
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.card_image_of_injective]
          intro a₁ a₂ heq
          simpa using heq
        · intro j₁ _ j₂ _ hne
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro v hv₁ hv₂
          rcases Finset.mem_image.mp hv₁ with ⟨a₁, _, rfl⟩
          rcases Finset.mem_image.mp hv₂ with ⟨a₂, _, h2⟩
          exact hne ((by simpa using h2 : j₂ = j₁ ∧ a₂ = a₁).1.symm)
      have hsumM : (∑ j : Fin s, (M j).card) = s - r := by
        have hMval : ∀ j : Fin s, (M j).card = if (M j).card = 0 then 0 else 1 := by
          intro j
          have := hMle1 j
          split_ifs <;> omega
        calc ∑ j : Fin s, (M j).card
            = ∑ j : Fin s, (if (M j).card = 0 then 0 else 1) :=
              Finset.sum_congr rfl (fun j _ => hMval j)
          _ = (Finset.univ.filter (fun j : Fin s => ¬ (M j).card = 0)).card := by
              simp [Finset.sum_ite]
          _ = s - r := by
              have hadd : Z.card + (Finset.univ.filter (fun j : Fin s => ¬ (M j).card = 0)).card = s := by
                simpa [Z] using Finset.card_filter_add_card_filter_not
                  (s := (Finset.univ : Finset (Fin s))) (p := fun j => (M j).card = 0)
              omega
      have hXcard : X.card + (s - r) = p ^ s := by
        have h1 := Finset.card_add_card_compl X
        rw [card_Vps p s hs, hcompl_eq, hsumM] at h1
        exact h1
      have hpow : p ^ r + (s - r) ≤ p ^ s := by
        have := pow_add_le_pow_add p r (s - r) hp
        rwa [Nat.add_sub_cancel' hr_le] at this
      rw [hprod_eq]
      omega
  · push Not at hcore
    rcases hcore with ⟨i₀, hi₀⟩
    have hemp : (Hps p s hs).edgesIn X = ∅ := by
      ext u
      simp only [Hypergraph.edgesIn, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      intro hsub
      exact hi₀ (hsub (mem_Hps_edge_inl p s hs u i₀))
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

theorem Hps_edgeDensity_tight (p s : ℕ) [Fact p.Prime] (hs : 2 ≤ s) :
    ((Hps p s hs).edgesIn Finset.univ).card = Fintype.card (Vps p s) := by
  rw [card_Vps p s hs]
  unfold Hypergraph.edgesIn
  simp [ZMod.card]

/-- Exact edge density `ed(H_{p,s}) = 1`: `H_{p,s}` satisfies the upper bound `|E(X)| ≤ |X|`
for every nonempty `X ⊆ V`, and the full vertex set `Finset.univ` is nonempty (`|V| = p^s > 0`)
and attains `|E(V)| = |V|`, so `max_{∅ ≠ X ⊆ V} |E(X)| / |X| = 1` exactly. -/
theorem Hps_edgeDensity_eq_one (p s : ℕ) [Fact p.Prime] (hs : 2 ≤ s) :
    (Hps p s hs).EdgeDensityLe 1 ∧
      0 < Fintype.card (Vps p s) ∧
      ((Hps p s hs).edgesIn Finset.univ).card = Fintype.card (Vps p s) := by
  refine ⟨Hps_edgeDensityLe p s hs, ?_, Hps_edgeDensity_tight p s hs⟩
  rw [card_Vps p s hs]
  exact pow_pos (Fact.out : p.Prime).pos s

/-- Hypergraph polynomial coefficients for `H_{p,s}` over any field `F` of characteristic `p`. -/
@[expose] def HpsCoeffs (p s : ℕ) [Fact p.Prime] (hs : 2 ≤ s) {F : Type*} [Field F] [CharP F p]
    (c : Fin (p ^ s - s * (p - 1)) → F) (hc : ∀ i, c i ≠ 0) :
    HypergraphCoeffs (Hps p s hs) F where
  coeff u v :=
    match v with
    | Sum.inl i => c i
    | Sum.inr (j, a) => ZMod.castHom (dvd_refl p) F (1 + u j * a.val)
  coeff_ne_zero u v hv := by
    cases v with
    | inl i => exact hc i
    | inr jb =>
      rcases jb with ⟨j, a⟩
      rw [mem_Hps_edge_inr] at hv
      intro h0
      exact hv ((ZMod.castHom (dvd_refl p) F).injective (by simpa using h0))

lemma HpsCoeffs_isFullyUnbalanced (p s : ℕ) [Fact p.Prime] (hs : 2 ≤ s)
    {F : Type*} [Field F] [CharP F p]
    (c : Fin (p ^ s - s * (p - 1)) → F) (hc : ∀ i, c i ≠ 0)
    (hneq : c ⟨0, by have := n_ge_two p s (Fact.out : p.Prime).two_le hs; omega⟩ ≠
            c ⟨1, by have := n_ge_two p s (Fact.out : p.Prime).two_le hs; omega⟩) :
    (HpsCoeffs p s hs c hc).IsFullyUnbalanced := by
  intro u
  have hn := n_ge_two p s (Fact.out : p.Prime).two_le hs
  refine ⟨Sum.inl ⟨0, by omega⟩, mem_Hps_edge_inl p s hs u _,
    Sum.inl ⟨1, by omega⟩, mem_Hps_edge_inl p s hs u _, hneq⟩

/-- Exact formula for each linear factor `L_u` of `H_{p,s}`:
`L_u = (L₀ + S₀) + ∑_j u_j * Y_j`. -/
lemma HpsCoeffs_linearForm_eq (p s : ℕ) [Fact p.Prime] (hs : 2 ≤ s)
    {F : Type*} [Field F] [CharP F p]
    (c : Fin (p ^ s - s * (p - 1)) → F) (hc : ∀ i, c i ≠ 0)
    (u : Fin s → ZMod p) :
    (HpsCoeffs p s hs c hc).linearForm u =
      ((∑ i : Fin (p ^ s - s * (p - 1)), C (c i) * X (Sum.inl i)) +
        ∑ j : Fin s, ∑ a : NZ p, (X (Sum.inr (j, a)) : MvPolynomial (Vps p s) F)) +
      ∑ j : Fin s, C (ZMod.castHom (dvd_refl p) F (u j)) *
        (∑ a : NZ p, C (ZMod.castHom (dvd_refl p) F a.val) * X (Sum.inr (j, a))) := by
  classical
  unfold HypergraphCoeffs.linearForm HpsCoeffs
  let φ := ZMod.castHom (dvd_refl p) F
  have hsum_full :
      (∑ v ∈ (Hps p s hs).edge u,
          C (match v with
            | Sum.inl i => c i
            | Sum.inr (j, a) => φ (1 + u j * a.val)) * X v) =
        ∑ v : Vps p s,
          C (match v with
            | Sum.inl i => c i
            | Sum.inr (j, a) => φ (1 + u j * a.val)) * X v := by
    refine Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => ?_)
    cases v with
    | inl i => exfalso; exact hv (mem_Hps_edge_inl p s hs u i)
    | inr jb =>
      rcases jb with ⟨j, a⟩
      rw [mem_Hps_edge_inr, not_not] at hv
      simp [hv]
  rw [hsum_full, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hright :
      (∑ j : Fin s, ∑ a : NZ p, C (φ (1 + u j * a.val)) * X (Sum.inr (j, a))) =
        (∑ j : Fin s, ∑ a : NZ p, (X (Sum.inr (j, a)) : MvPolynomial (Vps p s) F)) +
        ∑ j : Fin s, C (φ (u j)) *
          (∑ a : NZ p, C (φ a.val) * X (Sum.inr (j, a))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [map_add, map_one, map_mul]
    ring
  rw [hright, add_assoc]

/-- **Theorem 2 (Core monomial degree lower bound for `H_{p,s}`):**
For every prime `p`, field `F` of characteristic `p`, `s ≥ 2`, and every nonzero monomial
`m ∈ (p_{H_{p,s}}).support`, there is a vertex `v` such that
`p^s ≤ (s * (p - 1) + 1) * m v` (equivalently `⌈p^s / (s*(p-1) + 1)⌉ ≤ m v`). -/
theorem theorem2_Hps_monomial_bound
    (p s : ℕ) [Fact p.Prime] (hs : 2 ≤ s) {F : Type*} [Field F] [CharP F p]
    (c : Fin (p ^ s - s * (p - 1)) → F) (hc : ∀ i, c i ≠ 0) :
    ∀ m ∈ (HpsCoeffs p s hs c hc).poly.support,
      ∃ v : Vps p s, p ^ s ≤ (s * (p - 1) + 1) * m v := by
  classical
  have hp : p.Prime := Fact.out
  let φ := ZMod.castHom (dvd_refl p) F
  let L₀ : MvPolynomial (Vps p s) F := ∑ i, C (c i) * X (Sum.inl i)
  let S₀ : MvPolynomial (Vps p s) F := ∑ j : Fin s, ∑ a : NZ p, X (Sum.inr (j, a))
  let Y : Fin s → MvPolynomial (Vps p s) F :=
    fun j => ∑ a : NZ p, C (φ a.val) * X (Sum.inr (j, a))
  have hY : ∀ j : Fin s, IsRightOnly (Y j) ∧ (Y j).IsHomogeneous 1 := by
    intro j
    constructor
    · refine isRightOnly_sum _ _ (fun a _ => (isRightOnly_C _).mul (isRightOnly_X_inr _))
    · refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun a _ => ?_)
      simpa using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ _)
  have hS₀_R : IsRightOnly S₀ :=
    isRightOnly_sum _ _ (fun j _ => isRightOnly_sum _ _ (fun a _ => isRightOnly_X_inr _))
  have hS₀_H : S₀.IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ (fun j _ =>
      MvPolynomial.IsHomogeneous.sum _ _ _ (fun a _ => MvPolynomial.isHomogeneous_X _ _))
  rcases linearized_subspace_decomp p s Y hY with ⟨D, hDR, hDH, hDeq⟩
  have hpoly :
      (HpsCoeffs p s hs c hc).poly =
        (∑ k ∈ Finset.range (s + 1), ∑ i : Fin (p ^ s - s * (p - 1)),
            D k * (C (c i ^ (p ^ k)) * X (Sum.inl i) ^ (p ^ k))) +
        (∑ k ∈ Finset.range (s + 1), D k * S₀ ^ (p ^ k)) := by
    unfold HypergraphCoeffs.poly
    simp_rw [HpsCoeffs_linearForm_eq]
    rw [hDeq (L₀ + S₀), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [add_pow_char_pow, mul_add]
    congr 1
    dsimp [L₀]
    rw [sum_pow_char_pow p k, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_pow, ← map_pow]
  have hright_sum : ∀ {q : MvPolynomial (Vps p s) F} {d : ℕ},
      IsRightOnly q → q.IsHomogeneous d →
      ∀ m ∈ q.support, (∑ y : Fin s × NZ p, m (Sum.inr y)) = d := by
    intro q d hR hH m hm
    have htot : m.sum (fun _ e => e) = d := by
      have hw := hH (MvPolynomial.mem_support_iff.mp hm)
      rw [Finsupp.weight_apply] at hw
      simpa using hw
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type] at htot
    have hl0 : (∑ i : Fin (p ^ s - s * (p - 1)), m (Sum.inl i)) = 0 :=
      Finset.sum_eq_zero (fun i _ => hR m hm i)
    omega
  have hcard_right : Fintype.card (Fin s × NZ p) = s * (p - 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, card_NZ]
  have hVne : (Finset.univ : Finset (Vps p s)).Nonempty := by
    have hn := n_ge_two p s hp.two_le hs
    exact ⟨Sum.inl ⟨0, by omega⟩, Finset.mem_univ _⟩
  intro m hm
  rw [hpoly] at hm
  set M : ℕ := Finset.univ.sup (fun v : Vps p s => m v)
  have hM_att : ∃ v : Vps p s, m v = M := by
    rcases Finset.exists_mem_eq_sup Finset.univ hVne (fun v : Vps p s => m v) with ⟨v, _, hv⟩
    exact ⟨v, hv.symm⟩
  rcases hM_att with ⟨v₀, hv₀⟩
  refine ⟨v₀, ?_⟩
  rw [hv₀]
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hL | hR
  · have h1 := MvPolynomial.support_sum hL
    rw [Finset.mem_biUnion] at h1
    rcases h1 with ⟨k, hk, h2⟩
    have hks : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h3 := MvPolynomial.support_sum h2
    rw [Finset.mem_biUnion] at h3
    rcases h3 with ⟨i, _, h4⟩
    have h5 := MvPolynomial.support_mul _ _ h4
    rw [Finset.mem_add] at h5
    rcases h5 with ⟨m₁, hm₁, m₂, hm₂, hm_eq⟩
    rw [MvPolynomial.C_mul_X_pow_eq_monomial] at hm₂
    have hm₂_eq : m₂ = Finsupp.single (Sum.inl i) (p ^ k) :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₂)
    subst hm₂_eq
    have hpk_le : p ^ k ≤ M := by
      have h1 : m (Sum.inl i) = p ^ k := by
        rw [← hm_eq]
        simp [hDR k hks m₁ hm₁ i]
      rw [← h1]
      exact Finset.le_sup (f := fun v => m v) (Finset.mem_univ (Sum.inl i))
    have hsum_y : (∑ y : Fin s × NZ p, m (Sum.inr y)) = p ^ s - p ^ k := by
      have h1 := hright_sum (hDR k hks) (hDH k hks) m₁ hm₁
      have h2 : ∀ y : Fin s × NZ p, m (Sum.inr y) = m₁ (Sum.inr y) := by
        intro y; rw [← hm_eq]; simp
      simp_rw [h2]
      exact h1
    have hsum_le : (∑ y : Fin s × NZ p, m (Sum.inr y)) ≤ (s * (p - 1)) * M := by
      calc ∑ y : Fin s × NZ p, m (Sum.inr y)
          ≤ ∑ _y : Fin s × NZ p, M :=
            Finset.sum_le_sum (fun y _ =>
              Finset.le_sup (f := fun v => m v) (Finset.mem_univ (Sum.inr y)))
        _ = (s * (p - 1)) * M := by
            rw [Finset.sum_const, Finset.card_univ, hcard_right, smul_eq_mul]
    have hle_ps : p ^ k ≤ p ^ s := Nat.pow_le_pow_right hp.pos hks
    calc p ^ s = p ^ k + (p ^ s - p ^ k) := (Nat.add_sub_cancel' hle_ps).symm
      _ ≤ M + (s * (p - 1)) * M := Nat.add_le_add hpk_le (hsum_y ▸ hsum_le)
      _ = (s * (p - 1) + 1) * M := by ring
  · have h1 := MvPolynomial.support_sum hR
    rw [Finset.mem_biUnion] at h1
    rcases h1 with ⟨k, hk, h2⟩
    have hks : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hle_ps : p ^ k ≤ p ^ s := Nat.pow_le_pow_right hp.pos hks
    have hprodR : IsRightOnly (D k * S₀ ^ (p ^ k)) := (hDR k hks).mul (hS₀_R.pow _)
    have hprodH : (D k * S₀ ^ (p ^ k)).IsHomogeneous (p ^ s) := by
      have hH := (hDH k hks).mul (by simpa using hS₀_H.pow (p ^ k))
      rwa [Nat.sub_add_cancel hle_ps] at hH
    have hsum_y : (∑ y : Fin s × NZ p, m (Sum.inr y)) = p ^ s := hright_sum hprodR hprodH m h2
    have hsum_le : (∑ y : Fin s × NZ p, m (Sum.inr y)) ≤ (s * (p - 1)) * M := by
      calc ∑ y : Fin s × NZ p, m (Sum.inr y)
          ≤ ∑ _y : Fin s × NZ p, M :=
            Finset.sum_le_sum (fun y _ =>
              Finset.le_sup (f := fun v => m v) (Finset.mem_univ (Sum.inr y)))
        _ = (s * (p - 1)) * M := by
            rw [Finset.sum_const, Finset.card_univ, hcard_right, smul_eq_mul]
    have hle1 : (s * (p - 1)) * M ≤ (s * (p - 1) + 1) * M :=
      Nat.mul_le_mul_right M (Nat.le_succ _)
    omega

/-- **Theorem 2 (Explicit Alon–Tarsi bound):**
Whenever `(B - 1) * (s * (p - 1) + 1) < p^s`, we have `AlonTarsiGt (p_{H_{p,s}}) B`. -/
theorem theorem2_Hps_alonTarsiGt
    (p s : ℕ) [Fact p.Prime] (hs : 2 ≤ s) {F : Type*} [Field F] [CharP F p]
    (c : Fin (p ^ s - s * (p - 1)) → F) (hc : ∀ i, c i ≠ 0)
    (B : ℕ) (hB : (B - 1) * (s * (p - 1) + 1) < p ^ s) :
    AlonTarsiGt (HpsCoeffs p s hs c hc).poly B := by
  refine ⟨(HpsCoeffs p s hs c hc).poly_ne_zero, fun m hm => ?_⟩
  rcases theorem2_Hps_monomial_bound p s hs c hc m hm with ⟨v, hv⟩
  refine ⟨v, ?_⟩
  by_contra hlt
  push Not at hlt
  have hle : m v ≤ B - 1 := by omega
  have hmul : m v * (s * (p - 1) + 1) ≤ (B - 1) * (s * (p - 1) + 1) :=
    Nat.mul_le_mul_right (s * (p - 1) + 1) hle
  rw [mul_comm] at hv
  omega

/-- For ALL primes `p ≥ 2` and ALL `s ≥ 4`, `2 * (s * (p - 1) + 1) < p^s`. -/
lemma threshold_s_ge_4 (p s : ℕ) (hp : 2 ≤ p) (hs : 4 ≤ s) :
    2 * (s * (p - 1) + 1) < p ^ s := by
  induction s, hs using Nat.le_induction with
  | base =>
    have h1 : 2 * (4 * (p - 1) + 1) = 8 * p - 6 := by omega
    rw [h1]
    have hp2 : 4 ≤ p ^ 2 := by nlinarith
    have hp3 : 8 ≤ p ^ 3 := by nlinarith
    have hp4 : 8 * p ≤ p ^ 4 := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right p hp3
    omega
  | succ k hk ih =>
    rw [pow_succ]
    have hstep : 2 * (k * (p - 1) + 1) * p < p ^ k * p := Nat.mul_lt_mul_of_pos_right ih (by omega)
    have hcmp : 2 * ((k + 1) * (p - 1) + 1) ≤ 2 * (k * (p - 1) + 1) * p := by
      have h1 : 2 * ((k + 1) * (p - 1) + 1) = 2 * k * (p - 1) + 2 * (p - 1) + 2 := by ring
      have h2 : 2 * (k * (p - 1) + 1) * p = 2 * k * (p - 1) * p + 2 * p := by ring
      have h3 : 2 * k * (p - 1) ≤ 2 * k * (p - 1) * p := Nat.le_mul_of_pos_right _ (by omega)
      omega
    exact lt_of_le_of_lt hcmp hstep

/-- For any prime `p ≥ 2` and any target `B`, `p^s` eventually exceeds `(B - 1) * (s * (p - 1) + 1)`. -/
lemma exists_s_exceeding_bound (p B : ℕ) (hp : 2 ≤ p) :
    ∃ s : ℕ, 2 ≤ s ∧ (B - 1) * (s * (p - 1) + 1) < p ^ s := by
  have hsq : ∀ t : ℕ, 5 ≤ t → t * t < 2 ^ t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ]
      have h1 : (k + 1) * (k + 1) ≤ 2 * (k * k) := by nlinarith
      linarith
  let s := max 5 ((B + 1) * p + 1)
  have hs5 : 5 ≤ s := le_max_left _ _
  have hsB : (B + 1) * p + 1 ≤ s := le_max_right _ _
  refine ⟨s, by omega, ?_⟩
  have h1 : (B - 1) * (s * (p - 1) + 1) ≤ s * s := by
    have hBp : (B - 1) * (p - 1) ≤ (B + 1) * p := by
      have : B - 1 ≤ B + 1 := by omega
      have : p - 1 ≤ p := by omega
      exact Nat.mul_le_mul ‹_› ‹_›
    have hB1 : B - 1 ≤ (B + 1) * p := by
      calc B - 1 ≤ B + 1 := by omega
        _ = (B + 1) * 1 := (mul_one _).symm
        _ ≤ (B + 1) * p := Nat.mul_le_mul_left _ (by omega)
    calc (B - 1) * (s * (p - 1) + 1)
        = s * ((B - 1) * (p - 1)) + (B - 1) := by ring
      _ ≤ s * ((B + 1) * p) + (B + 1) * p :=
          Nat.add_le_add (Nat.mul_le_mul_left s hBp) hB1
      _ ≤ s * ((B + 1) * p) + s := by omega
      _ = s * ((B + 1) * p + 1) := by ring
      _ ≤ s * s := Nat.mul_le_mul_left s hsB
  have h2 : s * s < 2 ^ s := hsq s hs5
  have h3 : 2 ^ s ≤ p ^ s := Nat.pow_le_pow_left hp s
  omega

/-- **Theorem 2 (Universal Simple `ed(H) = 1` Disproof of Conjecture 4 in EVERY Positive Characteristic):**
For EVERY prime `p`, EVERY field `F` of characteristic `p`, and EVERY `B : ℕ`, there exists
`s ≥ 2` such that `H_{p,s}` is **simple**, has `ed(H_{p,s}) ≤ 1` (with equality on `univ`),
and admits a hypergraph polynomial over `F` with `AT(p) > B`. -/
theorem theorem2_universal_simple_disproof
    (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [CharP F p] (B : ℕ) :
    ∃ (s : ℕ) (hs : 2 ≤ s) (a : HypergraphCoeffs (Hps p s hs) F),
      (Hps p s hs).IsSimple ∧
      (Hps p s hs).EdgeDensityLe 1 ∧
      AlonTarsiGt a.poly B := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  rcases exists_s_exceeding_bound p B hp with ⟨s, hs, hlt⟩
  let a := HpsCoeffs p s hs (fun _ => (1 : F)) (fun _ => one_ne_zero)
  exact ⟨s, hs, a, Hps_isSimple p s hs, Hps_edgeDensityLe p s hs,
    theorem2_Hps_alonTarsiGt p s hs _ _ B hlt⟩

/-- **Theorem 2 (Fully Unbalanced Universal Simple `ed(H) = 1` Disproof of Conjecture 28 for `|F| ≥ 3`):** -/
theorem theorem2_universal_simple_fullyUnbalanced
    (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [CharP F p]
    (c₁ c₂ : F) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hneq : c₁ ≠ c₂) (B : ℕ) :
    ∃ (s : ℕ) (hs : 2 ≤ s) (a : HypergraphCoeffs (Hps p s hs) F),
      (Hps p s hs).IsSimple ∧
      (Hps p s hs).EdgeDensityLe 1 ∧
      a.IsFullyUnbalanced ∧
      AlonTarsiGt a.poly B := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  rcases exists_s_exceeding_bound p B hp with ⟨s, hs, hlt⟩
  let c : Fin (p ^ s - s * (p - 1)) → F := fun i => if i.val = 0 then c₁ else c₂
  have hc : ∀ i, c i ≠ 0 := by intro i; dsimp [c]; split_ifs <;> assumption
  let a := HpsCoeffs p s hs c hc
  refine ⟨s, hs, a, Hps_isSimple p s hs, Hps_edgeDensityLe p s hs, ?_,
    theorem2_Hps_alonTarsiGt p s hs c hc B hlt⟩
  exact HpsCoeffs_isFullyUnbalanced p s hs c hc (by simpa [c] using hneq)

/-- **Theorem 2 (Explicit threshold `s = 4`, refuting `AT ≤ 3` in every positive characteristic):** -/
theorem theorem2_Hps_s4_disproof
    (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [CharP F p]
    (c : Fin (p ^ 4 - 4 * (p - 1)) → F) (hc : ∀ i, c i ≠ 0) :
    let hs : 2 ≤ 4 := by decide
    let a := HpsCoeffs p 4 hs c hc
    (Hps p 4 hs).IsSimple ∧
      (Hps p 4 hs).EdgeDensityLe 1 ∧
      AlonTarsiGt a.poly 3 ∧
      3 < alonTarsiNumber a.poly := by
  intro hs a
  have hgt := theorem2_Hps_alonTarsiGt p 4 hs c hc 3
    (by simpa using threshold_s_ge_4 p 4 (Fact.out : p.Prime).two_le (le_refl 4))
  exact ⟨Hps_isSimple p 4 hs, Hps_edgeDensityLe p 4 hs, hgt,
    ((alonTarsiGt_iff_lt_alonTarsiNumber (by decide : 1 ≤ 3)).mp hgt).2⟩

/-! ## Section 3: Theorem 3 (Moore Determinant `H_n` & Vertex-Minimal `H_4` in Char 2) -/

/-- The complete simple hypergraph `H_n` on `Fin n`, whose edges are all subsets of size ≥ 2. -/
@[expose] def completeSimpleHypergraph (n : ℕ) :
    Hypergraph (Fin n) {e : Finset (Fin n) // 2 ≤ e.card} where
  edge e := e.val
  card_ge_two e := e.property

theorem completeSimpleHypergraph_isSimple (n : ℕ) :
    (completeSimpleHypergraph n).IsSimple :=
  Subtype.val_injective

/-- Coefficient assignment `c : Fin n → F` on `H_n` (variable scaling `y_i = c_i x_i`). -/
@[expose] def completeSimpleCoeffs (n : ℕ) {F : Type*} [Semiring F]
    (c : Fin n → F) (hc : ∀ i, c i ≠ 0) :
    HypergraphCoeffs (completeSimpleHypergraph n) F where
  coeff _ v := c v
  coeff_ne_zero _ v _ := hc v

lemma completeSimpleCoeffs_isFullyUnbalanced (n : ℕ) {F : Type*} [Semiring F]
    (c : Fin n → F) (hc : ∀ i, c i ≠ 0) (hinj : Function.Injective c) :
    (completeSimpleCoeffs n c hc).IsFullyUnbalanced := by
  intro e
  rcases Finset.one_lt_card.mp (by have := e.property; omega : 1 < e.val.card) with
    ⟨u, hu, v, hv, huv⟩
  exact ⟨u, hu, v, hv, fun heq => huv (hinj heq)⟩

lemma charTwo_add_self {R : Type*} [Ring R] [CharP R 2] (a : R) : a + a = 0 := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  rw [← two_mul, h2, zero_mul]

lemma charTwo_neg_eq {R : Type*} [Ring R] [CharP R 2] (a : R) : -a = a :=
  neg_eq_iff_add_eq_zero.mpr (charTwo_add_self a)

lemma charTwo_units_int_smul {R : Type*} [Ring R] [CharP R 2] (u : ℤˣ) (x : R) : u • x = x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [charTwo_neg_eq]

lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

/-- **Moore Determinant Identity over `ZMod 2`:**
For every `n : ℕ`,
`det (X_j ^ (2^i))_{i,j : Fin n} = ∏_{∅ ≠ e ⊆ Fin n} (∑_{j ∈ e} X_j)` in `MvPolynomial (Fin n) (ZMod 2)`. -/
theorem moore_det_eq_prod_nonempty :
    ∀ n : ℕ,
      (Matrix.of fun i j : Fin n =>
          (X j : MvPolynomial (Fin n) (ZMod 2)) ^ (2 ^ i.val)).det =
        ∏ e ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty,
          ∑ j ∈ e, (X j : MvPolynomial (Fin n) (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  intro n
  induction n with
  | zero =>
    have hemp : (Finset.univ : Finset (Finset (Fin 0))).filter Finset.Nonempty = ∅ := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hne
      rcases hne with ⟨x, _⟩
      exact Fin.elim0 x
    rw [hemp, Finset.prod_empty]
    simp [Matrix.det_isEmpty]
  | succ n ih =>
    let A := MvPolynomial (Fin n) (ZMod 2)
    let K := FractionRing A
    let x : Fin n → K := fun j => algebraMap A K (X j)
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial K) :=
      Matrix.of fun i j =>
        Fin.lastCases (Polynomial.X ^ (2 ^ i.val)) (fun j' => Polynomial.C (x j' ^ (2 ^ i.val))) j
    let D : Polynomial K := M.det
    let Mn : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x j ^ (2 ^ i.val)
    have hMn_eq : Mn.det =
        algebraMap A K (∏ e ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty,
          ∑ j ∈ e, (X j : A)) := by
      rw [← ih, RingHom.map_det]
      congr 1
      ext i j
      simp [Mn, x]
    have hMn_ne : Mn.det ≠ 0 := by
      rw [hMn_eq]
      intro h0
      rw [← map_zero (algebraMap A K)] at h0
      have hA0 := IsFractionRing.injective A K h0
      have hprod_ne : (∏ e ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty,
          ∑ j ∈ e, (X j : A)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr (fun e he => ?_)
        rcases (Finset.mem_filter.mp he).2 with ⟨j₀, hj₀⟩
        intro hsum0
        have hc := congrArg (fun p : A => p.coeff (Finsupp.single j₀ 1)) hsum0
        rw [mvPoly_finset_sum_coeff] at hc
        simp only [AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply] at hc
        simp_rw [mvPoly_coeff_X_single] at hc
        rw [Finset.sum_ite_eq' e j₀ (fun _ => (1 : ZMod 2))] at hc
        simp only [hj₀, ↓reduceIte] at hc
        exact one_ne_zero hc
      exact hprod_ne hA0
    have hterm_form : ∀ σ : Equiv.Perm (Fin (n + 1)),
        ∃ c : K, (∏ i : Fin (n + 1), M i (σ i)) =
          Polynomial.C c * Polynomial.X ^ (2 ^ (σ⁻¹ (Fin.last n)).val) := by
      intro σ
      let k := σ⁻¹ (Fin.last n)
      have hk : σ k = Fin.last n := by simp [k]
      have hsplit := Finset.mul_prod_erase Finset.univ (fun i : Fin (n + 1) => M i (σ i)) (Finset.mem_univ k)
      rw [← hsplit]
      have hMlast : M k (σ k) = Polynomial.X ^ (2 ^ k.val) := by
        simp [M, hk]
      have hrest : ∃ c : K, (∏ i ∈ Finset.univ.erase k, M i (σ i)) = Polynomial.C c := by
        have hC : ∀ i : {i : Fin (n + 1) // i ∈ Finset.univ.erase k},
            ∃ ci : K, M i.val (σ i.val) = Polynomial.C ci := by
          intro i
          have hne : σ i.val ≠ Fin.last n := by
            intro h
            have : i.val = k := σ.injective (h.trans hk.symm)
            exact (Finset.mem_erase.mp i.property).1 this
          rcases Fin.exists_castSucc_eq.mpr hne with ⟨j', hj'⟩
          refine ⟨x j' ^ (2 ^ i.val.val), ?_⟩
          simp [M, ← hj']
        choose f hf using hC
        refine ⟨∏ i ∈ (Finset.univ.erase k).attach, f i, ?_⟩
        rw [map_prod, ← Finset.prod_attach (Finset.univ.erase k) (fun i => M i (σ i))]
        exact Finset.prod_congr rfl (fun i _ => hf i)
      rcases hrest with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [hMlast, hc, mul_comm]
    have hD_det_row : D = ∑ σ : Equiv.Perm (Fin (n + 1)), ∏ i : Fin (n + 1), M i (σ i) := by
      dsimp [D]
      rw [← Matrix.det_transpose, Matrix.det_apply]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      rw [charTwo_units_int_smul]
      rfl
    have hD_coeff_gt : ∀ d : ℕ, 2 ^ n < d → D.coeff d = 0 := by
      intro d hd
      rw [hD_det_row, poly_finset_sum_coeff]
      refine Finset.sum_eq_zero (fun σ _ => ?_)
      rcases hterm_form σ with ⟨c, hc⟩
      rw [hc, Polynomial.coeff_C_mul_X_pow]
      have hle : 2 ^ (σ⁻¹ (Fin.last n)).val ≤ 2 ^ n :=
        Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.mp (σ⁻¹ (Fin.last n)).isLt)
      have hne : d ≠ 2 ^ (σ⁻¹ (Fin.last n)).val := by omega
      rw [ite_eq_right_iff]
      intro heq
      exact absurd heq hne
    have hD_coeff_top : D.coeff (2 ^ n) = Mn.det := by
      rw [hD_det_row, poly_finset_sum_coeff]
      let S : Finset (Equiv.Perm (Fin (n + 1))) :=
        Finset.univ.filter (fun σ => σ (Fin.last n) = Fin.last n)
      have hterm_zero : ∀ σ : Equiv.Perm (Fin (n + 1)), σ ∉ S →
          (∏ i : Fin (n + 1), M i (σ i)).coeff (2 ^ n) = 0 := by
        intro σ hσ
        have hfix : σ (Fin.last n) ≠ Fin.last n := by simpa [S] using hσ
        rcases hterm_form σ with ⟨c, hc⟩
        rw [hc, Polynomial.coeff_C_mul_X_pow]
        have hlt : (σ⁻¹ (Fin.last n)).val < n := by
          have hne : σ⁻¹ (Fin.last n) ≠ Fin.last n := by
            intro h
            have h1 : σ (σ⁻¹ (Fin.last n)) = Fin.last n := by simp
            rw [h] at h1
            exact hfix h1
          exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ⁻¹ (Fin.last n)).isLt)
            (fun heq => hne (Fin.ext heq))
        have hpowlt : 2 ^ (σ⁻¹ (Fin.last n)).val < 2 ^ n :=
          Nat.pow_lt_pow_right (by decide) hlt
        have hne : 2 ^ n ≠ 2 ^ (σ⁻¹ (Fin.last n)).val := by omega
        rw [ite_eq_right_iff]
        intro heq
        exact absurd heq hne
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun σ _ hσ => hterm_zero σ hσ)]
      rw [← Matrix.det_transpose, Matrix.det_apply]
      let emb : Equiv.Perm (Fin n) → Equiv.Perm (Fin (n + 1)) := fun τ =>
        { toFun := Fin.lastCases (Fin.last n) (fun i => (τ i).castSucc)
          invFun := Fin.lastCases (Fin.last n) (fun i => (τ⁻¹ i).castSucc)
          left_inv := fun i => Fin.lastCases (by simp) (fun j => by simp) i
          right_inv := fun i => Fin.lastCases (by simp) (fun j => by simp) i }
      let proj : Equiv.Perm (Fin (n + 1)) → Equiv.Perm (Fin n) := fun σ =>
        if h : σ (Fin.last n) = Fin.last n then
          { toFun := fun i => Fin.castPred (σ i.castSucc) (by
              intro heq; exact (Fin.castSucc_ne_last i) (σ.injective (heq.trans h.symm)))
            invFun := fun i => Fin.castPred (σ⁻¹ i.castSucc) (by
              intro heq
              have hinv : σ⁻¹ (Fin.last n) = Fin.last n := by
                have h1 : σ⁻¹ (σ (Fin.last n)) = Fin.last n := by simp
                rwa [h] at h1
              exact (Fin.castSucc_ne_last i) (σ⁻¹.injective (heq.trans hinv.symm)))
            left_inv := fun i => by
              apply Fin.castSucc_injective
              simp [Fin.castSucc_castPred]
            right_inv := fun i => by
              apply Fin.castSucc_injective
              simp [Fin.castSucc_castPred] }
        else 1
      symm
      refine Finset.sum_nbij' emb proj ?_ ?_ ?_ ?_ ?_
      · intro τ _; simp [S, emb]
      · intro σ _; exact Finset.mem_univ _
      · intro τ _
        have hfix : (emb τ) (Fin.last n) = Fin.last n := by simp [emb]
        dsimp [proj]; simp only [hfix, ↓reduceDIte]
        ext i; simp [emb]
      · intro σ hσ
        have hfix : σ (Fin.last n) = Fin.last n := (Finset.mem_filter.mp hσ).2
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [emb, hfix]
        · intro j
          dsimp [emb, proj]
          simp only [hfix, ↓reduceDIte, Fin.lastCases_castSucc]
          exact congrArg Fin.val (Fin.castSucc_castPred (σ j.castSucc) (fun heq => Fin.castSucc_ne_last j (σ.injective (heq.trans hfix.symm))))
      · intro τ _
        rw [charTwo_units_int_smul, Fin.prod_univ_castSucc]
        have hMlast : M (Fin.last n) (emb τ (Fin.last n)) = Polynomial.X ^ (2 ^ n) := by
          simp [M, emb]
        have hMcast : ∀ i : Fin n,
            M i.castSucc (emb τ i.castSucc) = Polynomial.C (Mn i (τ i)) := by
          intro i
          simp [M, emb, Mn]
        simp_rw [hMcast, hMlast, ← map_prod]
        rw [Polynomial.coeff_C_mul_X_pow]
        simp
    have hD_ne : D ≠ 0 := by
      intro h0
      have := hD_coeff_top
      rw [h0, Polynomial.coeff_zero] at this
      exact hMn_ne this.symm
    have hD_natDeg : D.natDegree = 2 ^ n :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hD_coeff_gt)
        (hD_coeff_top ▸ hMn_ne)
    have hD_lc : D.leadingCoeff = Mn.det := by
      rw [Polynomial.leadingCoeff, hD_natDeg, hD_coeff_top]
    let r : (Fin n → ZMod 2) → K := fun u =>
      ∑ j : Fin n, ZMod.castHom (dvd_refl 2) K (u j) * x j
    have hr_inj : Function.Injective r := by
      intro u₁ u₂ heq
      have hA_eq : (∑ j : Fin n, C (u₁ j) * (X j : A)) = ∑ j : Fin n, C (u₂ j) * (X j : A) := by
        apply IsFractionRing.injective A K
        have hmap : ∀ u : Fin n → ZMod 2,
            algebraMap A K (∑ j : Fin n, C (u j) * (X j : A)) = r u := by
          intro u
          rw [map_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [map_mul]
          congr 1
          exact zmod_ringHom_eq ((algebraMap A K).comp C) (ZMod.castHom (dvd_refl 2) K) (u j)
        rw [hmap u₁, hmap u₂, heq]
      funext j₀
      have hc := congrArg (fun p : A => p.coeff (Finsupp.single j₀ 1)) hA_eq
      have hcoeff : ∀ u : Fin n → ZMod 2,
          (∑ j : Fin n, C (u j) * (X j : A)).coeff (Finsupp.single j₀ 1) = u j₀ := by
        intro u
        rw [mvPoly_finset_sum_coeff]
        have hterm : ∀ j : Fin n,
            (C (u j) * (X j : A)).coeff (Finsupp.single j₀ 1) = if j = j₀ then u j else 0 := by
          intro j
          rw [MvPolynomial.coeff_C_mul, mvPoly_coeff_X_single]
          split_ifs <;> simp
        simp_rw [hterm]
        rw [Finset.sum_ite_eq' Finset.univ j₀ u]
        simp
      rw [hcoeff u₁, hcoeff u₂] at hc
      exact hc
    have hr_root : ∀ u : Fin n → ZMod 2, Polynomial.eval (r u) D = 0 := by
      intro u
      change Polynomial.evalRingHom (r u) M.det = 0
      rw [RingHom.map_det]
      apply (Matrix.exists_mulVec_eq_zero_iff).mp
      let v : Fin (n + 1) → K :=
        Fin.lastCases 1 (fun j => ZMod.castHom (dvd_refl 2) K (u j))
      refine ⟨v, ?_, ?_⟩
      · intro hv0
        have := congrFun hv0 (Fin.last n)
        simp [v] at this
      · ext i
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
        have hcast : ∀ j : Fin n,
            (Polynomial.evalRingHom (r u)).mapMatrix M i j.castSucc * v j.castSucc =
              x j ^ (2 ^ i.val) * ZMod.castHom (dvd_refl 2) K (u j) := by
          intro j
          simp [M, v]
        have hlast : (Polynomial.evalRingHom (r u)).mapMatrix M i (Fin.last n) * v (Fin.last n) =
            (r u) ^ (2 ^ i.val) := by
          simp [M, v]
        simp_rw [hcast, hlast]
        have hpow : (r u) ^ (2 ^ i.val) =
            ∑ j : Fin n, x j ^ (2 ^ i.val) * ZMod.castHom (dvd_refl 2) K (u j) := by
          dsimp [r]
          rw [sum_pow_char_pow 2 i.val]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          have hz : (ZMod.castHom (dvd_refl 2) K (u j)) ^ (2 ^ i.val) =
              ZMod.castHom (dvd_refl 2) K (u j) := castHom_pow_prime_pow 2 i.val (u j)
          simp only [ZMod.castHom_apply] at hz ⊢
          rw [mul_pow, hz, mul_comm]
        rw [hpow, charTwo_add_self]
        rfl
    let D₁ : Polynomial K := Polynomial.C (Mn.det)⁻¹ * D
    have hD₁_monic : D₁.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hD_lc,
        inv_mul_cancel₀ hMn_ne]
    have hD₁_deg : D₁.natDegree = 2 ^ n := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero hMn_ne), hD_natDeg]
    let R : Finset K := Finset.univ.image r
    have hR_card : R.card = 2 ^ n := by
      rw [Finset.card_image_of_injective _ hr_inj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, ZMod.card]
    have hR_le : R.val ≤ D₁.roots := by
      rw [Multiset.le_iff_count]
      intro y
      by_cases hy : y ∈ R
      · rw [Multiset.count_eq_one_of_mem R.nodup hy]
        rcases Finset.mem_image.mp hy with ⟨u, _, rfl⟩
        have hmem : r u ∈ D₁.roots := by
          rw [Polynomial.mem_roots hD₁_monic.ne_zero, Polynomial.IsRoot.def]
          simp [D₁, hr_root u]
        exact Multiset.one_le_count_iff_mem.mpr hmem
      · rw [Multiset.count_eq_zero.mpr hy]
        exact Nat.zero_le _
    have hD₁_roots_le : D₁.roots.card ≤ 2 ^ n :=
      calc D₁.roots.card ≤ D₁.natDegree := Polynomial.card_roots' D₁
        _ = 2 ^ n := hD₁_deg
    have hD₁_roots_eq : D₁.roots = R.val :=
      (Multiset.eq_of_le_of_card_le hR_le (by simpa [hR_card] using hD₁_roots_le)).symm
    have hD₁_prod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hD₁_monic
      (by rw [hD₁_roots_eq, hD₁_deg]; exact hR_card)
    rw [hD₁_roots_eq] at hD₁_prod
    have hD_fact :
        D = Polynomial.C Mn.det * ∏ u : Fin n → ZMod 2, (Polynomial.X + Polynomial.C (r u)) := by
      have h1 : D = Polynomial.C Mn.det * D₁ := by
        simp [D₁, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hMn_ne]
      rw [h1, ← hD₁_prod]
      congr 1
      change (∏ y ∈ R, (Polynomial.X - Polynomial.C y)) = _
      rw [Finset.prod_image (fun u₁ _ u₂ _ h => hr_inj h)]
      refine Finset.prod_congr rfl (fun u _ => ?_)
      rw [sub_eq_add_neg, charTwo_neg_eq]
    let A₁ := MvPolynomial (Fin (n + 1)) (ZMod 2)
    let K₁ := FractionRing A₁
    let ιA : A →+* A₁ := (MvPolynomial.rename Fin.castSucc).toRingHom
    have hιA_inj : Function.Injective ιA :=
      MvPolynomial.rename_injective Fin.castSucc (Fin.castSucc_injective n)
    let ιAK₁ : A →+* K₁ := (algebraMap A₁ K₁).comp ιA
    have hιAK₁_inj : Function.Injective ιAK₁ :=
      (IsFractionRing.injective A₁ K₁).comp hιA_inj
    let ιK : K →+* K₁ := IsFractionRing.lift hιAK₁_inj
    have hιK_x : ∀ j : Fin n, ιK (x j) = algebraMap A₁ K₁ (X j.castSucc) := by
      intro j
      change ιK (algebraMap A K (X j)) = _
      rw [IsFractionRing.lift_algebraMap]
      simp only [ιAK₁, RingHom.comp_apply, ιA, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact congrArg (algebraMap A₁ K₁) (MvPolynomial.rename_X Fin.castSucc j)
    have hιK_zmod : ∀ z : ZMod 2, ιK (ZMod.castHom (dvd_refl 2) K z) =
        ZMod.castHom (dvd_refl 2) K₁ z :=
      fun z => zmod_ringHom_eq (ιK.comp (ZMod.castHom (dvd_refl 2) K))
        (ZMod.castHom (dvd_refl 2) K₁) z
    let ev : Polynomial K →+* K₁ :=
      Polynomial.eval₂RingHom ιK (algebraMap A₁ K₁ (X (Fin.last n)))
    have hev_eq := congrArg ev hD_fact
    have hev_lhs : ev D =
        algebraMap A₁ K₁
          (Matrix.of fun i j : Fin (n + 1) => (X j : A₁) ^ (2 ^ i.val)).det := by
      dsimp [D]
      rw [RingHom.map_det, RingHom.map_det]
      congr 1
      ext i j
      refine Fin.lastCases ?_ ?_ j
      · simp [ev, M]
      · intro j'
        simp [ev, M, Polynomial.eval₂_pow, Polynomial.eval₂_C, hιK_x]
    have hev_rhs : ev (Polynomial.C Mn.det * ∏ u : Fin n → ZMod 2, (Polynomial.X + Polynomial.C (r u))) =
        algebraMap A₁ K₁
          ((∏ e ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty,
              ∑ j ∈ e, (X j.castSucc : A₁)) *
            ∏ u : Fin n → ZMod 2,
              ((X (Fin.last n) : A₁) + ∑ j : Fin n, C (u j) * (X j.castSucc : A₁))) := by
      rw [map_mul, map_mul]
      congr 1
      · simp only [ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, hMn_eq]
        change ιK (algebraMap A K _) = _
        rw [IsFractionRing.lift_algebraMap]
        simp only [ιAK₁, RingHom.comp_apply, map_prod, map_sum, ιA, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
        refine Finset.prod_congr rfl (fun e _ => Finset.sum_congr rfl (fun j _ => ?_))
        exact congrArg (algebraMap A₁ K₁) (MvPolynomial.rename_X Fin.castSucc j)
      · rw [map_prod, map_prod]
        refine Finset.prod_congr rfl (fun u _ => ?_)
        simp only [ev, map_add, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
          Polynomial.eval₂_C]
        congr 1
        dsimp [r]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [map_mul, map_mul, hιK_x]
        congr 1
        change ιK (ZMod.castHom (dvd_refl 2) K (u j)) = _
        rw [hιK_zmod]
        exact (zmod_ringHom_eq ((algebraMap A₁ K₁).comp C)
          (ZMod.castHom (dvd_refl 2) K₁) (u j)).symm
    have hA₁_eq :
        (Matrix.of fun i j : Fin (n + 1) => (X j : A₁) ^ (2 ^ i.val)).det =
          (∏ e ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty,
              ∑ j ∈ e, (X j.castSucc : A₁)) *
            ∏ u : Fin n → ZMod 2,
              ((X (Fin.last n) : A₁) + ∑ j : Fin n, C (u j) * (X j.castSucc : A₁)) :=
      IsFractionRing.injective A₁ K₁ (by rw [← hev_lhs, hev_eq, hev_rhs])
    rw [hA₁_eq]
    let Nall : Finset (Finset (Fin (n + 1))) := Finset.univ.filter Finset.Nonempty
    let Nno : Finset (Finset (Fin (n + 1))) := Nall.filter (fun e => Fin.last n ∉ e)
    let Nyes : Finset (Finset (Fin (n + 1))) := Nall.filter (fun e => Fin.last n ∈ e)
    have hpart :
        (∏ e ∈ Nall, ∑ j ∈ e, (X j : A₁)) =
          (∏ e ∈ Nno, ∑ j ∈ e, (X j : A₁)) * (∏ e ∈ Nyes, ∑ j ∈ e, (X j : A₁)) := by
      have hdisj : Disjoint Nno Nyes :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h1 h2)
      have hunion : Nno ∪ Nyes = Nall := by
        ext e; simp [Nno, Nyes]; tauto
      rw [← Finset.prod_union hdisj, hunion]
    change _ = ∏ e ∈ Nall, ∑ j ∈ e, (X j : A₁)
    rw [hpart]
    congr 1
    · refine Finset.prod_nbij' (fun e => e.map Fin.castSuccEmb)
        (fun e => Finset.univ.filter (fun j : Fin n => j.castSucc ∈ e)) ?_ ?_ ?_ ?_ ?_
      · intro e he
        rcases (Finset.mem_filter.mp he).2 with ⟨j₀, hj₀⟩
        simp only [Nno, Nall, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨j₀.castSucc, Finset.mem_map.mpr ⟨j₀, hj₀, rfl⟩⟩, ?_⟩
        intro hlast
        rcases Finset.mem_map.mp hlast with ⟨j, _, hj⟩
        exact Fin.castSucc_ne_last j hj
      · intro e he
        simp only [Nno, Nall, Finset.mem_filter, Finset.mem_univ, true_and] at he
        rcases he.1 with ⟨x₀, hx₀⟩
        have hx₀_ne : x₀ ≠ Fin.last n := fun h => he.2 (h ▸ hx₀)
        rcases Fin.exists_castSucc_eq.mpr hx₀_ne with ⟨j₀, hj₀⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨j₀, by simp [hj₀ ▸ hx₀]⟩
      · intro e _
        ext j; simp
      · intro e he
        simp only [Nno, Nall, Finset.mem_filter, Finset.mem_univ, true_and] at he
        ext x
        refine Fin.lastCases ?_ ?_ x
        · simp [he.2]
        · intro j; simp
      · intro e _
        rw [Finset.sum_map]
        rfl
    · refine Finset.prod_nbij'
        (fun u : Fin n → ZMod 2 =>
          insert (Fin.last n) ((Finset.univ.filter (fun j : Fin n => u j = 1)).map Fin.castSuccEmb))
        (fun e => fun j : Fin n => if j.castSucc ∈ e then (1 : ZMod 2) else 0) ?_ ?_ ?_ ?_ ?_
      · intro u _
        simp only [Nyes, Nall, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨Fin.last n, Finset.mem_insert_self _ _⟩, Finset.mem_insert_self _ _⟩
      · intro e _; exact Finset.mem_univ _
      · intro u _
        funext j
        have hmem : j.castSucc ∈ insert (Fin.last n)
            ((Finset.univ.filter (fun i : Fin n => u i = 1)).map Fin.castSuccEmb) ↔ u j = 1 := by
          simp [Fin.castSucc_ne_last]
        rw [if_congr hmem rfl rfl]
        rcases zmod2_eq_zero_or_one (u j) with h0 | h1
        · simp [h0]
        · simp [h1]
      · intro e he
        simp only [Nyes, Nall, Finset.mem_filter, Finset.mem_univ, true_and] at he
        ext x
        refine Fin.lastCases ?_ ?_ x
        · simp [he.2]
        · intro j
          simp [Fin.castSucc_ne_last]
      · intro u _
        have hnotmem : Fin.last n ∉
            (Finset.univ.filter (fun j : Fin n => u j = 1)).map Fin.castSuccEmb := by
          simp [Fin.castSucc_ne_last]
        rw [Finset.sum_insert hnotmem, Finset.sum_map]
        congr 1
        symm
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rcases zmod2_eq_zero_or_one (u j) with h0 | h1
        · simp [h0]
        · simp [h1]

/-- **Exact Expansion of `p_{H_n}` in Characteristic 2:**
Over any field `F` of characteristic 2 and any nonzero scaling `c : Fin n → F`,
`p_{H_n}(x) = ∑_{σ ∈ S_n} ∏_{i : Fin n} (c_{σ(i)} x_{σ(i)})^(2^i - 1)`. -/
theorem completeSimple_poly_eq_moore_sum
    (n : ℕ) {F : Type*} [Field F] [CharP F 2]
    (c : Fin n → F) (hc : ∀ i, c i ≠ 0) :
    (completeSimpleCoeffs n c hc).poly =
      ∑ σ : Equiv.Perm (Fin n),
        ∏ i : Fin n, (C (c (σ i)) * (X (σ i) : MvPolynomial (Fin n) F)) ^ (2 ^ i.val - 1) := by
  let A := MvPolynomial (Fin n) (ZMod 2)
  have hA :
      (∏ e : {e : Finset (Fin n) // 2 ≤ e.card}, ∑ j ∈ e.val, (X j : A)) =
        ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (X (σ i) : A) ^ (2 ^ i.val - 1) := by
    have hprodX_ne : (∏ j : Fin n, (X j : A)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j _ => MvPolynomial.X_ne_zero j)
    apply mul_left_cancel₀ hprodX_ne
    have hrhs :
        (∏ j : Fin n, (X j : A)) *
            (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (X (σ i) : A) ^ (2 ^ i.val - 1)) =
          (Matrix.of fun i j : Fin n => (X j : A) ^ (2 ^ i.val)).det := by
      rw [← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      rw [charTwo_units_int_smul]
      have hperm : (∏ j : Fin n, (X j : A)) = ∏ i : Fin n, (X (σ i) : A) :=
        (Fintype.prod_equiv σ _ _ (fun _ => rfl)).symm
      rw [hperm, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      have hpos : 1 ≤ 2 ^ i.val := Nat.one_le_pow _ _ (by decide)
      rw [← pow_succ', Nat.sub_add_cancel hpos]
      rfl
    have hlhs :
        (∏ j : Fin n, (X j : A)) *
            (∏ e : {e : Finset (Fin n) // 2 ≤ e.card}, ∑ j ∈ e.val, (X j : A)) =
          ∏ e ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty,
            ∑ j ∈ e, (X j : A) := by
      let Nall : Finset (Finset (Fin n)) := Finset.univ.filter Finset.Nonempty
      let N1 : Finset (Finset (Fin n)) := Nall.filter (fun e => e.card = 1)
      let N2 : Finset (Finset (Fin n)) := Nall.filter (fun e => 2 ≤ e.card)
      have hdisj : Disjoint N1 N2 :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
      have hunion : N1 ∪ N2 = Nall := by
        ext e
        simp only [Finset.mem_union, N1, N2, Nall, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          have hpos : 1 ≤ e.card := Finset.card_pos.mpr h
          by_cases h1 : e.card = 1
          · exact Or.inl ⟨h, h1⟩
          · exact Or.inr ⟨h, by omega⟩
      change _ = ∏ e ∈ Nall, ∑ j ∈ e, (X j : A)
      rw [← hunion, Finset.prod_union hdisj]
      congr 1
      · refine Finset.prod_bij (fun j _ => ({j} : Finset (Fin n))) ?_ ?_ ?_ ?_
        · intro j _; simp [N1, Nall]
        · intro j₁ _ j₂ _ h; exact Finset.singleton_injective h
        · intro e he
          simp only [N1, Nall, Finset.mem_filter, Finset.mem_univ, true_and] at he
          rcases Finset.card_eq_one.mp he.2 with ⟨j, rfl⟩
          exact ⟨j, Finset.mem_univ _, rfl⟩
        · intro j _; simp
      · refine Finset.prod_bij (fun (e : {e : Finset (Fin n) // 2 ≤ e.card}) _ => e.val) ?_ ?_ ?_ ?_
        · intro e _
          simp only [N2, Nall, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨Finset.card_pos.mp (by have := e.property; omega), e.property⟩
        · intro e₁ _ e₂ _ h; exact Subtype.ext h
        · intro e he
          simp only [N2, Nall, Finset.mem_filter, Finset.mem_univ, true_and] at he
          exact ⟨⟨e, he.2⟩, Finset.mem_univ _, rfl⟩
        · intro e _; rfl
    rw [hlhs, hrhs, moore_det_eq_prod_nonempty n]
  let f : A →+* MvPolynomial (Fin n) F :=
    MvPolynomial.eval₂Hom (C.comp (ZMod.castHom (dvd_refl 2) F))
      (fun j => C (c j) * X j)
  have hfx : ∀ j : Fin n, f (X j) = C (c j) * X j :=
    fun j => MvPolynomial.eval₂Hom_X' _ _ j
  have hf := congrArg f hA
  simp only [map_prod, map_sum, map_pow, hfx] at hf
  simpa [HypergraphCoeffs.poly, HypergraphCoeffs.linearForm, completeSimpleCoeffs,
    completeSimpleHypergraph] using hf

lemma prod_monomial {V R ι : Type*} [CommSemiring R] (s : Finset ι)
    (d : ι → (V →₀ ℕ)) (r : ι → R) :
    ∏ i ∈ s, MvPolynomial.monomial (d i) (r i) =
      MvPolynomial.monomial (∑ i ∈ s, d i) (∏ i ∈ s, r i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, MvPolynomial.monomial_mul_monomial, Finset.sum_insert ha,
      Finset.prod_insert ha]

/-- **Theorem 3 (General Moore Determinant Counterexample Family `H_n` in Char 2):**
For every `n ≥ 1`, every field `F` of characteristic 2, and any nonzero `c : Fin n → F`,
`AT(p_{H_n}) = 2^(n - 1)` (every nonzero monomial has max exponent `2^(n - 1) - 1`). -/
theorem theorem3_completeSimple_alonTarsiGt
    (n : ℕ) (hn : 1 ≤ n) {F : Type*} [Field F] [CharP F 2]
    (c : Fin n → F) (hc : ∀ i, c i ≠ 0) :
    let H := completeSimpleHypergraph n
    let a := completeSimpleCoeffs n c hc
    H.IsSimple ∧
      AlonTarsiGt a.poly (2 ^ (n - 1) - 1) ∧
      alonTarsiNumber a.poly = 2 ^ (n - 1) := by
  classical
  intro H a
  have hpoly : a.poly =
      ∑ σ : Equiv.Perm (Fin n),
        MvPolynomial.monomial
          (∑ i : Fin n, Finsupp.single (σ i) (2 ^ i.val - 1))
          (∏ i : Fin n, c (σ i) ^ (2 ^ i.val - 1)) := by
    rw [completeSimple_poly_eq_moore_sum n c hc]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    have hterm : ∀ i : Fin n,
        (C (c (σ i)) * (X (σ i) : MvPolynomial (Fin n) F)) ^ (2 ^ i.val - 1) =
          MvPolynomial.monomial (Finsupp.single (σ i) (2 ^ i.val - 1))
            (c (σ i) ^ (2 ^ i.val - 1)) := by
      intro i
      rw [mul_pow, ← map_pow, MvPolynomial.C_mul_X_pow_eq_monomial]
    simp_rw [hterm]
    exact prod_monomial Finset.univ _ _
  have hmem : ∀ m ∈ a.poly.support,
      ∃ σ : Equiv.Perm (Fin n), m = ∑ i : Fin n, Finsupp.single (σ i) (2 ^ i.val - 1) := by
    intro m hm
    rw [hpoly] at hm
    have hsub := MvPolynomial.support_sum hm
    rw [Finset.mem_biUnion] at hsub
    rcases hsub with ⟨σ, _, hσ⟩
    exact ⟨σ, Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hσ)⟩
  have heval : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n),
      (∑ i : Fin n, Finsupp.single (σ i) (2 ^ i.val - 1)) v = 2 ^ (σ⁻¹ v).val - 1 := by
    intro σ v
    rw [finsupp_finset_sum_apply]
    have hterm : ∀ i : Fin n,
        (Finsupp.single (σ i) (2 ^ i.val - 1)) v = if i = σ⁻¹ v then 2 ^ i.val - 1 else 0 := by
      intro i
      by_cases h : i = σ⁻¹ v
      · subst h; simp
      · have hne : σ i ≠ v := fun heq => h (by rw [← heq]; simp)
        rw [Finsupp.single_eq_of_ne (Ne.symm hne)]
        symm
        rw [ite_eq_right_iff]
        intro heq; exact absurd heq h
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' Finset.univ (σ⁻¹ v) (fun i => 2 ^ i.val - 1)]
    simp
  have hATgt : AlonTarsiGt a.poly (2 ^ (n - 1) - 1) := by
    refine ⟨a.poly_ne_zero, fun m hm => ?_⟩
    rcases hmem m hm with ⟨σ, rfl⟩
    let ilast : Fin n := ⟨n - 1, by omega⟩
    refine ⟨σ ilast, ?_⟩
    rw [heval]
    simp [ilast]
  have hATeq : alonTarsiNumber a.poly = 2 ^ (n - 1) := by
    have hne : a.poly.support.Nonempty := MvPolynomial.support_nonempty.mpr a.poly_ne_zero
    unfold alonTarsiNumber
    simp only [hne, ↓reduceDIte]
    have hsup_eq : ∀ m ∈ a.poly.support,
        Finset.univ.sup (fun v : Fin n => m v) = 2 ^ (n - 1) - 1 := by
      intro m hm
      rcases hmem m hm with ⟨σ, rfl⟩
      apply le_antisymm
      · rw [Finset.sup_le_iff]
        intro v _
        rw [heval]
        have hlt : (σ⁻¹ v).val ≤ n - 1 := by have := (σ⁻¹ v).isLt; omega
        exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hlt) 1
      · let ilast : Fin n := ⟨n - 1, by omega⟩
        have h1 : (∑ i : Fin n, Finsupp.single (σ i) (2 ^ i.val - 1)) (σ ilast) = 2 ^ (n - 1) - 1 := by
          rw [heval]; simp [ilast]
        rw [← h1]
        exact Finset.le_sup (f := fun v => (∑ i : Fin n, Finsupp.single (σ i) (2 ^ i.val - 1)) v)
          (Finset.mem_univ (σ ilast))
    have hinf : a.poly.support.inf' hne (fun m => Finset.univ.sup (fun v => m v)) = 2 ^ (n - 1) - 1 := by
      apply le_antisymm
      · rcases hne with ⟨m₀, hm₀⟩
        exact (Finset.inf'_le _ hm₀).trans (hsup_eq m₀ hm₀).le
      · rw [Finset.le_inf'_iff]
        intro m hm
        exact (hsup_eq m hm).ge
    rw [hinf]
    have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by decide)
    omega
  exact ⟨completeSimpleHypergraph_isSimple n, hATgt, hATeq⟩

/-- **Theorem 3 (Vertex-Minimal Simple Counterexample `H_4` on 4 Vertices over `ZMod 2`):**
`H_4` has `|V| = 4`, `|E| = 11`, is simple, has exact edge density `ed(H_4) = 11/4 ≤ 3`
(so the conjectured bound is `2 * 3 + 1 = 7`), and `AT(p_{H_4}) = 8 > 7`. -/
theorem theorem3_H4_ZMod2 :
    let H := completeSimpleHypergraph 4
    let a := completeSimpleCoeffs 4 (fun _ : Fin 4 => (1 : ZMod 2)) (fun _ => one_ne_zero)
    H.IsSimple ∧
      Fintype.card {e : Finset (Fin 4) // 2 ≤ e.card} = 11 ∧
      (∀ X : Finset (Fin 4), 4 * (H.edgesIn X).card ≤ 11 * X.card) ∧
      H.EdgeDensityLe 3 ∧
      AlonTarsiGt a.poly 7 ∧
      alonTarsiNumber a.poly = 8 := by
  intro H a
  have hcard : Fintype.card {e : Finset (Fin 4) // 2 ≤ e.card} = 11 := by decide
  have hed_exact : ∀ X : Finset (Fin 4), 4 * (H.edgesIn X).card ≤ 11 * X.card := by decide
  have hed3 : H.EdgeDensityLe 3 := by
    intro X _
    have := hed_exact X
    omega
  rcases theorem3_completeSimple_alonTarsiGt 4 (by decide)
      (fun _ : Fin 4 => (1 : ZMod 2)) (fun _ => one_ne_zero) with ⟨hsimp, hgt, heq⟩
  exact ⟨hsimp, hcard, hed_exact, hed3, by simpa using hgt, by simpa using heq⟩

/-- **Theorem 3 (Fully Unbalanced `H_4` over any Char-2 Field with 4 Distinct Nonzero Elements, e.g. `GF(8)`):** -/
theorem theorem3_H4_fullyUnbalanced
    {F : Type*} [Field F] [CharP F 2]
    (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) (hinj : Function.Injective c) :
    let H := completeSimpleHypergraph 4
    let a := completeSimpleCoeffs 4 c hc
    H.IsSimple ∧
      H.EdgeDensityLe 3 ∧
      a.IsFullyUnbalanced ∧
      AlonTarsiGt a.poly 7 ∧
      alonTarsiNumber a.poly = 8 := by
  intro H a
  have hed3 : H.EdgeDensityLe 3 := by
    intro X _
    have h : ∀ Y : Finset (Fin 4), 4 * (H.edgesIn Y).card ≤ 11 * Y.card := by decide
    have := h X
    omega
  rcases theorem3_completeSimple_alonTarsiGt 4 (by decide) c hc with ⟨hsimp, hgt, heq⟩
  exact ⟨hsimp, hed3, completeSimpleCoeffs_isFullyUnbalanced 4 c hc hinj,
    by simpa using hgt, by simpa using heq⟩

/-! ## Section 4: General-$n \ge 4$ Edge Density & Strict Violation for `H_n`, and Concrete `GF(8)` -/

lemma completeSimpleHypergraph_edgesIn_card_add (n : ℕ) (X : Finset (Fin n)) :
    ((completeSimpleHypergraph n).edgesIn X).card + X.card + 1 = 2 ^ X.card := by
  classical
  have hbij : ((completeSimpleHypergraph n).edgesIn X).card =
      (X.powerset.filter (fun s => 2 ≤ s.card)).card := by
    refine Finset.card_bij (fun e _ => e.val) ?_ ?_ ?_
    · intro e he
      have hsub : e.val ⊆ X := (Finset.mem_filter.mp he).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, e.property⟩
    · intro e₁ _ e₂ _ h
      exact Subtype.ext h
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hpow, hcard⟩
      refine ⟨⟨s, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mp hpow⟩, rfl⟩
  rw [hbij]
  have hsplit1 :
      (X.powerset.filter (fun s => 2 ≤ s.card)).card +
        (X.powerset.filter (fun s => ¬ (2 ≤ s.card))).card = 2 ^ X.card := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_powerset]
  have hsplit2 :
      (X.powerset.filter (fun s => ¬ (2 ≤ s.card))).card = X.card + 1 := by
    set S := X.powerset.filter (fun s => ¬ (2 ≤ s.card))
    have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := fun s => s.card = 1)
    have h1 : S.filter (fun s => s.card = 1) = X.powersetCard 1 := by
      ext s
      simp only [S, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hsub, _⟩, hcard⟩; exact ⟨hsub, hcard⟩
      · rintro ⟨hsub, hcard⟩; exact ⟨⟨hsub, by omega⟩, hcard⟩
    have h0 : S.filter (fun s => ¬ (s.card = 1)) = {∅} := by
      ext s
      simp only [S, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hlt⟩, hne1⟩
        exact Finset.card_eq_zero.mp (by omega)
      · rintro rfl
        exact ⟨⟨Finset.empty_subset X, by simp⟩, by simp⟩
    rw [h1, h0, Finset.card_powersetCard, Nat.choose_one_right, Finset.card_singleton] at hpart
    omega
  omega

/-- Exact edge count of `H_n` inside any vertex subset `X ⊆ Fin n`: `|E(X)| = 2^|X| - 1 - |X|`. -/
theorem completeSimpleHypergraph_edgesIn_card (n : ℕ) (X : Finset (Fin n)) :
    ((completeSimpleHypergraph n).edgesIn X).card = 2 ^ X.card - 1 - X.card := by
  have h := completeSimpleHypergraph_edgesIn_card_add n X
  omega

/-- Exact total edge count of `H_n`: `|E(H_n)| = 2^n - 1 - n`. -/
theorem completeSimpleHypergraph_edgesIn_univ_card (n : ℕ) :
    ((completeSimpleHypergraph n).edgesIn Finset.univ).card = 2 ^ n - 1 - n := by
  simpa using completeSimpleHypergraph_edgesIn_card n Finset.univ

lemma nat_add_one_le_two_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    omega

lemma pow_sub_density_step (m : ℕ) (hm : 1 ≤ m) :
    (m + 1) * (2 ^ m - 1 - m) ≤ m * (2 ^ (m + 1) - 1 - (m + 1)) := by
  have h1 : m + 1 ≤ 2 ^ m := nat_add_one_le_two_pow m
  have h2 : m + 2 ≤ 2 ^ (m + 1) := nat_add_one_le_two_pow (m + 1)
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
  set a := 2 ^ m - 1 - m
  set b := 2 ^ (m + 1) - 1 - (m + 1)
  have hrel : b = 2 * a + m := by omega
  rw [hrel]
  nlinarith

lemma pow_sub_density_mono (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    n * (2 ^ m - 1 - m) ≤ m * (2 ^ n - 1 - n) := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_refl _
  | succ k hmk ih =>
    have hk : 1 ≤ k := le_trans hm hmk
    have hstep := pow_sub_density_step k hk
    have hmul :
        k * ((k + 1) * (2 ^ m - 1 - m)) ≤ k * (m * (2 ^ (k + 1) - 1 - (k + 1))) := by
      calc k * ((k + 1) * (2 ^ m - 1 - m))
          = (k + 1) * (k * (2 ^ m - 1 - m)) := by ring
        _ ≤ (k + 1) * (m * (2 ^ k - 1 - k)) := Nat.mul_le_mul_left (k + 1) ih
        _ = m * ((k + 1) * (2 ^ k - 1 - k)) := by ring
        _ ≤ m * (k * (2 ^ (k + 1) - 1 - (k + 1))) := Nat.mul_le_mul_left m hstep
        _ = k * (m * (2 ^ (k + 1) - 1 - (k + 1))) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < k)

/-- Exact edge density of `H_n`:
`n * |E(X)| ≤ |X| * (2^n - 1 - n)` for every `X ⊆ Fin n`, so `ed(H_n) = (2^n - 1 - n) / n`. -/
theorem completeSimpleHypergraph_edgesIn_density_exact
    (n : ℕ) (X : Finset (Fin n)) :
    n * ((completeSimpleHypergraph n).edgesIn X).card ≤ X.card * (2 ^ n - 1 - n) := by
  rw [completeSimpleHypergraph_edgesIn_card]
  by_cases hX : X.card = 0
  · simp [hX]
  · have hpos : 1 ≤ X.card := by omega
    have hle : X.card ≤ n := by simpa using Finset.card_le_univ X
    exact pow_sub_density_mono X.card n hpos hle

/-- Exact ceiling edge-density bound for `H_n` (`n ≥ 1`):
`⌈ed(H_n)⌉ = ⌈(2^n - 1 - n) / n⌉ = ⌊(2^n - 2) / n⌋` (Lean natural-number division `(2 ^ n - 2) / n`). -/
theorem completeSimpleHypergraph_edgeDensityLe (n : ℕ) (hn : 1 ≤ n) :
    (completeSimpleHypergraph n).EdgeDensityLe ((2 ^ n - 2) / n) := by
  intro X _
  have hexact := completeSimpleHypergraph_edgesIn_density_exact n X
  have hceil : 2 ^ n - 1 - n ≤ n * ((2 ^ n - 2) / n) := by
    have hdm := Nat.div_add_mod (2 ^ n - 2) n
    have hmod : (2 ^ n - 2) % n < n := Nat.mod_lt _ (by omega)
    have hpow : n + 1 ≤ 2 ^ n := nat_add_one_le_two_pow n
    omega
  have hmul :
      n * ((completeSimpleHypergraph n).edgesIn X).card ≤
        n * (((2 ^ n - 2) / n) * X.card) := by
    calc n * ((completeSimpleHypergraph n).edgesIn X).card
        ≤ X.card * (2 ^ n - 1 - n) := hexact
      _ ≤ X.card * (n * ((2 ^ n - 2) / n)) := Nat.mul_le_mul_left X.card hceil
      _ = n * (((2 ^ n - 2) / n) * X.card) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < n)

lemma two_mul_le_two_pow_pred (n : ℕ) (hn : 5 ≤ n) : 2 * n ≤ 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [hsub, pow_succ]
    omega

/-- Strict violation arithmetic for all `n ≥ 4`:
`2 * ⌈ed(H_n)⌉ + 1 = 2 * ⌊(2^n - 2) / n⌋ + 1 < 2^(n - 1) = AT(p_{H_n})`. -/
lemma completeSimple_bound_lt_pow (n : ℕ) (hn : 4 ≤ n) :
    2 * ((2 ^ n - 2) / n) + 1 < 2 ^ (n - 1) := by
  by_cases hn4 : n = 4
  · subst hn4; decide
  · have hn5 : 5 ≤ n := by omega
    have h2n : 2 * n ≤ 2 ^ (n - 1) := two_mul_le_two_pow_pred n hn5
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      have h1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ, mul_comm]
    have hdiv : n * ((2 ^ n - 2) / n) ≤ 2 ^ n - 2 := Nat.mul_div_le (2 ^ n - 2) n
    have hmul : n * (2 * ((2 ^ n - 2) / n) + 1) ≤ n * (2 ^ (n - 1) - 1) := by
      have hstep1 : n * (2 * ((2 ^ n - 2) / n) + 1) ≤ 2 * (2 ^ n - 2) + n := by
        have : n * (2 * ((2 ^ n - 2) / n) + 1) = 2 * (n * ((2 ^ n - 2) / n)) + n := by ring
        omega
      have h5 : 5 * 2 ^ (n - 1) ≤ n * 2 ^ (n - 1) := Nat.mul_le_mul_right _ hn5
      have hsub : n * (2 ^ (n - 1) - 1) = n * 2 ^ (n - 1) - n := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      rw [hsub]
      omega
    have hle : 2 * ((2 ^ n - 2) / n) + 1 ≤ 2 ^ (n - 1) - 1 :=
      Nat.le_of_mul_le_mul_left hmul (by omega : 0 < n)
    omega

lemma AlonTarsiGt.mono {V F : Type*} [CommRing F] {p : MvPolynomial V F} {B₁ B₂ : ℕ}
    (h : AlonTarsiGt p B₂) (hle : B₁ ≤ B₂) : AlonTarsiGt p B₁ :=
  ⟨h.1, fun m hm => let ⟨v, hv⟩ := h.2 m hm; ⟨v, le_trans hle hv⟩⟩

/-- **Theorem 3 (All-`n ≥ 4` Complete Simple Hypergraph Disproof in Char 2):**
For EVERY `n ≥ 4`, EVERY field `F` of characteristic 2, and ANY nonzero `c : Fin n → F`,
the complete simple hypergraph `H_n` has `|E(H_n)| = 2^n - 1 - n`, exact ceiling edge density
`k_n = ⌈(2^n - 1 - n) / n⌉ = ⌊(2^n - 2) / n⌋` (Lean natural-number division `(2 ^ n - 2) / n`),
and strictly violates Conjecture 4: `2 * k_n + 1 < 2^(n - 1) = AT(p_{H_n})`. -/
theorem theorem3_completeSimple_disproof_all_n
    (n : ℕ) (hn : 4 ≤ n) {F : Type*} [Field F] [CharP F 2]
    (c : Fin n → F) (hc : ∀ i, c i ≠ 0) :
    let H := completeSimpleHypergraph n
    let a := completeSimpleCoeffs n c hc
    let k := (2 ^ n - 2) / n
    H.IsSimple ∧
      (H.edgesIn Finset.univ).card = 2 ^ n - 1 - n ∧
      H.EdgeDensityLe k ∧
      2 * k + 1 < 2 ^ (n - 1) ∧
      AlonTarsiGt a.poly (2 * k + 1) ∧
      alonTarsiNumber a.poly = 2 ^ (n - 1) := by
  intro H a k
  rcases theorem3_completeSimple_alonTarsiGt n (by omega) c hc with ⟨hsimp, hgt, heq⟩
  have hlt : 2 * k + 1 < 2 ^ (n - 1) := completeSimple_bound_lt_pow n hn
  have hgt' : AlonTarsiGt a.poly (2 * k + 1) := hgt.mono (by omega)
  exact ⟨hsimp, completeSimpleHypergraph_edgesIn_univ_card n,
    completeSimpleHypergraph_edgeDensityLe n (by omega), hlt, hgt', heq⟩

/-- Existence of `n` distinct nonzero elements in `GF(2^m)` whenever `n < 2^m`. -/
theorem exists_inj_nonzero_GF2_pow (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (hn : n < 2 ^ m) :
    letI : Fact (Nat.Prime 2) := ⟨by decide⟩
    ∃ c : Fin n → GaloisField 2 m, (∀ i, c i ≠ 0) ∧ Function.Injective c := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hcard : Nat.card (GaloisField 2 m) = 2 ^ m :=
    GaloisField.card 2 m (by omega)
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have : Finite (GaloisField 2 m) := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype (GaloisField 2 m) := Fintype.ofFinite _
  have hfcard : Fintype.card (GaloisField 2 m) = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card]; exact hcard
  have herase : (Finset.univ.erase (0 : GaloisField 2 m)).card = 2 ^ m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hfcard]
  have hsub : n ≤ (Finset.univ.erase (0 : GaloisField 2 m)).card := by omega
  rcases Finset.exists_subset_card_eq hsub with ⟨s, hs_sub, hs_card⟩
  let e : Fin n ≃ s := (Fintype.equivFinOfCardEq (by simpa using hs_card)).symm
  refine ⟨fun i => (e i).val, ?_, ?_⟩
  · intro i
    exact (Finset.mem_erase.mp (hs_sub (e i).property)).1
  · intro i j hij
    exact e.injective (Subtype.ext hij)

/-- **Theorem 3 (Concrete Fully-Unbalanced `H_4` over `GF(8) = GaloisField 2 3`):** -/
theorem theorem3_H4_GF8_fullyUnbalanced :
    letI : Fact (Nat.Prime 2) := ⟨by decide⟩
    ∃ (c : Fin 4 → GaloisField 2 3) (hc : ∀ i, c i ≠ 0),
      let H := completeSimpleHypergraph 4
      let a := completeSimpleCoeffs 4 c hc
      H.IsSimple ∧
        H.EdgeDensityLe 3 ∧
        a.IsFullyUnbalanced ∧
        AlonTarsiGt a.poly 7 ∧
        alonTarsiNumber a.poly = 8 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  rcases exists_inj_nonzero_GF2_pow 3 (by decide) 4 (by decide) with ⟨c, hc, hinj⟩
  exact ⟨c, hc, theorem3_H4_fullyUnbalanced c hc hinj⟩

/-! ## Section 5: Closed Conjecture Predicates & Direct Negations (Conjecture 4 & Conjecture 28) -/

/-- **Conjecture 4** (`\label{conj:1}` of `arXiv:2501.00157`, EJC 33(3) #P3.74) over a field `F`:
every finite loop-free hypergraph `H` with `ed(H) ≤ k` satisfies `AT(p_H) ≤ 2k + 1`
for every hypergraph polynomial `p_H` over `F`. -/
@[expose] def Conjecture4Over (F : Type*) [Field F] : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V]
    (H : Hypergraph V E) (a : HypergraphCoeffs H F) (k : ℕ),
    H.EdgeDensityLe k → ¬ AlonTarsiGt a.poly (2 * k + 1)

/-- **Conjecture 4 restricted to simple hypergraphs** over a field `F`. -/
@[expose] def SimpleConjecture4Over (F : Type*) [Field F] : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V]
    (H : Hypergraph V E) (a : HypergraphCoeffs H F) (k : ℕ),
    H.IsSimple → H.EdgeDensityLe k → ¬ AlonTarsiGt a.poly (2 * k + 1)

/-- **Conjecture 28** (`\label{conj:weak}`, fully unbalanced) over a field `F`:
every finite loop-free hypergraph `H` with `ed(H) ≤ k` satisfies `AT(p_H) ≤ 2k + 1`
for every fully unbalanced hypergraph polynomial `p_H` over `F`. -/
@[expose] def Conjecture28Over (F : Type*) [Field F] : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V]
    (H : Hypergraph V E) (a : HypergraphCoeffs H F) (k : ℕ),
    a.IsFullyUnbalanced → H.EdgeDensityLe k → ¬ AlonTarsiGt a.poly (2 * k + 1)

/-- **Conjecture 28 restricted to simple hypergraphs** over a field `F`. -/
@[expose] def SimpleConjecture28Over (F : Type*) [Field F] : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V]
    (H : Hypergraph V E) (a : HypergraphCoeffs H F) (k : ℕ),
    H.IsSimple → a.IsFullyUnbalanced → H.EdgeDensityLe k → ¬ AlonTarsiGt a.poly (2 * k + 1)

lemma exists_two_ne_zero_of_three_le_card {F : Type*} [Fintype F] [Zero F]
    (hcard : 3 ≤ Fintype.card F) :
    ∃ c₁ c₂ : F, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ c₁ ≠ c₂ := by
  classical
  have herase : 2 ≤ (Finset.univ.erase (0 : F)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  rcases Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase (0 : F)).card) with
    ⟨c₁, hc₁, c₂, hc₂, hne⟩
  exact ⟨c₁, c₂, (Finset.mem_erase.mp hc₁).1, (Finset.mem_erase.mp hc₂).1, hne⟩

/-- **Direct Disproof of Simple Conjecture 4 in Every Positive Characteristic:** -/
theorem not_simpleConjecture4_charP
    (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] :
    ¬ SimpleConjecture4Over F := by
  intro hconj
  rcases theorem2_universal_simple_disproof p (F := F) 3 with ⟨s, hs, a, hsimp, hed, hgt⟩
  exact hconj (Vps p s) (Fin s → ZMod p) (Hps p s hs) a 1 hsimp hed hgt

/-- **Direct Disproof of Conjecture 4 in Every Positive Characteristic:** -/
theorem not_conjecture4_charP
    (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] :
    ¬ Conjecture4Over F := by
  intro hconj
  exact not_simpleConjecture4_charP p F (fun V E _ _ _ H a k _ hed => hconj V E H a k hed)

/-- **Direct Disproof of Simple Conjecture 28 in Every Positive Characteristic (`|F| ≥ 3`):** -/
theorem not_simpleConjecture28_charP
    (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p]
    (h2 : ∃ c₁ c₂ : F, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ c₁ ≠ c₂) :
    ¬ SimpleConjecture28Over F := by
  intro hconj
  rcases h2 with ⟨c₁, c₂, hc₁, hc₂, hneq⟩
  rcases theorem2_universal_simple_fullyUnbalanced p (F := F) c₁ c₂ hc₁ hc₂ hneq 3 with
    ⟨s, hs, a, hsimp, hed, hunbal, hgt⟩
  exact hconj (Vps p s) (Fin s → ZMod p) (Hps p s hs) a 1 hsimp hunbal hed hgt

/-- **Direct Disproof of Simple Conjecture 28 over Any Finite Field of Size `≥ 3`:** -/
theorem not_simpleConjecture28_charP_of_card
    (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F] [CharP F p]
    (hcard : 3 ≤ Fintype.card F) :
    ¬ SimpleConjecture28Over F :=
  not_simpleConjecture28_charP p F (exists_two_ne_zero_of_three_le_card hcard)

/-- **Direct Disproof of Conjecture 28 in Every Positive Characteristic (`|F| ≥ 3`):** -/
theorem not_conjecture28_charP
    (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p]
    (h2 : ∃ c₁ c₂ : F, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ c₁ ≠ c₂) :
    ¬ Conjecture28Over F := by
  intro hconj
  exact not_simpleConjecture28_charP p F h2
    (fun V E _ _ _ H a k _ hunbal hed => hconj V E H a k hunbal hed)

/-- Over `ZMod 2`, no loop-free hypergraph with a nonempty edge set admits a
fully unbalanced coefficient assignment (since `(ZMod 2)ˣ = {1}`). -/
theorem not_isFullyUnbalanced_ZMod2
    {V E : Type*} (H : Hypergraph V E) (a : HypergraphCoeffs H (ZMod 2))
    (hne : Nonempty E) :
    ¬ a.IsFullyUnbalanced := by
  intro hunbal
  rcases hne with ⟨e⟩
  rcases hunbal e with ⟨u, hu, v, hv, hne_uv⟩
  have h1 : a.coeff e u = 1 := by
    rcases zmod2_eq_zero_or_one (a.coeff e u) with h0 | h1
    · exact absurd h0 (a.coeff_ne_zero e u hu)
    · exact h1
  have h2 : a.coeff e v = 1 := by
    rcases zmod2_eq_zero_or_one (a.coeff e v) with h0 | h1
    · exact absurd h0 (a.coeff_ne_zero e v hv)
    · exact h1
  exact hne_uv (h1.trans h2.symm)

/-- **Vacuity of Conjecture 28 over `F₂ = ZMod 2`:**
For nonempty `E`, no polynomial is fully unbalanced; for empty `E`, `a.poly = 1` has
only the zero monomial. Hence `Conjecture28Over (ZMod 2)` holds vacuously. -/
theorem conjecture28_vacuous_F2 : Conjecture28Over (ZMod 2) := by
  intro V E _ _ _ H a k hunbal _ hgt
  by_cases hE : Nonempty E
  · exact not_isFullyUnbalanced_ZMod2 H a hE hunbal
  · have : IsEmpty E := not_nonempty_iff.mp hE
    have hpoly : a.poly = 1 := by
      unfold HypergraphCoeffs.poly
      simp
    have h0 : (0 : V →₀ ℕ) ∈ a.poly.support := by
      rw [hpoly, MvPolynomial.support_one]
      exact Finset.mem_singleton_self 0
    rcases hgt.2 0 h0 with ⟨v, hv⟩
    simp at hv

theorem simpleConjecture28_vacuous_F2 : SimpleConjecture28Over (ZMod 2) :=
  fun V E _ _ _ H a k _ hunbal hed => conjecture28_vacuous_F2 V E H a k hunbal hed

/-! ## Section 6: Universal Minimality Theorems (Arbitrary Field, Arbitrary Characteristic) -/

lemma HypergraphCoeffs.monomial_le_card_edges
    {V E F : Type*} [Fintype E] [CommRing F]
    {H : Hypergraph V E} (a : HypergraphCoeffs H F)
    {m : V →₀ ℕ} (hm : m ∈ a.poly.support) (v : V) :
    m v ≤ Fintype.card E := by
  have hw := a.poly_isHomogeneous (MvPolynomial.mem_support_iff.mp hm)
  rw [Finsupp.weight_apply] at hw
  have hsum : m.sum (fun _ e => e) = Fintype.card E := by simpa using hw
  by_cases hv : v ∈ m.support
  · calc m v ≤ ∑ w ∈ m.support, m w := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv
      _ = m.sum (fun _ e => e) := rfl
      _ = Fintype.card E := hsum
  · rw [Finsupp.notMem_support_iff.mp hv]
    exact Nat.zero_le _

/-- **True Minimality Theorem 1 (`|V| < 3` or `|E| < 3`):**
Over EVERY field `F` (of arbitrary characteristic), NO loop-free hypergraph with `|V| < 3`
or `|E| < 3` can violate Conjecture 4. Thus `(x₀ + x₁ + 2x₂)³` over `ZMod 3`
(`|V| = 3, |E| = 3`) is strictly minimal in both vertex count and edge count simultaneously. -/
theorem no_counterexample_small_V_or_E
    {V E F : Type*} [Fintype V] [Fintype E] [DecidableEq V] [Field F]
    (H : Hypergraph V E) (a : HypergraphCoeffs H F) (k : ℕ)
    (hed : H.EdgeDensityLe k)
    (hsmall : Fintype.card V < 3 ∨ Fintype.card E < 3) :
    ¬ AlonTarsiGt a.poly (2 * k + 1) := by
  intro hgt
  rcases MvPolynomial.support_nonempty.mpr hgt.1 with ⟨m, hm⟩
  rcases hgt.2 m hm with ⟨v, hv⟩
  have hleE : m v ≤ Fintype.card E := a.monomial_le_card_edges hm v
  have hposE : 1 ≤ Fintype.card E := by omega
  have hneE : Nonempty E := Fintype.card_pos_iff.mp (by omega)
  rcases hneE with ⟨e₀⟩
  have hVge2 : 2 ≤ Fintype.card V :=
    le_trans (H.card_ge_two e₀) (by simpa using Finset.card_le_univ (H.edge e₀))
  have hVne : (Finset.univ : Finset V).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  have hed_univ : Fintype.card E ≤ k * Fintype.card V := by
    have h := hed Finset.univ hVne
    have huniv : H.edgesIn Finset.univ = Finset.univ := by
      ext e; simp [Hypergraph.edgesIn]
    rw [huniv, Finset.card_univ, Finset.card_univ] at h
    exact h
  rcases hsmall with hVlt | hElt
  · have hVeq2 : Fintype.card V = 2 := by omega
    rw [hVeq2] at hed_univ
    omega
  · have hkpos : 1 ≤ k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this
      simp at hed_univ
      omega
    omega

lemma HypergraphCoeffs.linearForm_support_mem
    {V E F : Type*} [CommRing F]
    {H : Hypergraph V E} (a : HypergraphCoeffs H F) (e : E)
    {m : V →₀ ℕ} (hm : m ∈ (a.linearForm e).support) :
    ∃ w ∈ H.edge e, m = Finsupp.single w 1 := by
  classical
  unfold HypergraphCoeffs.linearForm at hm
  have hsub := MvPolynomial.support_sum hm
  rw [Finset.mem_biUnion] at hsub
  rcases hsub with ⟨w, hw, hwm⟩
  rw [show C (a.coeff e w) * (X w : MvPolynomial V F) =
      MvPolynomial.monomial (Finsupp.single w 1) (a.coeff e w) by
        rw [← pow_one (X w), MvPolynomial.C_mul_X_pow_eq_monomial]] at hwm
  exact ⟨w, hw, Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hwm)⟩

lemma HypergraphCoeffs.prod_linearForm_monomial_le_deg
    {V E F : Type*} [DecidableEq V] [CommRing F]
    {H : Hypergraph V E} (a : HypergraphCoeffs H F) (s : Finset E) :
    ∀ m ∈ (∏ e ∈ s, a.linearForm e).support, ∀ v : V,
      m v ≤ (s.filter (fun e => v ∈ H.edge e)).card := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro m hm v
    rw [Finset.prod_empty] at hm
    have hm' : m ∈ (MvPolynomial.monomial (0 : V →₀ ℕ) (1 : F)).support := by
      simpa [MvPolynomial.monomial_zero'] using hm
    have hm0 : m = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')
    subst hm0
    simp
  | insert e s he ih =>
    intro m hm v
    rw [Finset.prod_insert he] at hm
    have hmul := MvPolynomial.support_mul _ _ hm
    rw [Finset.mem_add] at hmul
    rcases hmul with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    rcases a.linearForm_support_mem e hm₁ with ⟨w, hw, rfl⟩
    have ih₂ := ih m₂ hm₂ v
    rw [Finset.filter_insert]
    by_cases hv : v ∈ H.edge e
    · have he_not : e ∉ s.filter (fun e => v ∈ H.edge e) := by
        intro h; exact he (Finset.mem_filter.mp h).1
      simp only [hv, ↓reduceIte]
      rw [Finset.card_insert_of_notMem he_not]
      have h1 : (Finsupp.single w 1) v ≤ 1 := by
        by_cases hwv : w = v
        · subst hwv; simp
        · rw [Finsupp.single_eq_of_ne (Ne.symm hwv)]; exact Nat.zero_le 1
      rw [add_apply]
      omega
    · simp only [hv, ↓reduceIte]
      have hwv : w ≠ v := fun heq => hv (heq ▸ hw)
      rw [add_apply, Finsupp.single_eq_of_ne (Ne.symm hwv), zero_add]
      exact ih₂

lemma HypergraphCoeffs.monomial_le_vertex_deg
    {V E F : Type*} [Fintype E] [DecidableEq V] [CommRing F]
    {H : Hypergraph V E} (a : HypergraphCoeffs H F)
    {m : V →₀ ℕ} (hm : m ∈ a.poly.support) (v : V) :
    m v ≤ (Finset.univ.filter (fun e : E => v ∈ H.edge e)).card :=
  a.prod_linearForm_monomial_le_deg Finset.univ m hm v

lemma finsupp_eq_single_of_sum_eq {V : Type*} {m : V →₀ ℕ} {v : V} {d : ℕ}
    (hsum : m.sum (fun _ e => e) = d) (hle : d ≤ m v) :
    m = Finsupp.single v d := by
  classical
  ext w
  by_cases hw : w = v
  · rw [hw, Finsupp.single_eq_same]
    by_cases hv : v ∈ m.support
    · have hle' : m v ≤ d := by
        calc m v ≤ ∑ u ∈ m.support, m u := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv
          _ = d := hsum
      omega
    · have hv0 : m v = 0 := Finsupp.notMem_support_iff.mp hv
      omega
  · rw [Finsupp.single_eq_of_ne hw]
    by_contra hne0
    have hw_mem : w ∈ m.support := Finsupp.mem_support_iff.mpr hne0
    have hv_mem : v ∈ m.support := by
      rw [Finsupp.mem_support_iff]
      intro h0
      have hd0 : d = 0 := by omega
      have hge : 1 ≤ m w := Nat.pos_of_ne_zero hne0
      have hle' : m w ≤ d := by
        calc m w ≤ ∑ u ∈ m.support, m u := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hw_mem
          _ = d := hsum
      omega
    have hpair : ({v, w} : Finset V) ⊆ m.support := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    have hsum_ge : m v + m w ≤ d := by
      calc m v + m w = ∑ u ∈ ({v, w} : Finset V), m u := by
            rw [Finset.sum_pair (Ne.symm hw)]
        _ ≤ ∑ u ∈ m.support, m u :=
            Finset.sum_le_sum_of_subset_of_nonneg hpair (fun _ _ _ => Nat.zero_le _)
        _ = d := hsum
    omega

/-- **True Vertex-Minimality Theorem 2 (No Simple Counterexample on `|V| ≤ 3`):**
Over EVERY field `F` (of arbitrary characteristic), NO **simple** loop-free hypergraph
on `|V| ≤ 3` vertices can violate Conjecture 4. Thus the complete simple hypergraph `H_4`
on `|V| = 4` vertices is strictly vertex-minimal among all simple counterexamples. -/
theorem no_simple_counterexample_cardV_le_three
    {V E F : Type*} [Fintype V] [Fintype E] [DecidableEq V] [Field F]
    (H : Hypergraph V E) (a : HypergraphCoeffs H F) (k : ℕ)
    (hsimp : H.IsSimple) (hed : H.EdgeDensityLe k)
    (hV : Fintype.card V ≤ 3) :
    ¬ AlonTarsiGt a.poly (2 * k + 1) := by
  classical
  by_cases hsmall : Fintype.card V < 3 ∨ Fintype.card E < 3
  · exact no_counterexample_small_V_or_E H a k hed hsmall
  push Not at hsmall
  have hV3 : Fintype.card V = 3 := by omega
  have hEge3 : 3 ≤ Fintype.card E := hsmall.2
  have hEle4 : Fintype.card E ≤ 4 := by
    let φV : V ≃ Fin 3 := Fintype.equivFinOfCardEq hV3
    let f : E → {s : Finset (Fin 3) // 2 ≤ s.card} :=
      fun e => ⟨(H.edge e).map φV.toEmbedding, by simpa using H.card_ge_two e⟩
    have hf : Function.Injective f := by
      intro e₁ e₂ h
      have hmap : (H.edge e₁).map φV.toEmbedding = (H.edge e₂).map φV.toEmbedding :=
        congrArg Subtype.val h
      have hedge : H.edge e₁ = H.edge e₂ := by
        ext v
        have hv := Finset.ext_iff.mp hmap (φV v)
        simpa using hv
      exact hsimp hedge
    have hcard4 : Fintype.card {s : Finset (Fin 3) // 2 ≤ s.card} = 4 := by decide
    exact (Fintype.card_le_of_injective f hf).trans hcard4.le
  intro hgt
  rcases MvPolynomial.support_nonempty.mpr hgt.1 with ⟨m₀, hm₀⟩
  rcases hgt.2 m₀ hm₀ with ⟨v₀, hv₀⟩
  have h2k1_le : 2 * k + 1 ≤ Fintype.card E := le_trans hv₀ (a.monomial_le_card_edges hm₀ v₀)
  have hVne : (Finset.univ : Finset V).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  have hed_univ : Fintype.card E ≤ k * 3 := by
    have h := hed Finset.univ hVne
    have huniv : H.edgesIn Finset.univ = Finset.univ := by
      ext e; simp [Hypergraph.edgesIn]
    rw [huniv, Finset.card_univ, Finset.card_univ, hV3] at h
    exact h
  have hE3 : Fintype.card E = 3 := by omega
  have hk1 : k = 1 := by omega
  subst hk1
  by_cases huniv_mem : ∃ e₃ : E, H.edge e₃ = Finset.univ
  · rcases huniv_mem with ⟨e₃, he₃⟩
    have hE2 : (Finset.univ.erase e₃).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hE3]
    rcases Finset.card_eq_two.mp hE2 with ⟨e₁, e₂, he₁₂, herase_eq⟩
    have he₁₃ : e₁ ≠ e₃ := by
      have : e₁ ∈ Finset.univ.erase e₃ := herase_eq ▸ Finset.mem_insert_self e₁ {e₂}
      exact (Finset.mem_erase.mp this).1
    have he₂₃ : e₂ ≠ e₃ := by
      have : e₂ ∈ Finset.univ.erase e₃ := herase_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂)
      exact (Finset.mem_erase.mp this).1
    have hedge_card2 : ∀ e : E, e ≠ e₃ → (H.edge e).card = 2 := by
      intro e he
      have hne : H.edge e ≠ Finset.univ := fun h => he (hsimp (h.trans he₃.symm))
      have hlt : (H.edge e).card < 3 := by
        have hss : H.edge e ⊂ Finset.univ := (Finset.subset_univ _).ssubset_of_ne hne
        have := Finset.card_lt_card hss
        rw [Finset.card_univ, hV3] at this
        exact this
      have hge := H.card_ge_two e
      omega
    have hc1 : (Finset.univ \ H.edge e₁).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hV3, hedge_card2 e₁ he₁₃]
    have hc2 : (Finset.univ \ H.edge e₂).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hV3, hedge_card2 e₂ he₂₃]
    rcases Finset.card_eq_one.mp hc1 with ⟨z, hz_eq⟩
    rcases Finset.card_eq_one.mp hc2 with ⟨y, hy_eq⟩
    have hmem_e₁ : ∀ v : V, v ∈ H.edge e₁ ↔ v ≠ z := by
      intro v
      have hiff : v ∈ Finset.univ \ H.edge e₁ ↔ v = z := by rw [hz_eq, Finset.mem_singleton]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hiff
      tauto
    have hmem_e₂ : ∀ v : V, v ∈ H.edge e₂ ↔ v ≠ y := by
      intro v
      have hiff : v ∈ Finset.univ \ H.edge e₂ ↔ v = y := by rw [hy_eq, Finset.mem_singleton]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hiff
      tauto
    have hyz : y ≠ z := by
      intro hyz_eq
      apply he₁₂
      apply hsimp
      ext v
      rw [hmem_e₁, hmem_e₂, hyz_eq]
    let f : V → Polynomial F := fun v =>
      if v = y then Polynomial.X else if v = z then 1 else 0
    let φ : MvPolynomial V F →+* Polynomial F := MvPolynomial.eval₂Hom Polynomial.C f
    have hφ_lin : ∀ e : E, φ (a.linearForm e) = ∑ v ∈ H.edge e, Polynomial.C (a.coeff e v) * f v := by
      intro e
      unfold HypergraphCoeffs.linearForm
      rw [map_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      simp [φ]
    have hφ1 : φ (a.linearForm e₁) = Polynomial.C (a.coeff e₁ y) * Polynomial.X := by
      rw [hφ_lin]
      have hy1 : y ∈ H.edge e₁ := (hmem_e₁ y).mpr hyz
      rw [Finset.sum_eq_single y]
      · simp [f]
      · intro v hv hvy
        have hvz : v ≠ z := (hmem_e₁ v).mp hv
        simp [f, hvy, hvz]
      · intro hy; exact absurd hy1 hy
    have hφ2 : φ (a.linearForm e₂) = Polynomial.C (a.coeff e₂ z) := by
      rw [hφ_lin]
      have hz2 : z ∈ H.edge e₂ := (hmem_e₂ z).mpr (Ne.symm hyz)
      rw [Finset.sum_eq_single z]
      · simp [f, Ne.symm hyz]
      · intro v hv hvz
        have hvy : v ≠ y := (hmem_e₂ v).mp hv
        simp [f, hvy, hvz]
      · intro hz; exact absurd hz2 hz
    have hφ3 : φ (a.linearForm e₃) =
        Polynomial.C (a.coeff e₃ y) * Polynomial.X + Polynomial.C (a.coeff e₃ z) := by
      rw [hφ_lin, he₃]
      have hsub : ({y, z} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hyz]
        simp [f, Ne.symm hyz]
      · intro v _ hv
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        simp [f, hv.1, hv.2]
    have hpoly_eq : a.poly = a.linearForm e₃ * (a.linearForm e₁ * a.linearForm e₂) := by
      unfold HypergraphCoeffs.poly
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₃), herase_eq,
        Finset.prod_pair he₁₂]
    have hφ_poly : φ a.poly =
        Polynomial.C (a.coeff e₃ y * a.coeff e₁ y * a.coeff e₂ z) * Polynomial.X ^ 2 +
        Polynomial.C (a.coeff e₃ z * a.coeff e₁ y * a.coeff e₂ z) * Polynomial.X := by
      rw [hpoly_eq, map_mul, map_mul, hφ3, hφ1, hφ2]
      simp only [map_mul]
      ring
    have hcoeff2_ne : (φ a.poly).coeff 2 ≠ 0 := by
      rw [hφ_poly, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X]
      simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by decide, add_zero]
      exact mul_ne_zero (mul_ne_zero
        (a.coeff_ne_zero e₃ y (by simp [he₃]))
        (a.coeff_ne_zero e₁ y ((hmem_e₁ y).mpr hyz)))
        (a.coeff_ne_zero e₂ z ((hmem_e₂ z).mpr (Ne.symm hyz)))
    have hcoeff2_zero : (φ a.poly).coeff 2 = 0 := by
      have hexp : a.poly = ∑ m ∈ a.poly.support, MvPolynomial.monomial m (a.poly.coeff m) :=
        a.poly.as_sum
      rw [hexp, map_sum, poly_finset_sum_coeff]
      refine Finset.sum_eq_zero (fun m hm => ?_)
      rcases hgt.2 m hm with ⟨v, hv⟩
      have hw := a.poly_isHomogeneous (MvPolynomial.mem_support_iff.mp hm)
      rw [Finsupp.weight_apply] at hw
      have hsum3 : m.sum (fun _ e => e) = 3 := by simpa [hE3] using hw
      have hm_single : m = Finsupp.single v 3 := finsupp_eq_single_of_sum_eq hsum3 (by omega)
      rw [hm_single]
      have hmon : φ (MvPolynomial.monomial (Finsupp.single v 3) (a.poly.coeff (Finsupp.single v 3))) =
          Polynomial.C (a.poly.coeff (Finsupp.single v 3)) * (f v) ^ 3 := by
        simp [φ, MvPolynomial.eval₂Hom_monomial]
      rw [hmon]
      dsimp [f]
      split_ifs
      · rw [Polynomial.coeff_C_mul_X_pow]; simp
      · simp
      · simp
    exact hcoeff2_ne hcoeff2_zero
  · push Not at huniv_mem
    have hdeg_le2 : ∀ v : V, (Finset.univ.filter (fun e : E => v ∈ H.edge e)).card ≤ 2 := by
      intro v
      have hcard_e : ∀ e : E, (H.edge e).card = 2 := by
        intro e
        have hlt : (H.edge e).card < 3 := by
          have hss : H.edge e ⊂ Finset.univ := (Finset.subset_univ _).ssubset_of_ne (huniv_mem e)
          have := Finset.card_lt_card hss
          rw [Finset.card_univ, hV3] at this
          exact this
        have hge := H.card_ge_two e
        omega
      let g : E → Finset V := fun e => (H.edge e).erase v
      have hsub : (Finset.univ.filter (fun e : E => v ∈ H.edge e)).image g ⊆
          (Finset.univ.erase v).image (fun w => ({w} : Finset V)) := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨e, he, rfl⟩
        have hv_mem : v ∈ H.edge e := (Finset.mem_filter.mp he).2
        have hc1 : ((H.edge e).erase v).card = 1 := by
          rw [Finset.card_erase_of_mem hv_mem, hcard_e e]
        rcases Finset.card_eq_one.mp hc1 with ⟨w, hw⟩
        have hw_ne : w ≠ v := by
          have : w ∈ (H.edge e).erase v := hw ▸ Finset.mem_singleton_self w
          exact (Finset.mem_erase.mp this).1
        refine Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hw_ne, Finset.mem_univ w⟩, hw.symm⟩
      have hinj : Set.InjOn g (Finset.univ.filter (fun e : E => v ∈ H.edge e)) := by
        intro e₁ he₁ e₂ he₂ hgeq
        have hv₁ : v ∈ H.edge e₁ := (Finset.mem_filter.mp he₁).2
        have hv₂ : v ∈ H.edge e₂ := (Finset.mem_filter.mp he₂).2
        apply hsimp
        have := congrArg (insert v) hgeq
        simpa [g, Finset.insert_erase hv₁, Finset.insert_erase hv₂] using this
      calc (Finset.univ.filter (fun e : E => v ∈ H.edge e)).card
          = ((Finset.univ.filter (fun e : E => v ∈ H.edge e)).image g).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((Finset.univ.erase v).image (fun w => ({w} : Finset V))).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ.erase v).card := Finset.card_image_le
        _ = 2 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hV3]
    have hle2 := a.monomial_le_vertex_deg hm₀ v₀
    have hdeg := hdeg_le2 v₀
    omega

/-! ## Section 7: Algebraic Disproof for `H_{3,2}` (`|V| = 9, |E| = 9`, simple, `ed = 1`, `{±1}` in char 3) -/

lemma support_X_pow_mul_ge {V F : Type*} [CommRing F]
    (v : V) (k : ℕ) (p : MvPolynomial V F) {m : V →₀ ℕ}
    (hm : m ∈ ((X v : MvPolynomial V F) ^ k * p).support) :
    k ≤ m v := by
  classical
  have hmul := MvPolynomial.support_mul _ _ hm
  rw [Finset.mem_add] at hmul
  rcases hmul with ⟨m₁, hm₁, m₂, _, rfl⟩
  rw [MvPolynomial.X_pow_eq_monomial] at hm₁
  have hm₁_eq : m₁ = Finsupp.single v k :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₁)
  subst hm₁_eq
  simp

lemma charThree_sub_pow_four {R : Type*} [CommRing R] [CharP R 3] (a b : R) :
    (a - b) ^ 4 = a ^ 3 * (a - b) - b ^ 3 * (a - b) := by
  have h3 : (3 : R) = 0 := CharP.cast_eq_zero R 3
  have hsub3 : (a - b) ^ 3 = a ^ 3 - b ^ 3 := by
    calc (a - b) ^ 3 = a ^ 3 - b ^ 3 - (3 : R) * (a ^ 2 * b - a * b ^ 2) := by ring
      _ = a ^ 3 - b ^ 3 := by rw [h3, zero_mul, sub_zero]
  calc (a - b) ^ 4 = (a - b) ^ 3 * (a - b) := by ring
    _ = (a ^ 3 - b ^ 3) * (a - b) := by rw [hsub3]
    _ = a ^ 3 * (a - b) - b ^ 3 * (a - b) := by ring

/-- **Theorem 2 (`H_{3,2}` Exact Algebraic Disproof in Every Characteristic-3 Field):**
`H_{3,2}` has `|V| = 9`, `|E| = 9`, is simple with `ed(H_{3,2}) = 1`, and over EVERY field `F`
of characteristic 3 satisfies `AT(p_{H_{3,2}}) > 3` (i.e. `4 ≤ AT(p_{H_{3,2}})`). -/
theorem theorem2_H32_alonTarsiGt
    {F : Type*} [Field F] [CharP F 3]
    (c : Fin 5 → F) (hc : ∀ i, c i ≠ 0) :
    let hs : 2 ≤ 2 := by decide
    let a := HpsCoeffs 3 2 hs c hc
    (Hps 3 2 hs).IsSimple ∧
      (Hps 3 2 hs).EdgeDensityLe 1 ∧
      AlonTarsiGt a.poly 3 ∧
      3 < alonTarsiNumber a.poly := by
  classical
  intro hs a
  let φ := ZMod.castHom (dvd_refl 3) F
  let L₀ : MvPolynomial (Vps 3 2) F := ∑ i : Fin 5, C (c i) * X (Sum.inl i)
  let S₀ : MvPolynomial (Vps 3 2) F := ∑ j : Fin 2, ∑ b : NZ 3, X (Sum.inr (j, b))
  let Y : Fin 2 → MvPolynomial (Vps 3 2) F :=
    fun j => ∑ b : NZ 3, C (φ b.val) * X (Sum.inr (j, b))
  have h3R : (3 : MvPolynomial (Vps 3 2) F) = 0 := CharP.cast_eq_zero _ 3
  let D₁ : MvPolynomial (Vps 3 2) F := -(Y 0 ^ 6) - (Y 1 ^ 3 - Y 0 ^ 2 * Y 1) ^ 2
  let D₀ : MvPolynomial (Vps 3 2) F := Y 0 ^ 2 * (Y 1 ^ 3 - Y 0 ^ 2 * Y 1) ^ 2
  have hfact : ∀ T : MvPolynomial (Vps 3 2) F,
      (∏ u : Fin 2 → ZMod 3, (T + ∑ j : Fin 2, C (φ (u j)) * Y j)) =
        T ^ 9 + D₁ * T ^ 3 + D₀ * T := by
    intro T
    let e2 : (Fin 2 → ZMod 3) ≃ ZMod 3 × ZMod 3 :=
      { toFun := fun u => (u 0, u 1)
        invFun := fun p i => if i = 0 then p.1 else p.2
        left_inv := fun u => by ext i; fin_cases i <;> rfl
        right_inv := fun p => by cases p; rfl }
    rw [Fintype.prod_equiv e2 _ (fun p : ZMod 3 × ZMod 3 =>
        T + C (φ p.1) * Y 0 + C (φ p.2) * Y 1) (fun u => by
          rw [Fin.sum_univ_two]; dsimp [e2]; ring)]
    rw [Fintype.prod_prod_type_right]
    have hinner : ∀ u₁ : ZMod 3,
        (∏ u₀ : ZMod 3, (T + C (φ u₀) * Y 0 + C (φ u₁) * Y 1)) =
          (T ^ 3 - Y 0 ^ 2 * T) + C (φ u₁) * (Y 1 ^ 3 - Y 0 ^ 2 * Y 1) := by
      intro u₁
      have hre : (∏ u₀ : ZMod 3, (T + C (φ u₀) * Y 0 + C (φ u₁) * Y 1)) =
          ∏ u₀ : ZMod 3, ((T + C (φ u₁) * Y 1) +
            ZMod.castHom (dvd_refl 3) (MvPolynomial (Vps 3 2) F) u₀ * Y 0) := by
        refine Finset.prod_congr rfl (fun u₀ _ => ?_)
        have hcast : C (φ u₀) = ZMod.castHom (dvd_refl 3) (MvPolynomial (Vps 3 2) F) u₀ :=
          zmod_ringHom_eq (C.comp φ) _ u₀
        rw [hcast]; ring
      rw [hre, prod_add_zmod_mul 3]
      have hpow3 : (T + C (φ u₁) * Y 1) ^ 3 = T ^ 3 + C (φ u₁) * Y 1 ^ 3 := by
        rw [add_pow_char, mul_pow, ← map_pow]
        have hu1 : (φ u₁) ^ 3 = φ u₁ := by
          simpa [φ] using castHom_pow_prime_pow (R := F) 3 1 u₁
        rw [hu1]
      rw [hpow3]
      ring
    simp_rw [hinner]
    have houter :
        (∏ u₁ : ZMod 3, ((T ^ 3 - Y 0 ^ 2 * T) + C (φ u₁) * (Y 1 ^ 3 - Y 0 ^ 2 * Y 1))) =
          ∏ u₁ : ZMod 3, ((T ^ 3 - Y 0 ^ 2 * T) +
            ZMod.castHom (dvd_refl 3) (MvPolynomial (Vps 3 2) F) u₁ *
              (Y 1 ^ 3 - Y 0 ^ 2 * Y 1)) := by
      refine Finset.prod_congr rfl (fun u₁ _ => ?_)
      have hcast : C (φ u₁) = ZMod.castHom (dvd_refl 3) (MvPolynomial (Vps 3 2) F) u₁ :=
        zmod_ringHom_eq (C.comp φ) _ u₁
      rw [hcast]
    rw [houter, prod_add_zmod_mul 3]
    have hcube : (T ^ 3 - Y 0 ^ 2 * T) ^ 3 = T ^ 9 - Y 0 ^ 6 * T ^ 3 := by
      calc (T ^ 3 - Y 0 ^ 2 * T) ^ 3
          = T ^ 9 - Y 0 ^ 6 * T ^ 3 -
              (3 : MvPolynomial (Vps 3 2) F) * (T ^ 7 * Y 0 ^ 2 - T ^ 5 * Y 0 ^ 4) := by ring
        _ = T ^ 9 - Y 0 ^ 6 * T ^ 3 := by rw [h3R, zero_mul, sub_zero]
    rw [hcube]
    dsimp [D₁, D₀]
    ring
  let nz1 : NZ 3 := ⟨1, by decide⟩
  let nz2 : NZ 3 := ⟨2, by decide⟩
  let u₀ : Vps 3 2 := Sum.inr (0, nz1)
  let v₀ : Vps 3 2 := Sum.inr (0, nz2)
  let u₁ : Vps 3 2 := Sum.inr (1, nz1)
  let v₁ : Vps 3 2 := Sum.inr (1, nz2)
  have hY_eq : ∀ j : Fin 2, Y j = X (Sum.inr (j, nz1)) - X (Sum.inr (j, nz2)) := by
    intro j
    have hpair : (Finset.univ : Finset (NZ 3)) = {nz1, nz2} := by decide
    have hne12 : nz1 ≠ nz2 := by decide
    dsimp [Y]
    rw [hpair, Finset.sum_pair hne12]
    have hφ1 : φ nz1.val = 1 := map_one φ
    have hφ2 : φ nz2.val = -1 := by
      have : (nz2.val : ZMod 3) = -1 := by decide
      rw [this, map_neg, map_one]
    rw [hφ1, hφ2, map_one, map_neg, map_one]
    ring
  have hY0 : Y 0 = X u₀ - X v₀ := hY_eq 0
  have hY1 : Y 1 = X u₁ - X v₁ := hY_eq 1
  have hD0_expand : D₀ = Y 0 ^ 4 * (Y 0 ^ 2 * Y 1 ^ 2 + Y 1 ^ 4) + Y 1 ^ 4 * (Y 0 ^ 2 * Y 1 ^ 2) := by
    dsimp [D₀]
    calc Y 0 ^ 2 * (Y 1 ^ 3 - Y 0 ^ 2 * Y 1) ^ 2
        = Y 0 ^ 4 * (Y 0 ^ 2 * Y 1 ^ 2 + Y 1 ^ 4) + Y 1 ^ 4 * (Y 0 ^ 2 * Y 1 ^ 2) -
            (3 : MvPolynomial (Vps 3 2) F) * (Y 0 ^ 4 * Y 1 ^ 4) := by ring
      _ = Y 0 ^ 4 * (Y 0 ^ 2 * Y 1 ^ 2 + Y 1 ^ 4) + Y 1 ^ 4 * (Y 0 ^ 2 * Y 1 ^ 2) := by
            rw [h3R, zero_mul, sub_zero]
  have hD0_bound : ∀ q : MvPolynomial (Vps 3 2) F, ∀ m ∈ (D₀ * q).support,
      ∃ v : Vps 3 2, 3 ≤ m v := by
    intro q m hm
    have h4_0 := charThree_sub_pow_four (X u₀ : MvPolynomial (Vps 3 2) F) (X v₀)
    have h4_1 := charThree_sub_pow_four (X u₁ : MvPolynomial (Vps 3 2) F) (X v₁)
    have hre :
        D₀ * q =
        (X u₀ ^ 3 * ((X u₀ - X v₀) * ((X u₀ - X v₀) ^ 2 * (X u₁ - X v₁) ^ 2 + (X u₁ - X v₁) ^ 4) * q) +
         X v₀ ^ 3 * (-(X u₀ - X v₀) * ((X u₀ - X v₀) ^ 2 * (X u₁ - X v₁) ^ 2 + (X u₁ - X v₁) ^ 4) * q)) +
        (X u₁ ^ 3 * ((X u₁ - X v₁) * ((X u₀ - X v₀) ^ 2 * (X u₁ - X v₁) ^ 2) * q) +
         X v₁ ^ 3 * (-(X u₁ - X v₁) * ((X u₀ - X v₀) ^ 2 * (X u₁ - X v₁) ^ 2) * q)) := by
      rw [hD0_expand, hY0, hY1]
      calc ((X u₀ - X v₀) ^ 4 * ((X u₀ - X v₀) ^ 2 * (X u₁ - X v₁) ^ 2 + (X u₁ - X v₁) ^ 4) +
              (X u₁ - X v₁) ^ 4 * ((X u₀ - X v₀) ^ 2 * (X u₁ - X v₁) ^ 2)) * q
          = ((X u₀ ^ 3 * (X u₀ - X v₀) - X v₀ ^ 3 * (X u₀ - X v₀)) *
                ((X u₀ - X v₀) ^ 2 * (X u₁ - X v₁) ^ 2 + (X u₁ - X v₁) ^ 4) +
              (X u₁ ^ 3 * (X u₁ - X v₁) - X v₁ ^ 3 * (X u₁ - X v₁)) *
                ((X u₀ - X v₀) ^ 2 * (X u₁ - X v₁) ^ 2)) * q := by
              rw [h4_0]; conv_lhs => arg 1; arg 2; arg 1; rw [h4_1]
        _ = _ := by ring
    rw [hre] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hA | hB
    · rcases Finset.mem_union.mp (MvPolynomial.support_add hA) with h1 | h2
      · exact ⟨u₀, support_X_pow_mul_ge u₀ 3 _ h1⟩
      · exact ⟨v₀, support_X_pow_mul_ge v₀ 3 _ h2⟩
    · rcases Finset.mem_union.mp (MvPolynomial.support_add hB) with h3 | h4
      · exact ⟨u₁, support_X_pow_mul_ge u₁ 3 _ h3⟩
      · exact ⟨v₁, support_X_pow_mul_ge v₁ 3 _ h4⟩
  have hY_R : ∀ j : Fin 2, IsRightOnly (Y j) := fun j =>
    isRightOnly_sum _ _ (fun b _ => (isRightOnly_C _).mul (isRightOnly_X_inr _))
  have hY_H : ∀ j : Fin 2, (Y j).IsHomogeneous 1 := fun j =>
    MvPolynomial.IsHomogeneous.sum _ _ _ (fun b _ => by
      simpa using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ _))
  have hS₀_R : IsRightOnly S₀ :=
    isRightOnly_sum _ _ (fun j _ => isRightOnly_sum _ _ (fun b _ => isRightOnly_X_inr _))
  have hS₀_H : S₀.IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ (fun j _ =>
      MvPolynomial.IsHomogeneous.sum _ _ _ (fun b _ => MvPolynomial.isHomogeneous_X _ _))
  have hD₁_R : IsRightOnly D₁ :=
    ((hY_R 0).pow 6).neg.sub ((((hY_R 1).pow 3).sub (((hY_R 0).pow 2).mul (hY_R 1))).pow 2)
  have hD₁_H : D₁.IsHomogeneous 6 := by
    have h1 : (Y 0 ^ 6).IsHomogeneous 6 := by simpa using (hY_H 0).pow 6
    have h2a : (Y 1 ^ 3).IsHomogeneous 3 := by simpa using (hY_H 1).pow 3
    have h2b : (Y 0 ^ 2 * Y 1).IsHomogeneous 3 := by simpa using ((hY_H 0).pow 2).mul (hY_H 1)
    have h2 : ((Y 1 ^ 3 - Y 0 ^ 2 * Y 1) ^ 2).IsHomogeneous 6 := by simpa using (h2a.sub h2b).pow 2
    exact h1.neg.sub h2
  have hD₀_R : IsRightOnly D₀ :=
    ((hY_R 0).pow 2).mul ((((hY_R 1).pow 3).sub (((hY_R 0).pow 2).mul (hY_R 1))).pow 2)
  have hD₀_H : D₀.IsHomogeneous 8 := by
    have h1 : (Y 0 ^ 2).IsHomogeneous 2 := by simpa using (hY_H 0).pow 2
    have h2a : (Y 1 ^ 3).IsHomogeneous 3 := by simpa using (hY_H 1).pow 3
    have h2b : (Y 0 ^ 2 * Y 1).IsHomogeneous 3 := by simpa using ((hY_H 0).pow 2).mul (hY_H 1)
    have h2 : ((Y 1 ^ 3 - Y 0 ^ 2 * Y 1) ^ 2).IsHomogeneous 6 := by simpa using (h2a.sub h2b).pow 2
    simpa using h1.mul h2
  have hpoly : a.poly =
      ((∑ i : Fin 5, C (c i ^ 9) * X (Sum.inl i) ^ 9) +
       (∑ i : Fin 5, D₁ * (C (c i ^ 3) * X (Sum.inl i) ^ 3))) +
      ((∑ i : Fin 5, D₀ * (C (c i) * X (Sum.inl i))) +
       (S₀ ^ 9 + D₁ * S₀ ^ 3 + D₀ * S₀)) := by
    have h1 : a.poly = (L₀ + S₀) ^ 9 + D₁ * (L₀ + S₀) ^ 3 + D₀ * (L₀ + S₀) := by
      unfold HypergraphCoeffs.poly
      simp_rw [show ∀ u, a.linearForm u =
          (L₀ + S₀) + ∑ j : Fin 2, C (φ (u j)) * Y j from fun u => by
        simpa [a, L₀, S₀, Y, φ] using HpsCoeffs_linearForm_eq 3 2 hs c hc u]
      exact hfact (L₀ + S₀)
    have hL9 : L₀ ^ 9 = ∑ i : Fin 5, C (c i ^ 9) * X (Sum.inl i) ^ 9 := by
      have h9eq : (9 : ℕ) = 3 ^ 2 := by decide
      rw [h9eq]
      dsimp only [L₀]
      rw [sum_pow_char_pow 3 2 (Finset.univ : Finset (Fin 5))
        (fun i => C (c i) * (X (Sum.inl i) : MvPolynomial (Vps 3 2) F))]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mul_pow, ← map_pow]
    have h9 : (L₀ + S₀) ^ 9 = (∑ i : Fin 5, C (c i ^ 9) * X (Sum.inl i) ^ 9) + S₀ ^ 9 := by
      have h9eq : (9 : ℕ) = 3 ^ 2 := by decide
      have hadd : (L₀ + S₀) ^ 9 = L₀ ^ 9 + S₀ ^ 9 := by
        rw [h9eq]; exact add_pow_char_pow L₀ S₀ 3 2
      rw [hadd, hL9]
    have hL3 : L₀ ^ 3 = ∑ i : Fin 5, C (c i ^ 3) * X (Sum.inl i) ^ 3 := by
      dsimp only [L₀]
      have hsum := sum_pow_char_pow 3 1 (Finset.univ : Finset (Fin 5))
        (fun i => C (c i) * (X (Sum.inl i) : MvPolynomial (Vps 3 2) F))
      simp only [pow_one] at hsum
      rw [hsum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mul_pow, ← map_pow]
    have h3 : (L₀ + S₀) ^ 3 = (∑ i : Fin 5, C (c i ^ 3) * X (Sum.inl i) ^ 3) + S₀ ^ 3 := by
      rw [add_pow_char L₀ S₀ 3, hL3]
    have hD1L : D₁ * (∑ i : Fin 5, C (c i ^ 3) * X (Sum.inl i) ^ 3) =
        ∑ i : Fin 5, D₁ * (C (c i ^ 3) * X (Sum.inl i) ^ 3) := Finset.mul_sum _ _ _
    have hD0L : D₀ * L₀ = ∑ i : Fin 5, D₀ * (C (c i) * X (Sum.inl i)) :=
      Finset.mul_sum Finset.univ (fun i : Fin 5 => C (c i) * X (Sum.inl i)) D₀
    rw [h1, h9, h3, mul_add, mul_add, hD1L, hD0L]
    abel
  have hATgt : AlonTarsiGt a.poly 3 := by
    refine ⟨a.poly_ne_zero, fun m hm => ?_⟩
    rw [hpoly] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hAB | hCD
    · rcases Finset.mem_union.mp (MvPolynomial.support_add hAB) with hA | hB
      · have h1 := MvPolynomial.support_sum hA
        rw [Finset.mem_biUnion] at h1
        rcases h1 with ⟨i, _, hi⟩
        rw [MvPolynomial.C_mul_X_pow_eq_monomial] at hi
        have hmeq : m = Finsupp.single (Sum.inl i) 9 :=
          Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hi)
        subst hmeq
        exact ⟨Sum.inl i, by simp⟩
      · have h1 := MvPolynomial.support_sum hB
        rw [Finset.mem_biUnion] at h1
        rcases h1 with ⟨i, _, hi⟩
        have hmul := MvPolynomial.support_mul _ _ hi
        rw [Finset.mem_add] at hmul
        rcases hmul with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
        rw [MvPolynomial.C_mul_X_pow_eq_monomial] at hm₂
        have hm₂_eq : m₂ = Finsupp.single (Sum.inl i) 3 :=
          Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₂)
        subst hm₂_eq
        exact ⟨Sum.inl i, by simp [hD₁_R m₁ hm₁ i]⟩
    · rcases Finset.mem_union.mp (MvPolynomial.support_add hCD) with hC | hD
      · have h1 := MvPolynomial.support_sum hC
        rw [Finset.mem_biUnion] at h1
        rcases h1 with ⟨i, _, hi⟩
        exact hD0_bound _ m hi
      · have hR : IsRightOnly (S₀ ^ 9 + D₁ * S₀ ^ 3 + D₀ * S₀) :=
          ((hS₀_R.pow 9).add (hD₁_R.mul (hS₀_R.pow 3))).add (hD₀_R.mul hS₀_R)
        have hH1 : (S₀ ^ 9).IsHomogeneous 9 := by simpa using hS₀_H.pow 9
        have hH2 : (D₁ * S₀ ^ 3).IsHomogeneous 9 := by simpa using hD₁_H.mul (by simpa using hS₀_H.pow 3)
        have hH3 : (D₀ * S₀).IsHomogeneous 9 := by simpa using hD₀_H.mul hS₀_H
        have hH : (S₀ ^ 9 + D₁ * S₀ ^ 3 + D₀ * S₀).IsHomogeneous 9 := (hH1.add hH2).add hH3
        have htot : m.sum (fun _ e => e) = 9 := by
          have hw := hH (MvPolynomial.mem_support_iff.mp hD)
          rw [Finsupp.weight_apply] at hw
          simpa using hw
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type] at htot
        have hl0 : (∑ i : Fin (3 ^ 2 - 2 * (3 - 1)), m (Sum.inl i)) = 0 :=
          Finset.sum_eq_zero (fun i _ => hR m hD i)
        rw [hl0, zero_add] at htot
        have hcard_y : Fintype.card (Fin 2 × NZ 3) = 4 := by
          rw [Fintype.card_prod, Fintype.card_fin, card_NZ]
        have hne_y : (Finset.univ : Finset (Fin 2 × NZ 3)).Nonempty :=
          Finset.card_pos.mp (by rw [Finset.card_univ, hcard_y]; decide)
        rcases Finset.exists_mem_eq_sup Finset.univ hne_y (fun y => m (Sum.inr y)) with ⟨y₀, _, hy₀⟩
        have hle_sum : (∑ y : Fin 2 × NZ 3, m (Sum.inr y)) ≤ 4 * m (Sum.inr y₀) := by
          calc ∑ y : Fin 2 × NZ 3, m (Sum.inr y)
              ≤ ∑ _y : Fin 2 × NZ 3, Finset.univ.sup (fun y => m (Sum.inr y)) :=
                Finset.sum_le_sum (fun y _ =>
                  Finset.le_sup (f := fun y : Fin 2 × NZ 3 => m (Sum.inr y)) (Finset.mem_univ y))
            _ = 4 * m (Sum.inr y₀) := by
                rw [Finset.sum_const, Finset.card_univ, hcard_y, smul_eq_mul, ← hy₀]
        exact ⟨Sum.inr y₀, by omega⟩
  exact ⟨Hps_isSimple 3 2 hs, Hps_edgeDensityLe 3 2 hs, hATgt,
    ((alonTarsiGt_iff_lt_alonTarsiNumber (by decide : 1 ≤ 3)).mp hATgt).2⟩

/-- **Theorem 2 (`H_{3,2}` Concrete `{+1, -1}` Fully-Unbalanced Simple `ed = 1` Counterexample over `ZMod 3`):**
9 vertices, 9 distinct edges, `ed = 1`, all coefficients in `{+1, -1} ⊆ ZMod 3`, fully unbalanced,
and `AT(p_{H_{3,2}}) > 3` (`4 ≤ AT`). -/
theorem theorem2_H32_ZMod3_pm1 :
    let hs : 2 ≤ 2 := by decide
    let c : Fin 5 → ZMod 3 := ![1, 2, 1, 1, 1]
    let hc : ∀ i : Fin 5, c i ≠ 0 := by intro i; fin_cases i <;> decide
    let a := HpsCoeffs 3 2 hs c hc
    (Hps 3 2 hs).IsSimple ∧
      (Hps 3 2 hs).EdgeDensityLe 1 ∧
      a.IsFullyUnbalanced ∧
      AlonTarsiGt a.poly 3 ∧
      3 < alonTarsiNumber a.poly := by
  intro hs c hc a
  rcases theorem2_H32_alonTarsiGt (F := ZMod 3) c hc with ⟨hsimp, hed, hgt, hlt⟩
  have h01 : c ⟨0, by decide⟩ ≠ c ⟨1, by decide⟩ := by decide
  have hunbal : a.IsFullyUnbalanced := HpsCoeffs_isFullyUnbalanced 3 2 hs c hc h01
  exact ⟨hsimp, hed, hunbal, hgt, hlt⟩

end HypergraphAlonTarsi
