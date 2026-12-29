import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Disproof of the Hypergraph Alon–Tarsi Conjectures in Every Positive Characteristic

This file formally disproves **Conjecture 4** (`\label{conj:1}`) and **Conjecture 28**
(`\label{conj:weak}`, the weaker fully-unbalanced version) of
M. Anholcer, B. Bosek, G. Gutowski, M. Lasoń, J. Przybyło, O. Serra, M. Tuczyński, L. Vena,
and M. Zając, *"Alon–Tarsi for hypergraphs"*, `arXiv:2501.00157` (EJC 33(3), P3.74, 2026),
over every field of positive characteristic `p > 0`:

* **Theorem 1** (`theorem1_parallel_general`, `theorem1_parallel_fullyUnbalanced`,
  `theorem1_minimal_ZMod3`): Parallel-edge family with `ed(H) = 1` and `AT(p_H) = p^r + 1 → ∞`
  over every field of characteristic `p > 0` (refuting Conjecture 4), and fully unbalanced
  whenever `|F| ≥ 3` (refuting Conjecture 28; note that Conjecture 28 is vacuous over `F₂`
  because `F₂ˣ = {1}`), including the strictly minimal counterexample `(x₀ + x₁ + 2x₂)³` over
  `ZMod 3` (`|V| = 3, |E| = 3`, fully unbalanced, `ed(H) = 1`, `AT = 4 > 3`).
* **Theorem 2** (`theorem2_Hps_monomial_bound`, `theorem2_Hps_alonTarsiGt`,
  `theorem2_universal_simple_disproof`, `theorem2_universal_simple_fullyUnbalanced`,
  `theorem2_Hps_s4_disproof`): Universal **simple** hypergraph family `H_{p,s}` with
  `ed(H_{p,s}) = 1`, `AT(p_{H_{p,s}}) ≥ 1 + ⌈p^s / (s*(p-1) + 1)⌉ → ∞` in every positive
  characteristic `p` (refuting Conjecture 4 for simple hypergraphs of edge density 1), and
  fully unbalanced whenever `|F| ≥ 3` (refuting Conjecture 28 for simple hypergraphs of edge
  density 1).
* **Theorem 3** (`moore_det_eq_prod_nonempty`, `theorem3_completeSimple_alonTarsiGt`,
  `theorem3_H4_ZMod2`, `theorem3_H4_fullyUnbalanced`): Complete simple hypergraph `H_n` in
  characteristic 2 via the Moore determinant identity, yielding `AT(p_{H_n}) = 2^(n-1)`, and
  in particular the vertex-minimal simple counterexample `H_4` (`|V| = 4, |E| = 11,
  ed(H_4) = 11/4 ≤ 3, AT(p_{H_4}) = 8 > 7 = 2⌈ed(H_4)⌉ + 1`), fully unbalanced whenever `F`
  has 4 distinct nonzero elements (e.g. `GF(8)`).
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
def Hypergraph.IsSimple {V E : Type*} (H : Hypergraph V E) : Prop :=
  Function.Injective H.edge

/-- The edges of `H` contained in a vertex subset `X ⊆ V`, counted with multiplicity. -/
def Hypergraph.edgesIn {V E : Type*} [Fintype E] [DecidableEq V]
    (H : Hypergraph V E) (X : Finset V) : Finset E :=
  Finset.univ.filter (fun e => H.edge e ⊆ X)

/-- `ed(H) ≤ k` (equivalently `⌈ed(H)⌉ ≤ k`): for every nonempty `X ⊆ V`, `|E(X)| ≤ k * |X|`. -/
def Hypergraph.EdgeDensityLe {V E : Type*} [Fintype E] [DecidableEq V]
    (H : Hypergraph V E) (k : ℕ) : Prop :=
  ∀ X : Finset V, X.Nonempty → (H.edgesIn X).card ≤ k * X.card

/-- A nonzero coefficient assignment `a_{e,v} ∈ Fˣ` (`v ∈ e`) defining a hypergraph polynomial. -/
structure HypergraphCoeffs {V E : Type*} (H : Hypergraph V E) (F : Type*) [Semiring F] where
  coeff : E → V → F
  coeff_ne_zero : ∀ e : E, ∀ v ∈ H.edge e, coeff e v ≠ 0

/-- The linear factor `∑_{v ∈ e} a_{e,v} x_v` for edge `e`. -/
noncomputable def HypergraphCoeffs.linearForm {V E F : Type*} [CommRing F]
    {H : Hypergraph V E} (a : HypergraphCoeffs H F) (e : E) : MvPolynomial V F :=
  ∑ v ∈ H.edge e, C (a.coeff e v) * X v

/-- The hypergraph polynomial `p_H(x) = ∏_{e ∈ E} (∑_{v ∈ e} a_{e,v} x_v)`. -/
noncomputable def HypergraphCoeffs.poly {V E F : Type*} [Fintype E] [CommRing F]
    {H : Hypergraph V E} (a : HypergraphCoeffs H F) : MvPolynomial V F :=
  ∏ e : E, a.linearForm e

/-- An edge `e` is *unbalanced* in `a` if not all its coefficients are equal
(Section 2, L158/L244 of `arXiv:2501.00157`). -/
def HypergraphCoeffs.IsEdgeUnbalanced {V E F : Type*} [Semiring F]
    {H : Hypergraph V E} (a : HypergraphCoeffs H F) (e : E) : Prop :=
  ∃ u ∈ H.edge e, ∃ v ∈ H.edge e, a.coeff e u ≠ a.coeff e v

/-- A hypergraph polynomial is *fully unbalanced* if every edge is unbalanced. -/
def HypergraphCoeffs.IsFullyUnbalanced {V E F : Type*} [Semiring F]
    {H : Hypergraph V E} (a : HypergraphCoeffs H F) : Prop :=
  ∀ e : E, a.IsEdgeUnbalanced e

/-- `AlonTarsiGt p B` asserts `p ≠ 0` and every nonzero monomial `m ∈ p.support` has some
variable `v` with exponent `m v ≥ B`, i.e., `AT(p) > B` (for homogeneous `p`). -/
def AlonTarsiGt {V F : Type*} [CommRing F] (p : MvPolynomial V F) (B : ℕ) : Prop :=
  p ≠ 0 ∧ ∀ m ∈ p.support, ∃ v : V, B ≤ m v

/-- The Alon–Tarsi number `AT(p) = 1 + min_{m ∈ supp(p)} max_{v ∈ V} m(v)`
(for a nonzero homogeneous polynomial `p`, where `S(p) = p.support`). -/
noncomputable def alonTarsiNumber {V F : Type*} [Fintype V] [CommRing F]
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
def parallelHypergraph (n : ℕ) (hn : 2 ≤ n) : Hypergraph (Fin n) (Fin n) where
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
def parallelCoeffs {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Semiring F]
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
def IsRightOnly {α β F : Type*} [CommRing F] (q : MvPolynomial (α ⊕ β) F) : Prop :=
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
def hpsMem (p s : ℕ) (u : Fin s → ZMod p) : Vps p s → Prop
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
def Hps (p s : ℕ) [Fact p.Prime] (hs : 2 ≤ s) : Hypergraph (Vps p s) (Fin s → ZMod p) where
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

/-- Hypergraph polynomial coefficients for `H_{p,s}` over any field `F` of characteristic `p`. -/
def HpsCoeffs (p s : ℕ) [Fact p.Prime] (hs : 2 ≤ s) {F : Type*} [Field F] [CharP F p]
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
def completeSimpleHypergraph (n : ℕ) :
    Hypergraph (Fin n) {e : Finset (Fin n) // 2 ≤ e.card} where
  edge e := e.val
  card_ge_two e := e.property

theorem completeSimpleHypergraph_isSimple (n : ℕ) :
    (completeSimpleHypergraph n).IsSimple :=
  Subtype.val_injective

/-- Coefficient assignment `c : Fin n → F` on `H_n` (variable scaling `y_i = c_i x_i`). -/
def completeSimpleCoeffs (n : ℕ) {F : Type*} [Semiring F]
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

end HypergraphAlonTarsi
