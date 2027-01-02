module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Nat.Prime.Defs

public section

/-!
# Positive-Characteristic Disproofs of Hypergraph Alon–Tarsi Conjectures for Simple Hypergraphs

This file states the four principal theorems formalized in `VyMath/hypergraph-alon-tarsi-charp`
for [Anholcer, Bosek, Gutowski, Lasoń, Przybyło, Serra, Tuczyński, Vena, and Zając,
*"Alon–Tarsi for hypergraphs"*, *Electron. J. Combin.* **33**(3) (2026), #P3.74,
doi:10.37236/15173, arXiv:2501.00157v2]:

- **Conjecture 4** (`\label{conj:1}`): For every finite loop-free hypergraph `H = (V, E)` and
  every hypergraph polynomial `p_H(x) = ∏_{e ∈ E} ∑_{v ∈ e} a_{e,v} x_v` (`a_{e,v} ∈ Fˣ`) over
  a field `F`, `AT(p_H) ≤ 2⌈ed(H)⌉ + 1`.
- **Conjecture 28** (`\label{conj:weak}`): The same bound restricted to *fully unbalanced*
  hypergraph polynomials (every edge has at least two vertices with distinct coefficients).

**Context & Prior Art:**
- The earliest public appearance identified in our literature search of a refutation of
  Conjectures 4 and 28 is The Omega Institute's `2026-10-17` commit
  (`the-omega-institute/trureturing`, commit `4d3f9387`), using the 3-parallel-edge
  multihypergraph `(x₁ + x₂ - x₃)³` over `F₃` and explicitly noting that **simple-hypergraph**
  and **characteristic-zero** variants remained open.
- In December 2026, Conjecture 4 was proved in characteristic zero (Davis; Wu–Yang
  `arXiv:2612.29378`; Koutsoutis–Koutsoutis `arXiv:2612.32632`; Lean-verified in
  `anthropics/crypto-notes`).
- The four theorems below establish the sharp complementary half of the dichotomy for **simple**
  hypergraphs in **every positive characteristic `p > 0`**:
  1. `unbounded_simple_ed1_charP`: For every prime `p`, every field `F` of characteristic `p`,
     and every bound `B : ℕ`, there exists a finite simple loop-free hypergraph `H` of exact
     edge density `ed(H) = 1` (`|E(X)| ≤ |X|` for all nonempty `X ⊆ V`, with `|V| > 0` and
     `|E(V)| = |V|`) and fixed nonzero coefficients `a` with `AT(p_H) > B`.
  2. `unbounded_simple_ed1_fullyUnbalanced_charP`: The same unboundedness with `a` **fully
     unbalanced** whenever `F` has at least two distinct nonzero elements (`|F| ≥ 3`; over `F₂`,
     `F₂ˣ = {1}` so no nonempty edge can be unbalanced).
  3. `completeSimple_char2_disproof_all_n`: In characteristic `2`, the complete simple
     hypergraph `H_n` (`n ≥ 4`) has `|E| = 2^n - 1 - n`, exact edge density
     `ed(H_n) = (2^n - 1 - n) / n` with ceiling `k = ⌊(2^n - 2) / n⌋`, and
     `AT(p_{H_n}) = 2^(n - 1) > 2k + 1` (fully unbalanced whenever vertex weights are distinct,
     e.g., at `n = 4` over `GF(8)`).
  4. `simple_alonTarsi_le_of_cardV_le_three`: Over **every field `F` of arbitrary characteristic**,
     no simple loop-free hypergraph on `|V| ≤ 3` vertices can violate `AT(p_H) ≤ 2⌈ed(H)⌉ + 1`,
     proving `|V| = 4` (`H_4`) is strictly vertex-minimal among all simple counterexamples.
-/

namespace HypergraphAlonTarsi

open MvPolynomial

/-- A finite (multi-)hypergraph on vertex type `V` with edges indexed by `E`,
where every edge has cardinality at least `2` (no loops). -/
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

/-- Upper bound `ed(H) ≤ k` (equivalently `⌈ed(H)⌉ ≤ k`): for every nonempty subset `X ⊆ V`,
`|E(X)| ≤ k * |X|`. Exact edge density `ed(H) = 1` holds when in addition `0 < |V|` and
`|E(V)| = |V|` (so the maximum `max_{∅ ≠ X ⊆ V} |E(X)| / |X|` is attained at `X = V`). -/
@[expose] def Hypergraph.EdgeDensityLe {V E : Type*} [Fintype E] [DecidableEq V]
    (H : Hypergraph V E) (k : ℕ) : Prop :=
  ∀ X : Finset V, X.Nonempty → (H.edgesIn X).card ≤ k * X.card

/-- A fixed nonzero coefficient assignment `a_{e,v} ∈ Fˣ` (`v ∈ e`) defining a hypergraph
polynomial `p_H(x) = ∏_{e ∈ E} ∑_{v ∈ e} a_{e,v} x_v`. -/
structure HypergraphCoeffs {V E : Type*} (H : Hypergraph V E) (F : Type*) [Semiring F] where
  coeff : E → V → F
  coeff_ne_zero : ∀ e : E, ∀ v ∈ H.edge e, coeff e v ≠ 0

/-- The homogeneous linear factor `∑_{v ∈ e} a_{e,v} x_v` for edge `e`. -/
@[expose] noncomputable def HypergraphCoeffs.linearForm {V E F : Type*} [CommRing F]
    {H : Hypergraph V E} (a : HypergraphCoeffs H F) (e : E) : MvPolynomial V F :=
  ∑ v ∈ H.edge e, C (a.coeff e v) * X v

/-- The hypergraph polynomial `p_H(x) = ∏_{e ∈ E} (∑_{v ∈ e} a_{e,v} x_v)`, which is
homogeneous of total degree `|E|`. -/
@[expose] noncomputable def HypergraphCoeffs.poly {V E F : Type*} [Fintype E] [CommRing F]
    {H : Hypergraph V E} (a : HypergraphCoeffs H F) : MvPolynomial V F :=
  ∏ e : E, a.linearForm e

/-- An edge `e` is *unbalanced* in `a` if not all of its vertex coefficients are equal
(Section 2 of Anholcer et al., `doi:10.37236/15173`). -/
@[expose] def HypergraphCoeffs.IsEdgeUnbalanced {V E F : Type*} [Semiring F]
    {H : Hypergraph V E} (a : HypergraphCoeffs H F) (e : E) : Prop :=
  ∃ u ∈ H.edge e, ∃ v ∈ H.edge e, a.coeff e u ≠ a.coeff e v

/-- A hypergraph polynomial is *fully unbalanced* if every edge is unbalanced. -/
@[expose] def HypergraphCoeffs.IsFullyUnbalanced {V E F : Type*} [Semiring F]
    {H : Hypergraph V E} (a : HypergraphCoeffs H F) : Prop :=
  ∀ e : E, a.IsEdgeUnbalanced e

/-- `AlonTarsiGt p B` asserts `p ≠ 0` and every monomial `m ∈ p.support` has some variable `v`
with exponent `m v ≥ B`. For any nonzero homogeneous polynomial `p` (in particular every
hypergraph polynomial `a.poly` over a field), every monomial in `p.support` has maximal total
degree `|E|`, so this is equivalent to `AT(p) > B` (for `B ≥ 1`, and for `B = 0` when `V` is
nonempty). -/
@[expose] def AlonTarsiGt {V F : Type*} [CommRing F] (p : MvPolynomial V F) (B : ℕ) : Prop :=
  p ≠ 0 ∧ ∀ m ∈ p.support, ∃ v : V, B ≤ m v

/-- The Alon–Tarsi number `AT(p) = 1 + min_{m ∈ supp(p)} max_{v ∈ V} m(v)` for a nonzero
homogeneous polynomial `p` (since `p` is homogeneous, `p.support` equals the set `S(p)` of
maximal-degree monomials with nonzero coefficient in Anholcer et al., Section 2). -/
@[expose] noncomputable def alonTarsiNumber {V F : Type*} [Fintype V] [CommRing F]
    (p : MvPolynomial V F) : ℕ :=
  if h : p.support.Nonempty then
    p.support.inf' h (fun m => Finset.univ.sup (fun v => m v)) + 1
  else 0

/-- **Theorem 1 (Unbounded Alon–Tarsi number for simple `ed = 1` hypergraphs in every positive
characteristic):**
For every prime `p`, every field `F` of characteristic `p`, and every bound `B : ℕ`, there exist
a finite simple loop-free hypergraph `H = (V, E)` of exact edge density `ed(H) = 1`
(`H.EdgeDensityLe 1`, `0 < |V|`, and `|E(V)| = |V|`) and a fixed nonzero coefficient assignment
`a` over `F` such that `AT(a.poly) > B` (`AlonTarsiGt a.poly B` and `B < alonTarsiNumber a.poly`).
This refutes Conjecture 4 of Anholcer et al. for simple hypergraphs with unbounded gap in every
positive characteristic. -/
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
  sorry

/-- **Theorem 2 (Fully unbalanced unbounded Alon–Tarsi number for simple `ed = 1` hypergraphs
in every positive characteristic with `|F| ≥ 3`):**
For every prime `p`, every field `F` of characteristic `p` having two distinct nonzero elements
(equivalently `|F| ≥ 3`; over `F₂` no edge can be unbalanced), and every bound `B : ℕ`, there
exist a finite simple loop-free hypergraph `H = (V, E)` of exact edge density `ed(H) = 1` and a
fixed **fully unbalanced** nonzero coefficient assignment `a` over `F` such that `AT(a.poly) > B`.
This refutes Conjecture 28 of Anholcer et al. for simple hypergraphs with unbounded gap over
every positive-characteristic field where it is non-vacuous. -/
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
  sorry

/-- **Theorem 3 (Complete simple hypergraphs in characteristic 2 via the Moore determinant):**
For every `n ≥ 4`, every field `F` of characteristic `2`, and any nonzero vertex weights
`c : Fin n → F`, there exists a simple loop-free hypergraph `H` on `Fin n` with
`|E| = 2^n - 1 - n`, exact edge density `ed(H) = (2^n - 1 - n) / n` (upper bound
`n * |E(X)| ≤ |X| * (2^n - 1 - n)` attained at `X = Finset.univ`, so
`⌈ed(H)⌉ = ⌊(2^n - 2) / n⌋`), and a fixed hypergraph polynomial `a.poly` satisfying
`AT(a.poly) = 2^(n - 1) > 2⌈ed(H)⌉ + 1`, which is fully unbalanced whenever `c` is injective
(e.g., at `n = 4` over `GF(8)`). -/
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
  sorry

/-- **Theorem 4 (All-field vertex-minimality of `|V| = 4` for simple counterexamples):**
Over **every field `F` of arbitrary characteristic**, every finite simple loop-free hypergraph
`H = (V, E)` with `|V| ≤ 3` and `ed(H) ≤ k` satisfies `AT(a.poly) ≤ 2k + 1` (equivalently
`¬ AlonTarsiGt a.poly (2k + 1)`) for every hypergraph polynomial `a`. Together with Theorem 3
at `n = 4`, `|V| = 4` is strictly vertex-minimal among all simple counterexamples. -/
theorem simple_alonTarsi_le_of_cardV_le_three
    {V E F : Type*} [Fintype V] [Fintype E] [DecidableEq V] [Field F]
    (H : Hypergraph V E) (a : HypergraphCoeffs H F) (k : ℕ)
    (hsimp : H.IsSimple) (hed : H.EdgeDensityLe k)
    (hV : Fintype.card V ≤ 3) :
    alonTarsiNumber a.poly ≤ 2 * k + 1 ∧ ¬ AlonTarsiGt a.poly (2 * k + 1) := by
  sorry

end HypergraphAlonTarsi
