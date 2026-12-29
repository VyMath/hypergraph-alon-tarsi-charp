# Disproof of the Hypergraph Alon–Tarsi Conjectures in Positive Characteristic

This repository provides a complete, **pure-kernel Lean 4 formal disproof** (2,075 lines, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) and independent Python/SymPy verification of **Conjecture 4 (`\label{conj:1}`)** and **Conjecture 28 (`\label{conj:weak}`)** of Anholcer, Bosek, Gutowski, Lasoń, Przybyło, Serra, Tuczyński, Vena, and Zając, *"Alon–Tarsi for hypergraphs"*, *The Electronic Journal of Combinatorics* **33**(3), #P3.74 (2026), `arXiv:2501.00157`.

## Main Theorems (All Formally Verified in Lean 4)
1. **Theorem 1 (Parallel Frobenius & Provably Minimal Counterexample):** Conjecture 4 fails over **every** field $\mathbb{F}$ of positive characteristic $p > 0$ (and Conjecture 28 fails whenever $|\mathbb{F}| \ge 3$, while holding vacuously over $\mathbb{F}_2$), with unbounded gap $\mathrm{AT} = p^r + 1$ at $\mathrm{ed}(H) = 1$. The minimal counterexample over all hypergraphs and fields is $(x_1 + x_2 + 2x_3)^3 \in \mathbb{F}_3[x_1,x_2,x_3]$ ($|V|=|E|=3$, $\mathrm{ed}=1$, fully unbalanced, $\mathrm{AT}=4 > 3$).
2. **Theorem 2 (Universal SIMPLE, $\mathrm{ed}(H)=1$, Fully Unbalanced Disproof in Every Char $p > 0$):** For every prime $p \ge 2$, every field $\mathbb{F}$ of characteristic $p$, and every $s \ge 2$, we construct a **simple** hypergraph $H_{p,s}$ on $N = p^s$ vertices with $p^s$ distinct edges, exact edge density $\mathrm{ed}(H_{p,s}) = 1$, fully unbalanced polynomial whenever $|\mathbb{F}| \ge 3$, and
   $$\mathrm{AT}(p_{H_{p,s}}) \ge 1 + \left\lceil \frac{p^s}{s(p-1) + 1} \right\rceil \xrightarrow{s \to \infty} \infty.$$
   Smallest instances: $H_{3,2}$ ($N=9$, $\pm 1$ coeffs over $\mathbb{F}_3$, $\mathrm{AT}=4 > 3$) and $H_{2,4}$ ($N=16$, over $\mathbb{F}_2$/$\mathbb{F}_4$, $\mathrm{AT}=5 > 3$).
3. **Theorem 3 (Vertex-Minimal Simple Counterexample via Moore Determinant, Char 2):** The complete simple hypergraph $H_n = ([n], \{e \subseteq [n] : |e| \ge 2\})$ over characteristic $2$ has exact $\mathrm{AT}(p_{H_n}) = 2^{n-1}$ vs. $2\lceil \mathrm{ed}(H_n) \rceil + 1 \sim 2^{n+1}/n$, giving a vertex-minimal simple counterexample at $n = 4$ ($|E|=11$, $\mathrm{ed}=11/4$, bound $= 7$, $\mathrm{AT}=8$; fully unbalanced over $\mathbb{F}_8$).

*Note:* Characteristic zero ($\mathbb{Q}, \mathbb{R}, \mathbb{C}$) remains open; our counterexamples show that Conjectures 4 and 28 must be restricted to characteristic zero (or sufficiently large characteristic).

## Independent Verification
```bash
cd lean
lake exe cache get
lake build MathProof.HypergraphAlonTarsi
```
Or run the standalone Python verification suite:
```bash
python3 scripts/verify_all.py
```
