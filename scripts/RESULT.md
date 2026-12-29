# Disproof of the Hypergraph Alon–Tarsi Conjectures (Anholcer et al., 2025/2026) in Every Positive Characteristic

## 1. Executive Summary

We **completely disprove** both open hypergraph Alon–Tarsi conjectures from:

> M. Anholcer, B. Bosek, G. Gutowski, M. Lasoń, J. Przybyło, O. Serra, M. Tuczyński, L. Vena, and M. Zając, *"Alon–Tarsi for hypergraphs"*, `arXiv:2501.00157` (published in *The Electronic Journal of Combinatorics* **33**(3), Paper P3.74, 2026).

Specifically, in Section 2 (*Preliminaries*) of `arXiv:2501.00157`, the authors work over an **arbitrary field** $\mathbb{F}$, allow **multiple edges** (requiring only $|e| \ge 2$ for every edge $e \in E$), and state two conjectures:

- **Conjecture 4 (`\label{conj:1}`):** For every hypergraph polynomial $p$ of a hypergraph $H = (V, E)$,
  $$\mathrm{AT}(p) \le 2\lceil \mathrm{ed}(H) \rceil + 1.$$
- **Conjecture 28 (`\label{conj:weak}`, weaker version):** For every hypergraph $H = (V, E)$ and every **fully unbalanced** hypergraph polynomial $p$ of $H$,
  $$\mathrm{AT}(p) \le 2\lceil \mathrm{ed}(H) \rceil + 1.$$

We prove that **Conjecture 4 is FALSE over EVERY field $\mathbb{F}$ of positive characteristic $p > 0$**, and **Conjecture 28 is FALSE over EVERY positive-characteristic field with $|\mathbb{F}| \ge 3$** (note that over $\mathbb{F}_2$, $\mathbb{F}_2^\times = \{1\}$ has size 1, so no nonempty hypergraph admits a fully unbalanced polynomial over $\mathbb{F}_2$, making Conjecture 28 vacuous over $\mathbb{F}_2$), with an **unbounded gap** even at edge density $\mathrm{ed}(H) = 1$, and **even when $H$ is restricted to be a SIMPLE hypergraph** (no multiple edges):

| Construction | Simple? | Fully Unbalanced? | Field $\mathbb{F}$ | $|V|$ | $|E|$ | $\mathrm{ed}(H)$ | Bound $2\lceil \mathrm{ed} \rceil + 1$ | $\mathrm{AT}(p)$ |
|---|---|---|---|---|---|---|---|---|
| **Thm 1 (minimal)** $(x_1+x_2+2x_3)^3$ | No (3 parallel) | **Yes** | $\mathbb{F}_3$ | **3** | **3** | $1$ | $3$ | **$4$** |
| **Thm 1 (general)** $(\sum a_i x_i)^{p^r}$ | No ($p^r$ parallel) | **Yes** ($|\mathbb{F}|\ge 3$) | any char $p>0$ | $p^r$ | $p^r$ | $1$ | $3$ | **$p^r + 1 \to \infty$** |
| **Thm 2 ($H_{3,2}$, $\pm 1$ coeffs)** | **Yes** | **Yes** (all $\pm 1$) | $\mathbb{F}_3$ | **9** | **9** | **$1$** | $3$ | **$4$** |
| **Thm 2 ($H_{2,4}$)** | **Yes** | **Yes** (over $\mathbb{F}_4$) | $\mathbb{F}_2$ / $\mathbb{F}_4$ | **16** | **16** | **$1$** | $3$ | **$5$** |
| **Thm 2 ($H_{p,s}$, universal)** | **Yes** | **Yes** ($|\mathbb{F}|\ge 3$) | **any char $p \ge 2$** | $p^s$ | $p^s$ | **$1$** | $3$ | **$\ge 1 + \lceil \frac{p^s}{s(p-1)+1} \rceil \to \infty$** |
| **Thm 3 ($H_4$, Moore det)** | **Yes** | **Yes** (over $\mathbb{F}_8$) | $\mathbb{F}_2$ / $\mathbb{F}_8$ | **4** | $11$ | $11/4$ | $7$ | **$8$** |
| **Thm 3 ($H_n$, Moore det)** | **Yes** | **Yes** ($|\mathbb{F}| > n$) | char $2$ | $n \ge 4$ | $2^n - 1 - n$ | $\frac{2^n-1-n}{n}$ | $\sim \frac{2^{n+1}}{n}$ | **$2^{n-1}$** (ratio $\sim \frac{n}{4} \to \infty$) |

**Status of Characteristic Zero ($\mathbb{Q}, \mathbb{R}, \mathbb{C}$):** Both conjectures remain **OPEN** when restricted to fields of characteristic zero. Lifting our $\pm 1$ counterexample $H_{3,2}$ from $\mathbb{F}_3$ to $\mathbb{Q}$ drops $\mathrm{AT}$ from $4$ to $2$, and numerical optimization over unit-modulus complex coefficients for $(n,m) \in \{(4,4), (3,6), (5,5)\}$ found no violations. Thus, the conjectures in `arXiv:2501.00157` must be amended with a characteristic-zero (or large-characteristic) hypothesis, in sharp contrast to Theorem 1 of the paper (where permuting coefficients within edges breaks the Frobenius / linearized-subspace collapse over arbitrary fields).

---

## 2. Exact Definitions (from `arXiv:2501.00157`, Section 2)

- A *hypergraph* $H = (V, E)$ has finite vertex set $V = [n]$ and multiset of edges $E$, where each $e \in E$ satisfies $|e| \ge 2$. $H$ is *simple* if $E$ has no repeated edges.
- The *edge density* is $\mathrm{ed}(H) = \max_{\emptyset \neq X \subseteq V} \frac{|E(X)|}{|X|}$, where $E(X) = \{e \in E : e \subseteq X\}$.
- Over a field $\mathbb{F}$, a *hypergraph polynomial* of $H$ is
  $$p(x_1, \dots, x_n) = \prod_{e \in E} \left(\sum_{i \in e} a_{e,i} x_i\right) \in \mathbb{F}[x_1, \dots, x_n], \qquad a_{e,i} \in \mathbb{F}^\times.$$
- An edge $e$ is *unbalanced* in $p$ if not all $a_{e,i}$ ($i \in e$) are equal; $p$ is *fully unbalanced* if every $e \in E$ is unbalanced.
- For a nonzero homogeneous polynomial $p = \sum_\alpha c_\alpha x^\alpha$ of degree $m = |E|$,
  $$\mathrm{AT}(p) = 1 + \min_{\alpha : c_\alpha \neq 0} \max_{1 \le i \le n} \alpha_i.$$

---

## 3. Theorem 1: Provably Minimal & Unbounded Counterexample (Parallel Edges, Every Characteristic $p > 0$)

### Statement
Let $p \ge 2$ be prime, $\mathbb{F}$ any field of characteristic $p$, and $r \ge 1$ an integer such that $n = p^r \ge 3$. Let $H$ be the hypergraph on $V = [n]$ whose edge multiset $E$ consists of $n$ parallel copies of $V$. Pick any $a_1, \dots, a_n \in \mathbb{F}^\times$, and set
$$p_H(x_1, \dots, x_n) = \left(\sum_{i=1}^n a_i x_i\right)^{p^r} \in \mathbb{F}[x_1, \dots, x_n].$$
Then:
1. Every edge has size $n \ge 3 \ge 2$, and $\mathrm{ed}(H) = 1$ (so $2\lceil \mathrm{ed}(H) \rceil + 1 = 3$).
2. $\mathrm{AT}(p_H) = p^r + 1 \ge 4 > 3$, with $\mathrm{AT}(p_H) \to \infty$ as $r \to \infty$.
3. Whenever $|\mathbb{F}| \ge 3$, choosing $a_1 \neq a_2$ makes $p_H$ **fully unbalanced**, refuting Conjecture 28 (`conj:weak`) as well.

### Proof
1. For any nonempty proper subset $X \subsetneq V$, $E(X) = \emptyset$, so $|E(X)|/|X| = 0$. For $X = V$, $|E(V)|/|V| = n/n = 1$. Hence $\mathrm{ed}(H) = 1$.
2. By the Frobenius endomorphism in characteristic $p$,
   $$p_H(x_1, \dots, x_n) = \sum_{i=1}^n a_i^{p^r} x_i^{p^r}.$$
   Since $a_i \in \mathbb{F}^\times$, we have $a_i^{p^r} \neq 0$, and every nonzero monomial $x_i^{p^r}$ has maximum exponent $p^r$. Hence $\mathrm{AT}(p_H) = p^r + 1$. $\square$

### Provable Minimality of $(|V|, |E|) = (3, 3)$ over $\mathbb{F}_3$
The instance $p = 3, r = 1$ gives $p_H(x_1, x_2, x_3) = (x_1 + x_2 + 2x_3)^3 = x_1^3 + x_2^3 + 2x_3^3 \in \mathbb{F}_3[x_1, x_2, x_3]$ with $|V| = 3, |E| = 3, \mathrm{ed}(H) = 1$, fully unbalanced, and $\mathrm{AT}(p_H) = 4 > 3$. This is **strictly minimal in both $|V|$ and $|E|$** over all hypergraphs and all fields:
- If $|V| \le 2$ (and $|E| = m \ge 1$), every edge must be $\{1, 2\}$, so $\mathrm{ed}(H) = m/2$, hence $2\lceil \mathrm{ed}(H) \rceil + 1 = 2\lceil m/2 \rceil + 1 \ge m + 1 \ge \mathrm{AT}(p)$ (since $\deg(p) = m$).
- If $|E| \le 2$ (and $|E| \ge 1$), then $\mathrm{ed}(H) > 0 \implies \lceil \mathrm{ed}(H) \rceil \ge 1 \implies 2\lceil \mathrm{ed}(H) \rceil + 1 \ge 3 \ge |E| + 1 \ge \mathrm{AT}(p)$.

*(Remark: This also shows why Theorem 1 of `arXiv:2501.00157` still holds: permuting the coefficients in $(x_1+x_2+2x_3)^3$ to $(x_1+x_2+2x_3)(x_1+2x_2+x_3)(2x_1+x_2+x_3)$ yields $[x_1 x_2 x_3] = 2 \not\equiv 0 \pmod 3$, dropping $\mathrm{AT}$ from $4$ to $2$.)*

---

## 4. Theorem 2: Universal Disproof for SIMPLE Hypergraphs of Edge Density 1 in Every Positive Characteristic $p \ge 2$

### Construction of $H_{p,s}$
Let $p \ge 2$ be any prime, $\mathbb{F}$ any field of characteristic $p$, and $s \ge 2$ an integer. Set
$$m_y := s(p - 1), \qquad n := p^s - m_y = p^s - s(p - 1) \ge 2, \qquad N := n + m_y = p^s.$$
Let the vertex set $V$ of size $N = p^s$ consist of $n$ vertices $x_1, \dots, x_n$ and $s$ disjoint blocks $B_j = \{y_{j,1}, \dots, y_{j,p-1}\}$ ($1 \le j \le s$). Choose any $c_1, \dots, c_n \in \mathbb{F}^\times$ (when $|\mathbb{F}| \ge 3$, pick $c_1 = 1$ and $c_2 \in \mathbb{F} \setminus \{0, 1\}$, and $c_3 = \dots = c_n = 1$). Define:
$$L_0 := \sum_{i=1}^n c_i x_i, \qquad S_0 := \sum_{j=1}^s \sum_{a=1}^{p-1} y_{j,a}, \qquad Y_j := \sum_{a=1}^{p-1} a\, y_{j,a} \quad (1 \le j \le s).$$
For each vector $u = (u_1, \dots, u_s) \in \mathbb{F}_p^s$, define the linear form
$$L_u(x, y) := L_0 + S_0 + \sum_{j=1}^s u_j Y_j = \sum_{i=1}^n c_i x_i + \sum_{j=1}^s \sum_{a=1}^{p-1} (1 + u_j a)\, y_{j,a} \in \mathbb{F}[x, y],$$
let $e_u := \mathrm{supp}(L_u) \subseteq V$, and let $H_{p,s} := (V, \{e_u : u \in \mathbb{F}_p^s\})$ with hypergraph polynomial
$$p_{H_{p,s}}(x, y) := \prod_{u \in \mathbb{F}_p^s} L_u(x, y).$$

### Theorem 2
For every prime $p \ge 2$, every field $\mathbb{F}$ of characteristic $p$, and every integer $s \ge 2$:
1. $H_{p,s}$ is a **simple** hypergraph on $N = p^s$ vertices with $|E| = p^s$ edges, every edge has size $\ge n \ge 2$, and whenever $|\mathbb{F}| \ge 3$, $p_{H_{p,s}}$ is **fully unbalanced**.
2. **$\mathrm{ed}(H_{p,s}) = 1$**, so the conjectured bound is $2\lceil \mathrm{ed}(H_{p,s}) \rceil + 1 = 3$.
3. Every nonzero monomial in $p_{H_{p,s}}$ has maximum exponent at least $\left\lceil \frac{p^s}{s(p-1)+1} \right\rceil$, and therefore
   $$\mathrm{AT}(p_{H_{p,s}}) \ge 1 + \left\lceil \frac{p^s}{s(p-1) + 1} \right\rceil \xrightarrow{s \to \infty} \infty.$$
In particular, $\mathrm{AT}(p_{H_{p,s}}) > 3$ for all $s \ge 4$ when $p = 2$, and for all $s \ge 2$ when $p \ge 3$ (with exact $\mathrm{AT}(p_{H_{3,2}}) = 4$ for $p=3, s=2$).

### Complete Proof

**Step 1 (Simplicity, edge sizes, and full unbalance).**
For each $u \in \mathbb{F}_p^s$ and each $j \in [s]$:
- If $u_j = 0 \in \mathbb{F}_p$, then $1 + u_j a = 1 \neq 0$ for all $a \in \{1, \dots, p-1\}$, so $e_u \cap B_j = B_j$.
- If $u_j \neq 0 \in \mathbb{F}_p$, then $1 + u_j a \equiv 0 \pmod p$ has the **unique** solution $a = -u_j^{-1} \in \{1, \dots, p-1\}$, so $e_u \cap B_j = B_j \setminus \{y_{j, -u_j^{-1}}\}$.

Thus $u_j$ is uniquely determined by $e_u \cap B_j$, so the map $u \mapsto e_u$ is injective: all $p^s$ edges are pairwise distinct, hence $H_{p,s}$ is **simple**. Every $e_u$ contains $\{x_1, \dots, x_n\}$ ($n = p^s - s(p-1) \ge 2$ for all $p \ge 2, s \ge 2$), so $|e_u| \ge 2$. When $|\mathbb{F}| \ge 3$, every edge $e_u$ contains $c_1 x_1 + c_2 x_2$ with $c_1 \neq c_2$, so $p_{H_{p,s}}$ is **fully unbalanced**.

**Step 2 (Exact edge density $\mathrm{ed}(H_{p,s}) = 1$).**
Let $\emptyset \neq X \subseteq V$. If $\{x_1, \dots, x_n\} \not\subseteq X$, then $E(X) = \emptyset$ and $|E(X)|/|X| = 0 \le 1$. Otherwise $\{x_1, \dots, x_n\} \subseteq X$. For each $j \in [s]$, set $b_j := |X \cap B_j|$.
- If $b_j \le p - 3$ for some $j$, then no $e_u$ can satisfy $e_u \cap B_j \subseteq X \cap B_j$ (since $|e_u \cap B_j| \ge p - 2$), so $|E(X)| = 0 \le |X|$.
- Otherwise $b_j \in \{p - 2, p - 1\}$ for all $j \in [s]$. Let $r := |\{j \in [s] : b_j = p - 1\}|$. For each of the $r$ blocks with $b_j = p - 1$, all $p$ choices of $u_j \in \mathbb{F}_p$ satisfy $e_u \cap B_j \subseteq X \cap B_j$; for each of the $s - r$ blocks with $b_j = p - 2$ (missing a unique element $y_{j,a}$), only the unique $u_j = -a^{-1} \in \mathbb{F}_p^\times$ works. Therefore:
  $$|E(X)| = p^r, \qquad |X| = n + r(p-1) + (s-r)(p-2) = p^s - s + r.$$
  Since $p^s - p^r = p^r(p^{s-r} - 1) \ge s - r$ for all $p \ge 2$ and $0 \le r \le s$, we obtain $|E(X)| = p^r \le p^s - s + r = |X|$, with equality at $X = V$ ($r = s$). Hence $\mathrm{ed}(H_{p,s}) = 1$.

**Step 3 (Linearized subspace polynomial lemma).**
Let $F_s(T) := \prod_{u \in \mathbb{F}_p^s} (T + \sum_{j=1}^s u_j Y_j) \in \mathbb{F}_p[T, Y_1, \dots, Y_s]$. We prove by induction on $s \ge 0$ that $F_s(T) = \sum_{k=0}^s D_{s,k}(Y) T^{p^k}$, where each $D_{s,k}(Y) \in \mathbb{F}_p[Y_1, \dots, Y_s]$ is homogeneous of degree $p^s - p^k$.
- Base $s = 0$: $F_0(T) = T = 1 \cdot T^{p^0}$.
- Inductive step ($s - 1 \to s$): By the induction hypothesis, $F_{s-1}(T) = \sum_{k=0}^{s-1} D_{s-1,k}(Y_1, \dots, Y_{s-1}) T^{p^k}$ is $\mathbb{F}_p$-linear in $T$ (since $(A + aB)^{p^k} = A^{p^k} + a B^{p^k}$ for $a \in \mathbb{F}_p$ in characteristic $p$). Therefore,
  $$F_s(T) = \prod_{a \in \mathbb{F}_p} F_{s-1}(T + a Y_s) = \prod_{a \in \mathbb{F}_p} \big(F_{s-1}(T) + a F_{s-1}(Y_s)\big).$$
  Using the identity $\prod_{a \in \mathbb{F}_p} (U + a V) = U^p - U V^{p-1}$ in $\mathbb{F}_p[U, V]$ (both sides are monic of degree $p$ in $U$ with the same roots $\{-aV : a \in \mathbb{F}_p\}$), we get
  $$F_s(T) = F_{s-1}(T)^p - F_{s-1}(Y_s)^{p-1} F_{s-1}(T) = \sum_{k=0}^{s-1} D_{s-1,k}^p T^{p^{k+1}} - F_{s-1}(Y_s)^{p-1} \sum_{k=0}^{s-1} D_{s-1,k} T^{p^k},$$
  which has the exact claimed form, with every coefficient of $T^{p^k}$ homogeneous of degree $p^s - p^k$ in $Y_1, \dots, Y_s$.

**Step 4 (Lower bound on $\mathrm{AT}(p_{H_{p,s}})$).**
Substituting $T = L_0 + S_0$ and using Frobenius in characteristic $p$,
$$p_{H_{p,s}}(x, y) = F_s(L_0 + S_0) = \sum_{k=0}^s D_{s,k}(Y) \left(\sum_{i=1}^n c_i^{p^k} x_i^{p^k}\right) + \sum_{k=0}^s D_{s,k}(Y) S_0^{p^k}.$$
Consider any monomial $x^\alpha y^\beta$ with nonzero coefficient in $p_{H_{p,s}}$:
- **Case 1 ($\alpha = 0$):** It arises solely from the second sum, which is homogeneous of total degree $p^s$ in the $m_y = s(p-1)$ variables $y_{j,a}$. By the pigeonhole principle, $\max \beta_{j,a} \ge \lceil p^s / (s(p-1)) \rceil \ge \lceil p^s / (s(p-1)+1) \rceil$.
- **Case 2 ($\alpha \neq 0$):** It arises solely from the first sum, so $x^\alpha = x_i^{p^k}$ for a unique $i \in [n]$ and $k \in \{0, \dots, s\}$, while $y^\beta$ appears in $D_{s,k}(Y)$ and hence has total degree $p^s - p^k$ in the $s(p-1)$ variables $y_{j,a}$. By the pigeonhole principle,
  $$\max(\alpha, \beta) \ge \max\left(p^k,\; \frac{p^s - p^k}{s(p-1)}\right) \ge \frac{p^s}{s(p-1) + 1},$$
  where the second inequality holds because $p^k \ge \frac{p^s}{s(p-1)+1}$ directly gives it, while $p^k < \frac{p^s}{s(p-1)+1}$ implies $p^s - p^k > p^s \frac{s(p-1)}{s(p-1)+1}$.

Since $\max(\alpha, \beta)$ is an integer, every nonzero monomial has maximum exponent at least $\lceil \frac{p^s}{s(p-1)+1} \rceil$, proving $\mathrm{AT}(p_{H_{p,s}}) \ge 1 + \lceil \frac{p^s}{s(p-1)+1} \rceil$.

**Sharpening at $(p, s) = (3, 2)$ ($N = 9$ vertices, $\pm 1$ coefficients over $\mathbb{F}_3$):**
Here $m_y = 4, n = 5, p^s = 9$, so Case 1 gives $\lceil 9/4 \rceil = 3$, Case 2 with $k \ge 1$ gives $\ge 3$, and the only remaining case is $k = 0$: $D_{2,0}(Y_1, Y_2) L_0$, where $D_{2,0}(Y_1, Y_2) = (Y_1^3 Y_2 - Y_1 Y_2^3)^2 = Y_1^6 Y_2^2 + Y_1^4 Y_2^4 + Y_1^2 Y_2^6 \pmod 3$. Since $Y_1^6$ and $Y_2^6$ have degree $6$ in $2$ variables (max exponent $\ge 3$) and $Y_1^4 = (y_{1,1} + 2 y_{1,2})^4 = (y_{1,1}^3 + 2 y_{1,2}^3)(y_{1,1} + 2 y_{1,2}) = y_{1,1}^4 + 2 y_{1,1}^3 y_{1,2} + 2 y_{1,1} y_{1,2}^3 + y_{1,2}^4 \pmod 3$ has $[y_{1,1}^2 y_{1,2}^2] Y_1^4 = 0$, **every** nonzero monomial of $D_{2,0}(Y_1, Y_2)$ has max exponent $\ge 3$. Hence $\mathrm{AT}(p_{H_{3,2}}) = 4 > 3$. $\square$

---

## 5. Theorem 3: Vertex-Minimal Simple Counterexample via the Moore Determinant (Characteristic 2)

### Statement
For every $n \ge 4$, let $H_n = ([n], \{e \subseteq [n] : |e| \ge 2\})$ be the **complete simple hypergraph** on $n$ vertices ($|E| = 2^n - 1 - n$). Over any field $\mathbb{F}$ of characteristic $2$ and any $c_1, \dots, c_n \in \mathbb{F}^\times$, let
$$p_{H_n}(x_1, \dots, x_n) = \prod_{\substack{e \subseteq [n] \\ |e| \ge 2}} \left(\sum_{i \in e} c_i x_i\right) \in \mathbb{F}[x_1, \dots, x_n].$$
Then:
1. $H_n$ is **simple**, $\mathrm{ed}(H_n) = \frac{2^n - 1 - n}{n}$, and $2\lceil \mathrm{ed}(H_n) \rceil + 1 = 2\lceil \frac{2^n - 1 - n}{n} \rceil + 1 \sim \frac{2^{n+1}}{n}$.
2. $\mathrm{AT}(p_{H_n}) = 2^{n-1}$, so $\mathrm{AT}(p_{H_n}) > 2\lceil \mathrm{ed}(H_n) \rceil + 1$ for all $n \ge 4$, with ratio $\frac{\mathrm{AT}(p_{H_n})}{2\lceil \mathrm{ed}(H_n)\rceil + 1} \sim \frac{n}{4} \to \infty$.
3. Whenever $|\mathbb{F}| > n$ (e.g., $\mathbb{F}_8$ for $n = 4$, or $\overline{\mathbb{F}_2}$ for all $n \ge 4$), choosing pairwise distinct $c_1, \dots, c_n \in \mathbb{F}^\times$ makes $p_{H_n}$ **fully unbalanced** (in fact, all coefficients within every edge are pairwise distinct).

### Proof
1. For any nonempty $X \subseteq [n]$ of size $k$, $|E(X)| = 2^k - 1 - k$, and $(2^k - 1 - k)/k$ is strictly increasing in $k \ge 1$, so $\mathrm{ed}(H_n) = (2^n - 1 - n)/n$.
2. Substitute $y_i = c_i x_i$. By the Moore determinant identity over $\mathbb{F}_2$,
   $$\prod_{\emptyset \neq e \subseteq [n]} \left(\sum_{i \in e} y_i\right) = \det\big(y_j^{2^{i-1}}\big)_{1 \le i,j \le n} = \sum_{\pi \in S_n} \prod_{i=1}^n y_{\pi(i)}^{2^{i-1}}.$$
   Dividing both sides by $\prod_{j=1}^n y_j$ (the product over singleton sets $|e| = 1$) yields
   $$p_{H_n}(x_1, \dots, x_n) = \sum_{\pi \in S_n} \prod_{i=1}^n (c_{\pi(i)} x_{\pi(i)})^{2^{i-1} - 1}.$$
   All $n!$ monomials are distinct and nonzero (since $c_i \in \mathbb{F}^\times$), and **every** monomial has exponent multiset $\{0, 1, 3, 7, \dots, 2^{n-1} - 1\}$. Hence $\mathrm{AT}(p_{H_n}) = (2^{n-1} - 1) + 1 = 2^{n-1}$. $\square$

### Provable Vertex-Minimality for Simple Hypergraphs ($n = 4$)
- For any **simple** hypergraph $H$ on $n \le 3$ vertices over **any** field $\mathbb{F}$, Conjecture 4 holds:
  - If $|E| \le 2$, $\mathrm{AT}(p) \le 3 \le 2\lceil \mathrm{ed}(H) \rceil + 1$.
  - If $n = 3$ and $|E| = 4$, $\mathrm{ed}(H) = 4/3 \implies 2\lceil \mathrm{ed}(H) \rceil + 1 = 5 \ge 4 + 1 \ge \mathrm{AT}(p)$.
  - If $n = 3$ and $|E| = 3$, either $H = K_3$ (a graph, so $\mathrm{AT}(p) \le 3$ by Theorem 9 (`\label{thm:max-e}`) of `arXiv:2501.00157`), or $H$ has two $2$-edges (say $\{1,2\}, \{1,3\}$) and $\{1,2,3\}$; then $x_2^2 x_3$ arises uniquely by choosing $x_2$ from $\{1,2\}$, $x_3$ from $\{1,3\}$, and $x_2$ from $\{1,2,3\}$, so $[x_2^2 x_3]p = a_{e_1,2} a_{e_2,3} a_{e_3,2} \neq 0$, giving $\mathrm{AT}(p) \le 3$.
- Exhaustive computation over all $2^{11} - 1 = 2047$ nonempty simple hypergraphs on $n = 4$ vertices over $\mathbb{F}_2$ (`check_n4_simple_f2.py`) confirms that $H_4$ is the **unique** violation on $4$ vertices over $\mathbb{F}_2$.

---

## 6. Bonus Observation on Characteristic 2 in Section 4 of `arXiv:2501.00157`

In Section 4 (discussion of Kahn's Permanent Conjecture, `Conjecture \ref{con:kahn}`), the authors write:
> "$c_\alpha \prod_{j=1}^n (\alpha_j!) = \mathrm{per}(A')$ ... This means in particular that $c_\alpha \neq 0$ if and only if $\mathrm{per}(A') \neq 0$."

Over characteristic $2$, $2! = 0$, so that equivalence fails whenever some $\alpha_j = 2$ (though Kahn's Conjecture itself holds trivially in characteristic $2$ because $\mathrm{per}(A) = \det(A) \neq 0$ for nonsingular $A$).

---

## 7. Independent Computational Verification & Scripts

All scripts are saved in `scripts/`:
- `verify_all.py`: Self-contained verification suite checking all 6 core assertions (Tests 1–6: minimal $\mathbb{F}_3$ parallel, $\mathbb{F}_2$ parallel, Moore $H_4$ over $\mathbb{F}_2$ & $\mathbb{F}_8$, simple $\mathrm{ed}=1$ $\mathbb{F}_3$ $H_{3,2}$, simple $\mathrm{ed}=1$ $\mathbb{F}_2/\mathbb{F}_4$ $H_{2,4}$, and the inductive linearized identity against brute-force products). **All 6 tests pass.**
- `verify_universal_Hps.py`: Verifies $H_{2,4}, H_{2,5}, H_{3,2}, H_{3,3}, H_{5,2}, H_{7,2}$ and contrasts $H_{3,2}$ lifted to $\mathbb{Q}$ ($\mathrm{AT} = 2$ over $\mathbb{Q}$ vs $\mathrm{AT} = 4$ over $\mathbb{F}_3$).
- `check_n4_simple_f2.py`: Exhaustive verification of all $2047$ simple hypergraphs on $n = 4$ over $\mathbb{F}_2$ (unique violation: $H_4$).
- `search_f2_small_ed1.cpp`: Exhaustive $n=4$ ($326$ cases) and randomized $n=5\dots 9$ ($17{,}000$ cases) search for simple $\mathrm{ed} \le 1$ hypergraphs over $\mathbb{F}_2$ (0 random hits, confirming the non-triviality of $H_{p,s}$).
- `search_char0.py` & `search_char0_unit.py`: Numerical probes over $\mathbb{C}$ (no characteristic-zero counterexamples found).

---

## 8. Complete Lean 4 Formalization (Verified, Zero `sorry`, Standard Axioms Only)

All three main theorems — including the full universal simple family $H_{p,s}$ in every positive characteristic and the general Moore determinant family $H_n$ in characteristic 2 — are **formally verified in Lean 4 (`v4.37.1` + Mathlib4 `v4.37.1`)** in [`lean/MathProof/HypergraphAlonTarsi.lean`](../lean/MathProof/HypergraphAlonTarsi.lean):
- Builds cleanly via `lake build MathProof.HypergraphAlonTarsi` (exit code 0, zero `sorry`, zero `native_decide`, zero custom axioms).
- `#print axioms` confirms every top-level theorem depends solely on `[propext, Classical.choice, Quot.sound]`.
- Key verified theorems:
  1. **Theorem 1:** `theorem1_parallel_general`, `theorem1_parallel_fullyUnbalanced`, `theorem1_minimal_ZMod3`.
  2. **Theorem 2:** `Hps_isSimple`, `Hps_edgeDensityLe`, `Hps_edgeDensity_tight`, `theorem2_Hps_monomial_bound`, `theorem2_Hps_alonTarsiGt`, `theorem2_universal_simple_disproof`, `theorem2_universal_simple_fullyUnbalanced`, `theorem2_Hps_s4_disproof`.
  3. **Theorem 3:** `moore_det_eq_prod_nonempty`, `completeSimple_poly_eq_moore_sum`, `theorem3_completeSimple_alonTarsiGt`, `theorem3_H4_ZMod2`, `theorem3_H4_fullyUnbalanced`.
