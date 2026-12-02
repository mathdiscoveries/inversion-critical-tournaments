# Claims for `inversion-critical-tournaments`

Authoritative prose statement of the mathematical definitions, main theorems, and structural claims formalized in `InversionCriticalM3` (matching the companion manuscript `hughes-inversion-critical-m3-draft2.tex`).

## Notation and Definitions

- A **tournament** $T = (V, E)$ on a vertex type $V$ is an irreflexive, asymmetric, total binary relation on distinct vertices: $\forall x,\, \neg T(x, x)$, $\forall x, y,\, T(x, y) \to \neg T(y, x)$, and $\forall x, y,\, x \neq y \to T(x, y) \vee T(y, x)$.
- Reversing a vertex subset $X : V \to \mathrm{Bool}$ replaces each arc with both endpoints in $X$ by its reverse and leaves all other arcs unchanged. Iterating over $k$ subsets $X_0, \dots, X_{k-1}$ folds `reverseIn` over `List.ofFn X`.
- A relation $T$ has **no directed cycle** (`NoCycle`) if $\forall x,\, \neg T^+(x, x)$ (using transitive closure `Relation.TransGen`).
- The **inversion number** satisfies $\operatorname{inv}(T) \le k$ (`InvLe T k`) if some $k$ subset reversals make $T$ acyclic, and $\operatorname{inv}(T) = k$ (`InvEq T k`) if $\operatorname{inv}(T) \le k$ and $\neg(\operatorname{inv}(T) \le j)$ for every $j < k$.
- Deleting vertex $v$ yields the induced subtournament $T - v$ (`deleteVertex T v`) on $\{x : V \mid x \neq v\}$; inducing on a finite subset $S \subseteq V$ yields $T[S]$ (`induced T S`) on $\{x : V \mid x \in S\}$.
- $T$ is **$k$-inversion-critical** ($T \in \mathrm{IC}_k$, `IsCritical k T`) if $\operatorname{inv}(T) = k$ and for every $v \in V$ there exists $j < k$ with $\operatorname{inv}(T - v) \le j$.
- $T$ is a **bound** of $\mathcal{I}_k = \{\operatorname{inv} \le k\}$ (`IsBound k T`) if $\neg(\operatorname{inv}(T) \le k)$ while $\operatorname{inv}(T - v) \le k$ for every $v \in V$.
- $m_k$ is the greatest $n \in \mathbb{N}$ such that a $k$-inversion-critical tournament on $\mathrm{Fin}\, n$ exists; $\operatorname{maxBoundOrder}(k)$ is the greatest $n \in \mathbb{N}$ such that a bound of $\mathcal{I}_k$ on $\mathrm{Fin}\, n$ exists.
- Explicit back-arc tournaments `ofBackArcs n B` on $\mathrm{Fin}\, n$ orient $i \to j$ for $i < j$ unless $(j, i) \in B$, and orient $i \to j$ for $j < i$ when $(i, j) \in B$:
  - $C_3$ on $\mathrm{Fin}\, 3$ with back arc $(2, 0)$ (the directed triangle $0 \to 1 \to 2 \to 0$).
  - $V_5$ on $\mathrm{Fin}\, 5$ with back arcs $(3, 0), (3, 1), (4, 1)$.
  - $T_{10}$ on $\mathrm{Fin}\, 10$ with back arcs $(5, 0), (5, 1), (6, 1), (8, 3), (8, 4), (9, 4)$.
  - $T_{13}$ on $\mathrm{Fin}\, 13$ with the 18 back arcs $(5, 0), (5, 1), (6, 1), (10, 2), (11, 2), (8, 3), (11, 3), (8, 4), (9, 4), (11, 4), (11, 5), (11, 6), (10, 8), (11, 8), (12, 8), (10, 9), (11, 9), (12, 9)$.
- The **dijoin** $T_1 \Rightarrow T_2$ (`dijoin T_1 T_2`) on $V_1 \oplus V_2$ keeps $T_1$ on $V_1$, keeps $T_2$ on $V_2$, and orients every arc from $V_1$ to $V_2$. The **$j$-fold dijoin** $[T]_j$ (`dijoinPow T j`) on $\mathrm{Fin}\, j \times V$ orients $(a, u) \to (b, v)$ iff $a < b$ or ($a = b$ and $T(u, v)$).
- For $k \in \mathbb{N}$, a word $W$ over $(\mathrm{Fin}\, k \to \mathrm{Bool}) \times \mathrm{Bool}$ encodes the tournament `wordTournament W` on $\mathrm{Option}(\mathrm{Fin}\, |W|)$ whose root `none` beats `some i` iff $W[i].2 = \mathrm{true}$, and for $i \neq j$ orients `some i` $\to$ `some j` when $i < j$ and the $\mathbb{F}_2$ dot product `parityDot W[i].1 W[j].1 = false` or when $j < i$ and `parityDot W[i].1 W[j].1 = true`. A word $W$ is a **minimal non-word** of $L_k$ (`IsMinNonWord W`) if $\neg\operatorname{InvLe}(\operatorname{wordTournament} W, k)$ while deleting any single letter yields $\operatorname{InvLe}(\operatorname{wordTournament}(W.\mathrm{eraseIdx}\, i), k)$. `CensusBound k b` asserts that every minimal non-word $W$ of $L_k$ has length $|W| \le b$ and $\operatorname{InvLe}(\operatorname{wordTournament} W, k + 1)$.
- A **decycling matrix** of $T$ (`IsDecycling T M`) is a symmetric matrix $M \in \mathrm{Matrix}\, V\, V\, (\mathrm{ZMod}\, 2)$ such that reversing every arc $(x, y)$ with $M_{x,y} = 1$ yields an acyclic relation. The **tournament matrix rank** satisfies $\operatorname{tmr}(T) \le r$ (`TmrLe T r`) if some decycling matrix of $T$ has rank at most $r$, and $\operatorname{tmr}(T) = r$ (`TmrEq T r`) if $\operatorname{tmr}(T) \le r$ and $\neg(\operatorname{tmr}(T) \le s)$ for all $s < r$.
- **Property Z** (`PropertyZ T`) holds if every minimum-rank decycling matrix of $T$ has zero diagonal ($\forall v,\, M_{v,v} = 0$).
- A decycling matrix $A$ of $O$ is **bad** (`IsBadDecycling O A`) if $A$ has a nonzero diagonal entry and for every distinct $u, w$ with $A_{u,u} A_{w,w} + A_{u,w} A_{w,u} = 1$, the diagonal vector $x \mapsto A_{x,x}$ lies in the $\mathbb{F}_2$-span of columns $u$ and $w$ of $A$. Condition $(*)$ holds for $O$ if $O$ has no bad decycling matrix.

## Basic Structural Claims (S0)

- **S0.1 (Back-arc construction):** Every back-arc list $B$ on $\mathrm{Fin}\, n$ defines a valid tournament (`IsTournament (ofBackArcs n B)`).
- **S0.2 (Dijoin closure):** The dijoin $T_1 \Rightarrow T_2$ of two tournaments is a tournament.
- **S0.3 (Iterated dijoin closure):** The $j$-fold dijoin $[T]_j$ of a tournament is a tournament.
- **S0.4 (Bound inversion ceiling):** Every bound $T$ of $\mathcal{I}_k$ satisfies $\operatorname{inv}(T) \le k + 2$.

## Claim 1 — Theorem 1(A): Explicit All-$k$ Upper Bound, $[C_3]_k$ Lower Bound, and Subtournament Decidability

- **C1.1 (Bound order upper bound):** For every $k \ge 0$, every finite tournament $T$ that is a bound of $\mathcal{I}_k$ has at most $2^{k + 3 \cdot 4^k} + 1$ vertices.
- **C1.2 (Critical-to-bound inclusion):** Every $(k + 1)$-inversion-critical tournament is a bound of $\mathcal{I}_k$.
- **C1.3 (Critical order upper bound):** For every $k \ge 0$, every $(k + 1)$-inversion-critical finite tournament has at most $2^{k + 3 \cdot 4^k} + 1$ vertices (so $m_{k+1} \le 2^{k + 3 \cdot 4^k} + 1$, equivalently $m_k \le 2^{k - 1 + 3 \cdot 4^{k - 1}} + 1$ for all $k \ge 1$).
- **C1.4 (All-$k$ subtournament decidability):** For every $k \ge 0$ and finite tournament $T$, $\operatorname{inv}(T) \le k$ if and only if every induced subtournament of $T$ on at most $2^{k + 3 \cdot 4^k} + 1$ vertices has inversion number at most $k$.
- **C1.5 (Criticality of $[C_3]_k$):** For every $k \ge 1$, the $k$-fold dijoin $[C_3]_k$ is $k$-inversion-critical.
- **C1.6 (Linear lower bound $m_k \ge 3k$):** For every $k \ge 1$, there exists a $k$-inversion-critical tournament on $3k$ vertices.
- **C1.7 (Bound lower bound on $3(k + 1)$ vertices):** For every $k \ge 0$, there exists a bound of $\mathcal{I}_k$ on $3(k + 1)$ vertices.

## Claim 2 — Theorem 1(B): Exact $k = 0$ and $k = 1$ ($L_1$) Classifications

- **C2.1 ($k = 0$ bound classification):** Every bound of $\mathcal{I}_0$ on a finite vertex set is isomorphic to $C_3$.
- **C2.2 ($C_3$ criticality):** $C_3$ is $1$-inversion-critical.
- **C2.3 (Exact $m_1 = 3$):** The greatest order of a $1$-inversion-critical tournament is $3$.
- **C2.4 (Exact $\operatorname{maxBoundOrder}(0) = 3$):** The greatest order of a bound of $\mathcal{I}_0$ is $3$.
- **C2.5 ($V_5$ criticality):** $V_5$ is $2$-inversion-critical.
- **C2.6 ($k = 1$ bound order and criticality):** Every bound of $\mathcal{I}_1$ on a finite vertex set has at most $6$ vertices and is $2$-inversion-critical.
- **C2.7 (Exact $m_2 = 6$):** The greatest order of a $2$-inversion-critical tournament is $6$.
- **C2.8 (Exact $\operatorname{maxBoundOrder}(1) = 6$):** The greatest order of a bound of $\mathcal{I}_1$ is $6$.
- **C2.9 (Sharp $\operatorname{inv} = 0$ criterion):** A finite tournament $T$ has $\operatorname{inv}(T) = 0$ if and only if every induced subtournament on at most $3$ vertices has $\operatorname{inv} = 0$.
- **C2.10 (Sharp $\operatorname{inv} \le 1$ criterion):** A finite tournament $T$ has $\operatorname{inv}(T) \le 1$ if and only if every induced subtournament on at most $6$ vertices has $\operatorname{inv} \le 1$.
- **C2.11 (Pure-kernel $L_1$ census):** Every minimal non-word of $L_1$ has length at most $5$ and encodes a tournament with inversion number at most $2$ (`CensusBound 1 5`).
- **C2.12 (Conjecture 8.10 / 11 for $\operatorname{inv} \le 3$):** Every nonempty finite tournament $T$ with $\operatorname{inv}(T) \le 3$ has a vertex $v$ such that deleting $v$ lowers the inversion number by at most $1$ (for every $j$, $\operatorname{inv}(T - v) \le j \implies \operatorname{inv}(T) \le j + 1$).

## Claim 3 — Theorem 2(A): Explicit $10$-Vertex $T_{10}$ and Its Structural Invariants

- **C3.1 ($T_{10}$ criticality):** $T_{10}$ is $3$-inversion-critical (hence $m_3 \ge 10$).
- **C3.2 ($T_{10}$ deletions):** Every one-vertex deletion $T_{10} - v$ ($v \in \mathrm{Fin}\, 10$) has inversion number exactly $2$.
- **C3.3 (Sharpness against $9$-vertex subtournaments):** $T_{10}$ satisfies $\neg(\operatorname{inv}(T_{10}) \le 2)$ while every induced subtournament of $T_{10}$ on at most $9$ vertices satisfies $\operatorname{inv} \le 2$.
- **C3.4 (Interleaved $V_5$ decomposition):** $T_{10}$ induces $V_5$ on $\{0, 1, 2, 5, 6\}$ and on $\{3, 4, 7, 8, 9\}$ (in order), and every arc between the two copies is oriented from smaller index to larger index.
- **C3.5 (Out-degrees):** The per-vertex out-degrees of $T_{10}$ are $[8, 6, 7, 5, 3, 6, 4, 2, 3, 1]$.
- **C3.6 (Sorted score sequence):** The sorted score sequence of $T_{10}$ is $[1, 2, 3, 3, 4, 5, 6, 6, 7, 8]$.
- **C3.7 (Trivial automorphism group):** Every automorphism of $T_{10}$ is the identity.
- **C3.8 (Primality / indecomposability):** Every interval $S \subseteq \mathrm{Fin}\, 10$ of $T_{10}$ is trivial ($|S| \le 1$ or $|S| = 10$).
- **C3.9 (Minimum feedback arc set):** The minimum number of backward arcs of $T_{10}$ over all linear orderings $\pi : \mathrm{Fin}\, 10 \simeq \mathrm{Fin}\, 10$ is exactly $6$.
- **C3.10 ($T_{10}$ tournament matrix rank):** $\operatorname{tmr}(T_{10}) = 2$.
- **C3.11 ($T_{10}$ deletion tournament matrix rank):** Every one-vertex deletion $T_{10} - v$ ($v \in \mathrm{Fin}\, 10$) has $\operatorname{tmr}(T_{10} - v) = 2$.
- **C3.12 ($T_{10}$ Property Z):** $T_{10}$ satisfies Property Z.
- **C3.13 ($T_{10}$ condition $(*)$):** $T_{10}$ has no bad decycling matrix.
- **C3.14 ($T_{10}$ overfullness):** $\operatorname{inv}(C_3 \Rightarrow T_{10}) = 3$.

## Claim 4 — Theorem 3(A): Conjecture 8.10 / 11 Equivalences and Consecutive-Class Order Bounds

- **C4.1 (Bounded equivalence (1) $\iff$ (2)):** For every $k \ge 0$, every nonempty finite tournament on $\mathrm{Fin}\, n$ with $\operatorname{inv}(T) \le k + 2$ has a vertex deletion lowering $\operatorname{inv}$ by at most $1$ if and only if for every $j \le k$, every bound of $\mathcal{I}_j$ has inversion number exactly $j + 1$.
- **C4.2 (Bounded equivalence (2) $\iff$ (3)):** For every $k \ge 0$, every bound of $\mathcal{I}_j$ ($j \le k$) has inversion number $j + 1$ if and only if for every $j \le k$, $\operatorname{inv}(T) \le j$ holds exactly when $T$ contains no induced $(j + 1)$-inversion-critical subtournament.
- **C4.3 (Exactness for $j \le 1$):** Every bound of $\mathcal{I}_0$ and every bound of $\mathcal{I}_1$ has inversion number $j + 1$.
- **C4.4 (Global equivalence (1) $\iff$ (2)):** Every nonempty finite tournament on $\mathrm{Fin}\, n$ has a vertex deletion lowering $\operatorname{inv}$ by at most $1$ if and only if for every $k \ge 0$, every bound of $\mathcal{I}_k$ has inversion number $k + 1$.
- **C4.5 (Global equivalence (2) $\iff$ (3)):** Every bound of every $\mathcal{I}_k$ has inversion number $k + 1$ if and only if for every $k \ge 0$, $\operatorname{inv}(T) \le k$ holds exactly when $T$ contains no induced $(k + 1)$-inversion-critical subtournament.
- **C4.6 (All-$k$ upper bound on $\mathrm{IC}_k \cup \mathrm{IC}_{k+1}$):** For every $k \ge 0$, every tournament in $\mathrm{IC}_k \cup \mathrm{IC}_{k+1}$ has at most $2^{k + 3 \cdot 4^k} + 1$ vertices (yielding $p(k) \le 2^{k + 3 \cdot 4^k} + 1$ and $f_T(k_1, k_2) \le k_2 + 2(2^{k_1 + 3 \cdot 4^{k_1}} + 1)$).
- **C4.7 (Exact order of $\mathrm{IC}_1 \cup \mathrm{IC}_2$):** The greatest order of a tournament in $\mathrm{IC}_1 \cup \mathrm{IC}_2$ is $6$ (yielding $p(1) = 6$ and $f_T(1, k_2) = k_2 + 12$).

## Claim 5 & Claim 6 — Theorems 2(B) and 3(B): Parameterized Automaton Census Bridges (Instantiated at $L_2$ with `CensusBound 2 9`)

The external $L_2$ minimal-DFA census ($720{,}067$ subset states, $18{,}237$ minimal DFA states, $161{,}956$ minimal non-words, $1{,}328$ isomorphism classes) establishes `CensusBound 2 9` (and the equivalent `FiniteAutomatonCensusHyp` in `ExactM3Bridge.lean`). Because re-executing the $720{,}067$-state subset construction exceeds pure Lean kernel compute scale (`external_compute_scale`), the formalization proves the exact general census bridge theorems unconditionally for arbitrary $(k, b)$ under `CensusBound k b` (which is already satisfied unconditionally at $(k, b) = (1, 5)$ via `censusBound_one`, and instantiated at $(2, 9)$ with $T_{10}$ gives exact $m_3 = 10$, $\operatorname{maxBoundOrder}(2) = 10$, $p(2) = 10$, and Conjecture 8.10 for $\operatorname{inv} \le 4$):

- **C5.1 (Census order bound):** Under `CensusBound k b`, every bound of $\mathcal{I}_k$ has at most $b + 1$ vertices.
- **C5.2 (Census criticality):** Under `CensusBound k b`, every bound of $\mathcal{I}_k$ is $(k + 1)$-inversion-critical.
- **C5.3 (Census exact $m_{k+1} = b + 1$):** Under `CensusBound k b`, any $(k + 1)$-inversion-critical tournament on $b + 1$ vertices proves $m_{k+1} = b + 1$ (at $k = 2, b = 9$ with $T_{10}$, this gives $m_3 = 10$).
- **C5.4 (Census exact $\operatorname{maxBoundOrder}(k) = b + 1$):** Under `CensusBound k b`, any bound of $\mathcal{I}_k$ on $b + 1$ vertices proves $\operatorname{maxBoundOrder}(k) = b + 1$ (at $k = 2, b = 9$ with $T_{10}$, this gives $\operatorname{maxBoundOrder}(2) = 10$).
- **C5.5 (Census subtournament decidability):** Under `CensusBound k b`, a finite tournament $T$ has $\operatorname{inv}(T) \le k$ if and only if every induced subtournament on at most $b + 1$ vertices has $\operatorname{inv} \le k$ (at $k = 2, b = 9$, this is the sharp $\le 10$-vertex criterion).
- **C5.6 (Census forbidden-critical criterion):** Under `CensusBound k b`, a finite tournament $T$ has $\operatorname{inv}(T) \le k$ if and only if $T$ contains no induced $(k + 1)$-inversion-critical subtournament (at $k = 2, b = 9$, forbidding $\mathrm{IC}_3$ alone decides $\operatorname{inv} \le 2$).
- **C5.7 (Census consecutive-class order bound $p(k)$):** Under `CensusBound k b` and $m_k \le b + 1$, any $(k + 1)$-inversion-critical tournament on $b + 1$ vertices proves that the greatest order in $\mathrm{IC}_k \cup \mathrm{IC}_{k+1}$ is $b + 1$ (at $k = 2, b = 9$ with $m_2 = 6 \le 10$ and $T_{10}$, this gives $p(2) = 10$ and $f_T(2, k_2) = k_2 + 20$).
- **C6.1 (Census Conjecture 8.10 / 11 resolution):** Under exactness of all bounds of $\mathcal{I}_j$ for $j < k$ and `CensusBound k b`, every nonempty finite tournament $T$ with $\operatorname{inv}(T) \le k + 2$ has a vertex deletion lowering the inversion number by at most $1$ (at $k = 2, b = 9$ using `boundsExact_one`, this proves Conjecture 8.10 / 11 for all tournaments with $\operatorname{inv}(T) \le 4$).

## Proposition 1(1) & Claim 7 — Theorem 4: Algebraic Collapse of Condition $(*)$ and Odd-$k$ Lower Bound $m_k \ge 5(k - 1)$

- **P1.1 (Algebraic collapse of condition $(*)$):** Every tournament $O$ admitting a bad decycling matrix $A$ satisfies $\operatorname{inv}(O) \le 2$ (contrapositively, every tournament with $\operatorname{inv}(O) \ge 3$ satisfies condition $(*)$ unconditionally with zero computer search).
- **P1.2 (Sharpness control for $C_3$):** $C_3$ admits a bad decycling matrix, so condition $(*)$ fails for $C_3$.
- **C7.1 (Dijoin rank and Property Z step, Lemma 2):** If $\operatorname{tmr}(O) = 2$, $\neg(\operatorname{inv}(O) \le 2)$, and $P$ has Property Z with $\operatorname{tmr}(P) = r$, then $O \Rightarrow P$ has $\operatorname{tmr}(O \Rightarrow P) = r + 2$, satisfies Property Z, and satisfies $\neg(\operatorname{inv}(O \Rightarrow P) \le r + 2)$.
- **C7.2 ($\operatorname{tmr}$ of $[T_{10}]_j$):** For every $j \ge 1$, $\operatorname{tmr}([T_{10}]_j) = 2j$.
- **C7.3 (Property Z of $[T_{10}]_j$):** For every $j \ge 1$, $[T_{10}]_j$ satisfies Property Z.
- **C7.4 (Criticality of $[T_{10}]_j$):** For every $j \ge 1$, $[T_{10}]_j$ is $(2j + 1)$-inversion-critical.
- **C7.5 (Deletions of $[T_{10}]_j$):** For every $j \ge 1$ and every vertex $v \in \mathrm{Fin}\, j \times \mathrm{Fin}\, 10$, $\operatorname{inv}([T_{10}]_j - v) = 2j$.
- **C7.6 (Odd-$k$ lower bound $m_{2j+1} \ge 10j$, i.e. $m_k \ge 5(k - 1)$):** For every $j \ge 1$, there exists a $(2j + 1)$-inversion-critical tournament on $10j$ vertices.
- **C7.7 (Even-$k$ bound lower bound $\operatorname{maxBoundOrder}(2j) \ge 10j$):** For every $j \ge 1$, there exists a bound of $\mathcal{I}_{2j}$ on $10j$ vertices.
- **C7.8 (General $[O]_j$ criticality):** More generally, for every finite $3$-inversion-critical tournament $O$ with $\operatorname{tmr}(O) = 2$ and $\operatorname{inv}(O - w) = 2$ for every $w$, and every $j \ge 1$, the $j$-fold dijoin $[O]_j$ satisfies $\operatorname{tmr}([O]_j) = 2j$, Property Z, is $(2j + 1)$-inversion-critical, and every one-vertex deletion has inversion number $2j$.

## Claim 8 — Theorem 5: Non-Overfull $13$-Vertex $4$-Critical Tournament $T_{13}$, $m_4 \ge 13$, and $m_k \ge 3k + 1$

- **C8.1 ($T_{13}$ criticality):** $T_{13}$ is $4$-inversion-critical (hence $m_4 \ge 13$).
- **C8.2 ($T_{13}$ deletions):** Every one-vertex deletion $T_{13} - v$ ($v \in \mathrm{Fin}\, 13$) has inversion number exactly $3$.
- **C8.3 ($T_{13}$ tournament matrix rank):** $\operatorname{tmr}(T_{13}) = 4$.
- **C8.4 ($T_{13}$ induces $T_{10}$):** Restricting $T_{13}$ to its first $10$ vertices $\{0, \dots, 9\}$ gives $T_{10}$ verbatim.
- **C8.5 ($T_{13}$ is not overfull):** $\operatorname{inv}(C_3 \Rightarrow T_{13}) = 5$ (in contrast to overfull $T_{10}$ with $\operatorname{inv}(C_3 \Rightarrow T_{10}) = 3$).
- **C8.6 (Criticality of $T_{13} \Rightarrow [C_3]_m$):** For every $m \ge 0$, the dijoin $T_{13} \Rightarrow [C_3]_m$ is $(4 + m)$-inversion-critical.
- **C8.7 (All-$k \ge 4$ lower bound $m_k \ge 3k + 1$):** For every $k \ge 4$, there exists a $k$-inversion-critical tournament on $3k + 1$ vertices.
- **C8.8 (All-$k \ge 3$ bound lower bound $\operatorname{maxBoundOrder}(k) \ge 3k + 4$):** For every $k \ge 3$, there exists a bound of $\mathcal{I}_k$ on $3k + 4$ vertices.

## Trust Boundary

All 70 compared statements in `Challenge.lean` are proved in `Solution.lean` (`InversionCriticalM3`) with zero `sorry`, zero `admit`, zero `native_decide`, and strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The concrete $L_2$ minimal-DFA census (`CensusBound 2 9` / `FiniteAutomatonCensusHyp`, $720{,}067$ antichain subset states, $18{,}237$ minimal DFA states, $161{,}956$ minimal non-words, $1{,}328$ isomorphism classes) is an external computation (`external_compute_scale`) passed explicitly as a theorem hypothesis rather than declared as an axiom. Generated and checked by AI systems. No human mathematician has yet refereed the proof.
