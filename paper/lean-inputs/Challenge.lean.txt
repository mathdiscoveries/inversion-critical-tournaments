/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import Mathlib

set_option autoImplicit false

/-!
# Palomar Challenge: inversion-critical tournaments and `m_3 = 10`

Self-contained statements of the main theorems of the finding, over Mathlib only.
A tournament is a relation `T : V → V → Prop` satisfying `IsTournament`; the
inversion number, bounds of `I_k = {inv ≤ k}`, inversion-critical tournaments, the
explicit tournaments `C₃`, `V₅`, `T₁₀`, `T₁₃`, dijoins, the word encoding of the
automaton census, decycling matrices and the tournament matrix rank are defined
from first principles below.

The value `m_3 = 10` is `census_maxCritical` at `k = 2`, `b = 9` with
`T = T10`: it rests on the census statement `CensusBound 2 9`, an external
computation asserting that every minimal non-word `W` of `L_2` has length
`|W| ≤ 9` (tournament order `|V(T)| = |W| + 1 ≤ 10`) and `inv(T(W)) ≤ 3`.  Its `k = 1` instance
`CensusBound 1 5` is stated here as `censusBound_one` and proved in `Solution.lean`.

Every compared statement is proved, with the same name and type, in `Solution.lean`
(via `InversionCriticalM3.MainTheorems`).
-/

@[expose] public section

namespace InversionCriticalM3.Statement

/-! ## Tournaments as relations and the inversion number -/

/-- `T` is a tournament: irreflexive, asymmetric and total on distinct vertices. -/
def IsTournament {V : Type} (T : V → V → Prop) : Prop :=
  (∀ x, ¬ T x x) ∧ (∀ x y, T x y → ¬ T y x) ∧ (∀ x y, x ≠ y → T x y ∨ T y x)

/-- Reverse every arc of `T` whose two ends both lie in the vertex set `X`. -/
def reverseIn {V : Type} (T : V → V → Prop) (X : V → Bool) : V → V → Prop :=
  fun x y => if X x && X y then T y x else T x y

/-- Reverse the arcs inside `X 0`, then inside `X 1`, and so on. -/
def reverseAll {V : Type} {k : ℕ} (T : V → V → Prop) (X : Fin k → V → Bool) :
    V → V → Prop :=
  (List.ofFn X).foldl reverseIn T

/-- `T` has no directed cycle of any length. -/
def NoCycle {V : Type} (T : V → V → Prop) : Prop :=
  ∀ x, ¬ Relation.TransGen T x x

/-- `inv(T) ≤ k`: reversing the arcs inside some `k` vertex sets makes `T` acyclic. -/
def InvLe {V : Type} (T : V → V → Prop) (k : ℕ) : Prop :=
  ∃ X : Fin k → V → Bool, NoCycle (reverseAll T X)

/-- `inv(T) = k`. -/
def InvEq {V : Type} (T : V → V → Prop) (k : ℕ) : Prop :=
  InvLe T k ∧ ∀ j, j < k → ¬ InvLe T j

/-- The tournament `T` with the vertex `v` deleted. -/
def deleteVertex {V : Type} (T : V → V → Prop) (v : V) :
    {x : V // x ≠ v} → {x : V // x ≠ v} → Prop :=
  fun x y => T x.1 y.1

/-- The subtournament of `T` induced by the vertex set `S`. -/
def induced {V : Type} (T : V → V → Prop) (S : Finset V) :
    {x : V // x ∈ S} → {x : V // x ∈ S} → Prop :=
  fun x y => T x.1 y.1

/-- `T` is `k`-inversion-critical: `inv(T) = k` and every one-vertex deletion has
inversion number below `k`. -/
def IsCritical {V : Type} (k : ℕ) (T : V → V → Prop) : Prop :=
  InvEq T k ∧ ∀ v, ∃ j, j < k ∧ InvLe (deleteVertex T v) j

/-- `T` is a bound of `I_k = {inv ≤ k}`: `inv(T) > k` while every one-vertex
deletion has inversion number at most `k`. -/
def IsBound {V : Type} (k : ℕ) (T : V → V → Prop) : Prop :=
  ¬ InvLe T k ∧ ∀ v, InvLe (deleteVertex T v) k

/-! ## The explicit tournaments -/

/-- Adjacency of the tournament on `Fin n` whose arcs run from the smaller to the
larger vertex, except for the back arcs `(i, j)` with `j < i` listed in `B`. -/
def backArcAdj (n : ℕ) (B : List (ℕ × ℕ)) (i j : Fin n) : Bool :=
  (decide (i < j) && !B.contains (j.val, i.val)) ||
    (decide (j < i) && B.contains (i.val, j.val))

/-- The tournament on `Fin n` with back arcs `B`. -/
abbrev ofBackArcs (n : ℕ) (B : List (ℕ × ℕ)) : Fin n → Fin n → Prop :=
  fun i j => backArcAdj n B i j = true

/-- The directed triangle `C₃`: `0 → 1 → 2 → 0`. -/
abbrev C3 : Fin 3 → Fin 3 → Prop :=
  ofBackArcs 3 [(2, 0)]

/-- The 5-vertex 2-inversion-critical tournament. -/
abbrev V5 : Fin 5 → Fin 5 → Prop :=
  ofBackArcs 5 [(3, 0), (3, 1), (4, 1)]

/-- The 10-vertex 3-inversion-critical tournament `T₁₀`. -/
abbrev T10 : Fin 10 → Fin 10 → Prop :=
  ofBackArcs 10 [(5, 0), (5, 1), (6, 1), (8, 3), (8, 4), (9, 4)]

/-- The 13-vertex 4-inversion-critical tournament `T₁₃`. -/
abbrev T13 : Fin 13 → Fin 13 → Prop :=
  ofBackArcs 13 [(5, 0), (5, 1), (6, 1), (10, 2), (11, 2), (8, 3), (11, 3), (8, 4), (9, 4),
    (11, 4), (11, 5), (11, 6), (10, 8), (11, 8), (12, 8), (10, 9), (11, 9), (12, 9)]

/-! ## Dijoins -/

/-- The dijoin `T₁ ⇒ T₂`: a copy of `T₁`, a copy of `T₂`, and every arc from the
first copy to the second. -/
def dijoin {V₁ V₂ : Type} (T₁ : V₁ → V₁ → Prop) (T₂ : V₂ → V₂ → Prop) :
    V₁ ⊕ V₂ → V₁ ⊕ V₂ → Prop
  | .inl a, .inl b => T₁ a b
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr a, .inr b => T₂ a b

/-- The `j`-fold dijoin `T ⇒ T ⇒ ⋯ ⇒ T` on `Fin j × V`, block by block. -/
def dijoinPow {V : Type} (T : V → V → Prop) (j : ℕ) : Fin j × V → Fin j × V → Prop :=
  fun x y => x.1 < y.1 ∨ (x.1 = y.1 ∧ T x.2 y.2)

/-! ## The word encoding and the automaton census -/

/-- The GF(2) dot product of two Boolean vectors. -/
def parityDot {k : ℕ} (a b : Fin k → Bool) : Bool :=
  (List.finRange k).foldl (fun acc i => xor acc (a i && b i)) false

/-- The tournament encoded by a word `W`: a root vertex `none` and one vertex per
letter; a letter's Boolean orients its arc with the root, and the dot product of
two labels orients the arc between two letters. -/
def wordTournament {k : ℕ} (W : List ((Fin k → Bool) × Bool)) :
    Option (Fin W.length) → Option (Fin W.length) → Prop
  | none, none => False
  | none, some i => (W[i.val]'i.isLt).2 = true
  | some i, none => (W[i.val]'i.isLt).2 = false
  | some i, some j =>
    (i < j ∧ parityDot (W[i.val]'i.isLt).1 (W[j.val]'j.isLt).1 = false) ∨
      (j < i ∧ parityDot (W[i.val]'i.isLt).1 (W[j.val]'j.isLt).1 = true)

/-- `W` is a minimal non-word of `L_k`: its tournament has inversion number above
`k`, and deleting any one letter gives a tournament with inversion number at most
`k`. -/
def IsMinNonWord {k : ℕ} (W : List ((Fin k → Bool) × Bool)) : Prop :=
  ¬ InvLe (wordTournament W) k ∧
    ∀ i : Fin W.length, InvLe (wordTournament (W.eraseIdx i.val)) k

/-- The census statement for `L_k` at length `b`: every minimal non-word has length
at most `b` and encodes a tournament with inversion number at most `k + 1`. -/
def CensusBound (k b : ℕ) : Prop :=
  ∀ W : List ((Fin k → Bool) × Bool), IsMinNonWord W →
    W.length ≤ b ∧ InvLe (wordTournament W) (k + 1)

/-! ## Decycling matrices and the tournament matrix rank -/

/-- `M` is a decycling matrix of `T`: symmetric over GF(2), and reversing exactly the
arcs `x → y` with `M x y = 1` leaves no directed cycle. -/
def IsDecycling {V : Type} (T : V → V → Prop) (M : Matrix V V (ZMod 2)) : Prop :=
  M.IsSymm ∧ NoCycle (fun x y => (M x y = 1 ∧ T y x) ∨ (M x y ≠ 1 ∧ T x y))

/-- `tmr(T) ≤ r`: some decycling matrix of `T` has rank at most `r`. -/
def TmrLe {V : Type} [Fintype V] (T : V → V → Prop) (r : ℕ) : Prop :=
  ∃ M : Matrix V V (ZMod 2), IsDecycling T M ∧ M.rank ≤ r

/-- `tmr(T) = r`. -/
def TmrEq {V : Type} [Fintype V] (T : V → V → Prop) (r : ℕ) : Prop :=
  TmrLe T r ∧ ∀ s, s < r → ¬ TmrLe T s

/-- Property Z: every decycling matrix of minimum rank has zero diagonal. -/
def PropertyZ {V : Type} [Fintype V] (T : V → V → Prop) : Prop :=
  ∀ M : Matrix V V (ZMod 2), IsDecycling T M → (∀ s, s < M.rank → ¬ TmrLe T s) →
    ∀ v, M v v = 0

/-- `A` is a bad decycling matrix of `O`: the certificate `(*)` fails at `A`. -/
def IsBadDecycling {V : Type} (O : V → V → Prop) (A : Matrix V V (ZMod 2)) : Prop :=
  IsDecycling O A ∧ (∃ v, A v v = 1) ∧
    ∀ u w, u ≠ w → A u u * A w w + A u w * A w u = 1 →
      ∃ a b : ZMod 2, ∀ x, A x x = a * A x u + b * A x w

/-! ## Structure -/

/-- Every back-arc list defines a tournament. -/
theorem isTournament_ofBackArcs (n : ℕ) (B : List (ℕ × ℕ)) :
    IsTournament (ofBackArcs n B) := by
  sorry

/-- The dijoin of two tournaments is a tournament. -/
theorem isTournament_dijoin {V₁ V₂ : Type} (T₁ : V₁ → V₁ → Prop) (T₂ : V₂ → V₂ → Prop)
    (h₁ : IsTournament T₁) (h₂ : IsTournament T₂) : IsTournament (dijoin T₁ T₂) := by
  sorry

/-- The `j`-fold dijoin of a tournament is a tournament. -/
theorem isTournament_dijoinPow {V : Type} (T : V → V → Prop) (hT : IsTournament T) (j : ℕ) :
    IsTournament (dijoinPow T j) := by
  sorry

/-- Every bound of `I_k` has inversion number at most `k + 2`. -/
theorem invLe_add_two_of_isBound {V : Type} (k : ℕ) (T : V → V → Prop) (hT : IsTournament T)
    (hB : IsBound k T) : InvLe T (k + 2) := by
  sorry

/-! ## Theorem 1, Corollaries 10–11, and Lemma 12: bounds for every k -/

/-- Theorem 1: every bound of `I_k` has at most `2 ^ (k + 3 * 4 ^ k) + 1` vertices. -/
theorem card_le_of_isBound {V : Type} [Fintype V] (k : ℕ) (T : V → V → Prop)
    (hT : IsTournament T) (hB : IsBound k T) : Fintype.card V ≤ 2 ^ (k + 3 * 4 ^ k) + 1 := by
  sorry

/-- Every `(k + 1)`-inversion-critical tournament is a bound of `I_k`. -/
theorem isBound_of_isCritical {V : Type} (k : ℕ) (T : V → V → Prop) (hT : IsTournament T)
    (hC : IsCritical (k + 1) T) : IsBound k T := by
  sorry

/-- Corollary 10 (Theorem 1): every `(k + 1)`-inversion-critical tournament has at most
`2 ^ (k + 3 * 4 ^ k) + 1` vertices. -/
theorem card_le_of_isCritical {V : Type} [Fintype V] (k : ℕ) (T : V → V → Prop)
    (hT : IsTournament T) (hC : IsCritical (k + 1) T) :
    Fintype.card V ≤ 2 ^ (k + 3 * 4 ^ k) + 1 := by
  sorry

/-- Corollary 11 (Theorem 1): `inv(T) ≤ k` is decided by the subtournaments on at most
`2 ^ (k + 3 * 4 ^ k) + 1` vertices. -/
theorem invLe_iff_induced_small {V : Type} [Fintype V] (k : ℕ) (T : V → V → Prop)
    (hT : IsTournament T) :
    InvLe T k ↔ ∀ S : Finset V, S.card ≤ 2 ^ (k + 3 * 4 ^ k) + 1 → InvLe (induced T S) k := by
  sorry

/-- The `k`-fold dijoin of `C₃` is `k`-inversion-critical. -/
theorem isCritical_dijoinPow_C3 (k : ℕ) (hk : 1 ≤ k) : IsCritical k (dijoinPow C3 k) := by
  sorry

/-- Lower bound `m_k ≥ 3k`: a `k`-inversion-critical tournament on `3k` vertices. -/
theorem exists_critical_three_mul (k : ℕ) (hk : 1 ≤ k) :
    ∃ T : Fin (3 * k) → Fin (3 * k) → Prop, IsTournament T ∧ IsCritical k T := by
  sorry

/-- A bound of `I_k` on `3 (k + 1)` vertices. -/
theorem exists_bound_three_mul_add_three (k : ℕ) :
    ∃ T : Fin (3 * (k + 1)) → Fin (3 * (k + 1)) → Prop, IsTournament T ∧ IsBound k T := by
  sorry

/-! ## Theorem 2, Lemma 13, and Corollary 14: the small cases -/

/-- Theorem 2, `k = 0`: every bound of `I_0` is isomorphic to `C₃`. -/
theorem iso_C3_of_isBound_zero {V : Type} [Fintype V] (T : V → V → Prop) (hT : IsTournament T)
    (hB : IsBound 0 T) : ∃ e : V ≃ Fin 3, ∀ x y, T x y ↔ C3 (e x) (e y) := by
  sorry

/-- `C₃` is 1-inversion-critical. -/
theorem isCritical_C3 : IsCritical 1 C3 := by
  sorry

/-- `m_1 = 3`. -/
theorem maxCritical_one :
    IsGreatest {n | ∃ T : Fin n → Fin n → Prop, IsTournament T ∧ IsCritical 1 T} 3 := by
  sorry

/-- The largest bound of `I_0` has 3 vertices. -/
theorem maxBound_zero :
    IsGreatest {n | ∃ T : Fin n → Fin n → Prop, IsTournament T ∧ IsBound 0 T} 3 := by
  sorry

/-- `V₅` is 2-inversion-critical. -/
theorem isCritical_V5 : IsCritical 2 V5 := by
  sorry

/-- Theorem 2, `k = 1`: every bound of `I_1` has at most 6 vertices and is
2-inversion-critical. -/
theorem card_le_six_of_isBound_one {V : Type} [Fintype V] (T : V → V → Prop)
    (hT : IsTournament T) (hB : IsBound 1 T) : Fintype.card V ≤ 6 ∧ IsCritical 2 T := by
  sorry

/-- `m_2 = 6`. -/
theorem maxCritical_two :
    IsGreatest {n | ∃ T : Fin n → Fin n → Prop, IsTournament T ∧ IsCritical 2 T} 6 := by
  sorry

/-- The largest bound of `I_1` has 6 vertices. -/
theorem maxBound_one :
    IsGreatest {n | ∃ T : Fin n → Fin n → Prop, IsTournament T ∧ IsBound 1 T} 6 := by
  sorry

/-- `inv(T) = 0` is decided by the subtournaments on at most 3 vertices. -/
theorem invLe_zero_iff_induced_le_three {V : Type} [Fintype V] (T : V → V → Prop)
    (hT : IsTournament T) : InvLe T 0 ↔ ∀ S : Finset V, S.card ≤ 3 → InvLe (induced T S) 0 := by
  sorry

/-- `inv(T) ≤ 1` is decided by the subtournaments on at most 6 vertices. -/
theorem invLe_one_iff_induced_le_six {V : Type} [Fintype V] (T : V → V → Prop)
    (hT : IsTournament T) : InvLe T 1 ↔ ∀ S : Finset V, S.card ≤ 6 → InvLe (induced T S) 1 := by
  sorry

/-- The `L_1` census: every minimal non-word of `L_1` has length at most 5 and
inversion number at most 2. -/
theorem censusBound_one : CensusBound 1 5 := by
  sorry

/-- Conjecture 11 for `inv(T) ≤ 3`: some vertex deletion lowers the inversion number
by at most one. -/
theorem conj11_invLe_three {V : Type} [Fintype V] [Nonempty V] (T : V → V → Prop)
    (hT : IsTournament T) (h3 : InvLe T 3) :
    ∃ v, ∀ j, InvLe (deleteVertex T v) j → InvLe T (j + 1) := by
  sorry

/-! ## The critical tournament T₁₀ -/

/-- `T₁₀` is 3-inversion-critical. -/
theorem isCritical_T10 : IsCritical 3 T10 := by
  sorry

/-- Every one-vertex deletion of `T₁₀` has inversion number exactly 2. -/
theorem invEq_T10_delete (v : Fin 10) : InvEq (deleteVertex T10 v) 2 := by
  sorry

/-- Subtournaments on at most 9 vertices do not decide `inv ≤ 2`: `T₁₀` has
`inv > 2` while all its proper subtournaments have `inv ≤ 2`. -/
theorem T10_not_induced_nine :
    ¬ InvLe T10 2 ∧ ∀ S : Finset (Fin 10), S.card ≤ 9 → InvLe (induced T10 S) 2 := by
  sorry

/-- `T₁₀` is two copies of `V₅`, on `{0, 1, 2, 5, 6}` and `{3, 4, 7, 8, 9}`, with
every arc between the copies oriented upward. -/
theorem T10_two_copies_V5 :
    (∀ a b : Fin 5, T10 ((![0, 1, 2, 5, 6] : Fin 5 → Fin 10) a)
        ((![0, 1, 2, 5, 6] : Fin 5 → Fin 10) b) ↔ V5 a b) ∧
      (∀ a b : Fin 5, T10 ((![3, 4, 7, 8, 9] : Fin 5 → Fin 10) a)
        ((![3, 4, 7, 8, 9] : Fin 5 → Fin 10) b) ↔ V5 a b) ∧
      (∀ a b : Fin 5, T10 ((![0, 1, 2, 5, 6] : Fin 5 → Fin 10) a)
        ((![3, 4, 7, 8, 9] : Fin 5 → Fin 10) b) ↔
          (![0, 1, 2, 5, 6] : Fin 5 → Fin 10) a < (![3, 4, 7, 8, 9] : Fin 5 → Fin 10) b) := by
  sorry

/-- The out-degrees of `T₁₀`. -/
theorem T10_outDegrees :
    (List.finRange 10).map (fun v => (Finset.univ.filter (fun w => T10 v w)).card) =
      [8, 6, 7, 5, 3, 6, 4, 2, 3, 1] := by
  sorry

/-- The sorted score sequence of `T₁₀`. -/
theorem T10_sortedScores :
    ((List.finRange 10).map (fun v => (Finset.univ.filter (fun w => T10 v w)).card)).mergeSort
      (fun a b => decide (a ≤ b)) = [1, 2, 3, 3, 4, 5, 6, 6, 7, 8] := by
  sorry

/-- `T₁₀` has no automorphism other than the identity. -/
theorem T10_automorphism_trivial (e : Fin 10 ≃ Fin 10)
    (he : ∀ x y, T10 x y ↔ T10 (e x) (e y)) : e = Equiv.refl (Fin 10) := by
  sorry

/-- `T₁₀` is indecomposable: its only intervals are trivial. -/
theorem T10_indecomposable (S : Finset (Fin 10))
    (hS : ∀ x, x ∉ S → (∀ s ∈ S, T10 x s) ∨ (∀ s ∈ S, T10 s x)) :
    S.card ≤ 1 ∨ S.card = 10 := by
  sorry

/-- A minimum feedback arc set of `T₁₀` has 6 arcs. -/
theorem T10_feedbackArcSet :
    IsLeast {m | ∃ π : Fin 10 ≃ Fin 10,
      (Finset.univ.filter (fun p : Fin 10 × Fin 10 => π p.2 < π p.1 ∧ T10 p.1 p.2)).card = m}
      6 := by
  sorry

/-! ## Exact values from an automaton census -/

/-- Under the `L_k` census at length `b`, every bound of `I_k` has at most `b + 1`
vertices. -/
theorem census_card_le {V : Type} [Fintype V] (k b : ℕ) (hC : CensusBound k b)
    (T : V → V → Prop) (hT : IsTournament T) (hB : IsBound k T) : Fintype.card V ≤ b + 1 := by
  sorry

/-- Under the `L_k` census at length `b`, every bound of `I_k` is
`(k + 1)`-inversion-critical. -/
theorem census_isCritical {V : Type} [Fintype V] (k b : ℕ) (hC : CensusBound k b)
    (T : V → V → Prop) (hT : IsTournament T) (hB : IsBound k T) : IsCritical (k + 1) T := by
  sorry

/-- Under the `L_k` census at length `b`, a `(k + 1)`-inversion-critical tournament
on `b + 1` vertices shows `m_(k+1) = b + 1`; with `k = 2`, `b = 9` and `T₁₀` this is
`m_3 = 10`. -/
theorem census_maxCritical (k b : ℕ) (hC : CensusBound k b)
    (T : Fin (b + 1) → Fin (b + 1) → Prop) (hT : IsTournament T)
    (hcrit : IsCritical (k + 1) T) :
    IsGreatest {n | ∃ T : Fin n → Fin n → Prop, IsTournament T ∧ IsCritical (k + 1) T}
      (b + 1) := by
  sorry

/-- Under the `L_k` census at length `b`, a bound of `I_k` on `b + 1` vertices is a
largest one. -/
theorem census_maxBound (k b : ℕ) (hC : CensusBound k b)
    (T : Fin (b + 1) → Fin (b + 1) → Prop) (hT : IsTournament T) (hB : IsBound k T) :
    IsGreatest {n | ∃ T : Fin n → Fin n → Prop, IsTournament T ∧ IsBound k T} (b + 1) := by
  sorry

/-- Under the `L_k` census at length `b`, `inv(T) ≤ k` is decided by the
subtournaments on at most `b + 1` vertices. -/
theorem census_invLe_iff_induced {V : Type} [Fintype V] (k b : ℕ) (hC : CensusBound k b)
    (T : V → V → Prop) (hT : IsTournament T) :
    InvLe T k ↔ ∀ S : Finset V, S.card ≤ b + 1 → InvLe (induced T S) k := by
  sorry

/-- Under the `L_k` census at length `b`, `inv(T) ≤ k` holds iff `T` contains no
`(k + 1)`-inversion-critical subtournament. -/
theorem census_invLe_iff_no_critical {V : Type} [Fintype V] (k b : ℕ) (hC : CensusBound k b)
    (T : V → V → Prop) (hT : IsTournament T) :
    InvLe T k ↔ ∀ S : Finset V, ¬ IsCritical (k + 1) (induced T S) := by
  sorry

/-- Under the `L_k` census at length `b` together with `m_k ≤ b + 1`, a
`(k + 1)`-inversion-critical tournament on `b + 1` vertices shows
`max(m_k, m_(k+1)) = b + 1`. -/
theorem census_maxCritical_or_pred (k b : ℕ) (hC : CensusBound k b)
    (hprev : ∀ n (T : Fin n → Fin n → Prop), IsTournament T → IsCritical k T → n ≤ b + 1)
    (T : Fin (b + 1) → Fin (b + 1) → Prop) (hT : IsTournament T)
    (hcrit : IsCritical (k + 1) T) :
    IsGreatest {n | ∃ T : Fin n → Fin n → Prop, IsTournament T ∧
      (IsCritical k T ∨ IsCritical (k + 1) T)} (b + 1) := by
  sorry

/-- Under exactness of bounds below `k` and the `L_k` census at length `b`, every nonempty
finite tournament with `inv(T) ≤ k + 2` has a vertex deletion lowering the inversion
number by at most one. -/
theorem census_conj11 {V : Type} [Fintype V] [Nonempty V] (k b : ℕ)
    (hprev : ∀ j, j < k → ∀ n (T : Fin n → Fin n → Prop), IsTournament T → IsBound j T →
      InvEq T (j + 1))
    (hC : CensusBound k b) (T : V → V → Prop) (hT : IsTournament T) (hinv : InvLe T (k + 2)) :
    ∃ v, ∀ j, InvLe (deleteVertex T v) j → InvLe T (j + 1) := by
  sorry

/-! ## Conjecture 11 and exact bounds -/

/-- Conjecture 11 up to `k + 2` holds iff every bound of `I_j`, `j ≤ k`, has
inversion number exactly `j + 1`. -/
theorem conj11_iff_boundsExact (k : ℕ) :
    (∀ n (T : Fin n → Fin n → Prop), IsTournament T → 0 < n → InvLe T (k + 2) →
      ∃ v, ∀ j, InvLe (deleteVertex T v) j → InvLe T (j + 1)) ↔
    (∀ j, j ≤ k → ∀ n (T : Fin n → Fin n → Prop), IsTournament T → IsBound j T →
      InvEq T (j + 1)) := by
  sorry

/-- Every bound of `I_j`, `j ≤ k`, has inversion number `j + 1` iff, for every
`j ≤ k`, `inv(T) ≤ j` holds exactly when `T` has no `(j + 1)`-inversion-critical
subtournament. -/
theorem boundsExact_iff_noCritical (k : ℕ) :
    (∀ j, j ≤ k → ∀ n (T : Fin n → Fin n → Prop), IsTournament T → IsBound j T →
      InvEq T (j + 1)) ↔
    (∀ j, j ≤ k → ∀ n (T : Fin n → Fin n → Prop), IsTournament T →
      (InvLe T j ↔ ∀ S : Finset (Fin n), ¬ IsCritical (j + 1) (induced T S))) := by
  sorry

/-- Every bound of `I_0` and of `I_1` is exact. -/
theorem boundsExact_one :
    ∀ j, j ≤ 1 → ∀ n (T : Fin n → Fin n → Prop), IsTournament T → IsBound j T →
      InvEq T (j + 1) := by
  sorry

/-- Global equivalence: every nonempty finite tournament has a vertex deletion lowering
its inversion number by at most one iff every bound of every `I_k` has inversion number
`k + 1`. -/
theorem conj11_all_iff_boundsExact :
    (∀ n (T : Fin n → Fin n → Prop), IsTournament T → 0 < n →
      ∃ v, ∀ j, InvLe (deleteVertex T v) j → InvLe T (j + 1)) ↔
    (∀ k n (T : Fin n → Fin n → Prop), IsTournament T → IsBound k T →
      InvEq T (k + 1)) := by
  sorry

/-- Global equivalence: every bound of every `I_k` has inversion number `k + 1` iff, for
every `k`, `inv(T) ≤ k` holds exactly when `T` contains no `(k + 1)`-inversion-critical
subtournament. -/
theorem boundsExact_all_iff_noCritical :
    (∀ k n (T : Fin n → Fin n → Prop), IsTournament T → IsBound k T →
      InvEq T (k + 1)) ↔
    (∀ k n (T : Fin n → Fin n → Prop), IsTournament T →
      (InvLe T k ↔ ∀ S : Finset (Fin n), ¬ IsCritical (k + 1) (induced T S))) := by
  sorry

/-! ## Unions of consecutive critical classes -/

/-- A tournament in `IC_k ∪ IC_(k+1)` has at most `2 ^ (k + 3 * 4 ^ k) + 1`
vertices. -/
theorem card_le_of_isCritical_or_succ {V : Type} [Fintype V] (k : ℕ) (T : V → V → Prop)
    (hT : IsTournament T) (h : IsCritical k T ∨ IsCritical (k + 1) T) :
    Fintype.card V ≤ 2 ^ (k + 3 * 4 ^ k) + 1 := by
  sorry

/-- The largest tournament in `IC_1 ∪ IC_2` has 6 vertices. -/
theorem maxCritical_one_or_two :
    IsGreatest {n | ∃ T : Fin n → Fin n → Prop, IsTournament T ∧
      (IsCritical 1 T ∨ IsCritical 2 T)} 6 := by
  sorry

/-! ## Proposition 21, Lemma 22, and Theorem 7: decycling matrices and the dijoin lower bound -/

/-- `tmr(T₁₀) = 2`. -/
theorem T10_tmrEq : TmrEq T10 2 := by
  sorry

/-- Every one-vertex deletion of `T₁₀` has `tmr(T₁₀ - v) = 2`. -/
theorem T10_delete_tmrEq (v : Fin 10) : TmrEq (deleteVertex T10 v) 2 := by
  sorry

/-- `T₁₀` has Property Z. -/
theorem T10_propertyZ : PropertyZ T10 := by
  sorry

/-- `T₁₀` satisfies the certificate `(*)`: it has no bad decycling matrix. -/
theorem T10_no_bad_decycling (A : Matrix (Fin 10) (Fin 10) (ZMod 2)) :
    ¬ IsBadDecycling T10 A := by
  sorry

/-- A tournament with a bad decycling matrix has inversion number at most 2. -/
theorem invLe_two_of_isBadDecycling {V : Type} (O : V → V → Prop) (hO : IsTournament O)
    (A : Matrix V V (ZMod 2)) (h : IsBadDecycling O A) : InvLe O 2 := by
  sorry

/-- `C₃` has a bad decycling matrix, so the certificate `(*)` fails for `C₃`. -/
theorem exists_isBadDecycling_C3 : ∃ A : Matrix (Fin 3) (Fin 3) (ZMod 2), IsBadDecycling C3 A := by
  sorry

/-- Lemma 22: if `tmr(O) = 2`, `inv(O) > 2` and `P` has Property Z with
`tmr(P) = r`, then `O ⇒ P` has `tmr = r + 2`, has Property Z and has
`inv > r + 2`. -/
theorem dijoin_tmr_propertyZ {V W : Type} [Fintype V] [Fintype W] (O : V → V → Prop)
    (P : W → W → Prop) (hO : IsTournament O) (hP : IsTournament P) (r : ℕ)
    (hOt : TmrEq O 2) (hO2 : ¬ InvLe O 2) (hPt : TmrEq P r) (hPZ : PropertyZ P) :
    TmrEq (dijoin O P) (r + 2) ∧ PropertyZ (dijoin O P) ∧ ¬ InvLe (dijoin O P) (r + 2) := by
  sorry

/-- `tmr` of the `j`-fold dijoin of `T₁₀` is `2j`. -/
theorem tmrEq_dijoinPow_T10 (j : ℕ) (hj : 1 ≤ j) : TmrEq (dijoinPow T10 j) (2 * j) := by
  sorry

/-- The `j`-fold dijoin of `T₁₀` has Property Z. -/
theorem propertyZ_dijoinPow_T10 (j : ℕ) (hj : 1 ≤ j) : PropertyZ (dijoinPow T10 j) := by
  sorry

/-- The `j`-fold dijoin of `T₁₀` is `(2j + 1)`-inversion-critical. -/
theorem isCritical_dijoinPow_T10 (j : ℕ) (hj : 1 ≤ j) :
    IsCritical (2 * j + 1) (dijoinPow T10 j) := by
  sorry

/-- Every one-vertex deletion of the `j`-fold dijoin of `T₁₀` has inversion number
exactly `2j`. -/
theorem invEq_dijoinPow_T10_delete (j : ℕ) (hj : 1 ≤ j) (v : Fin j × Fin 10) :
    InvEq (deleteVertex (dijoinPow T10 j) v) (2 * j) := by
  sorry

/-- Lower bound `m_(2j+1) ≥ 10j`. -/
theorem exists_critical_ten_mul (j : ℕ) (hj : 1 ≤ j) :
    ∃ T : Fin (10 * j) → Fin (10 * j) → Prop, IsTournament T ∧ IsCritical (2 * j + 1) T := by
  sorry

/-- A bound of `I_(2j)` on `10j` vertices. -/
theorem exists_bound_ten_mul (j : ℕ) (hj : 1 ≤ j) :
    ∃ T : Fin (10 * j) → Fin (10 * j) → Prop, IsTournament T ∧ IsBound (2 * j) T := by
  sorry

/-- General iterated-dijoin criticality: if `O` is 3-inversion-critical with `tmr(O) = 2`
and every one-vertex deletion has `inv = 2`, then for every `j ≥ 1`, `[O]_j` has
`tmr = 2j`, Property Z, is `(2j + 1)`-inversion-critical, and every one-vertex deletion
has `inv = 2j`. -/
theorem isCritical_dijoinPow_of_tmr_two {V : Type} [Fintype V] (O : V → V → Prop)
    (hO : IsTournament O) (hOt : TmrEq O 2) (hOc : IsCritical 3 O)
    (hOdel : ∀ w, InvEq (deleteVertex O w) 2) (j : ℕ) (hj : 1 ≤ j) :
    TmrEq (dijoinPow O j) (2 * j) ∧ PropertyZ (dijoinPow O j) ∧
      IsCritical (2 * j + 1) (dijoinPow O j) ∧
      ∀ v, InvEq (deleteVertex (dijoinPow O j) v) (2 * j) := by
  sorry

/-! ## Lemmas 23–26 and Theorem 8: the critical tournament T₁₃ -/

/-- `T₁₃` is 4-inversion-critical. -/
theorem isCritical_T13 : IsCritical 4 T13 := by
  sorry

/-- Every one-vertex deletion of `T₁₃` has inversion number exactly 3. -/
theorem invEq_T13_delete (v : Fin 13) : InvEq (deleteVertex T13 v) 3 := by
  sorry

/-- `tmr(T₁₃) = 4`. -/
theorem T13_tmrEq : TmrEq T13 4 := by
  sorry

/-- `T₁₃` restricted to its first 10 vertices is `T₁₀`. -/
theorem T13_restrict_T10 :
    ∀ x y : Fin 10, T13 (Fin.castAdd 3 x) (Fin.castAdd 3 y) ↔ T10 x y := by
  sorry

/-- `inv(C₃ ⇒ T₁₃) = 5`. -/
theorem invEq_dijoin_C3_T13 : InvEq (dijoin C3 T13) 5 := by
  sorry

/-- `T₁₀` is overfull: `inv(C₃ ⇒ T₁₀) = 3`. -/
theorem invEq_dijoin_C3_T10 : InvEq (dijoin C3 T10) 3 := by
  sorry

/-- `T₁₃ ⇒ [C₃]_m` is `(4 + m)`-inversion-critical. -/
theorem isCritical_dijoin_T13 (m : ℕ) : IsCritical (4 + m) (dijoin T13 (dijoinPow C3 m)) := by
  sorry

/-- Lower bound `m_k ≥ 3k + 1` for every `k ≥ 4`. -/
theorem exists_critical_three_mul_add_one (k : ℕ) (hk : 4 ≤ k) :
    ∃ T : Fin (3 * k + 1) → Fin (3 * k + 1) → Prop, IsTournament T ∧ IsCritical k T := by
  sorry

/-- A bound of `I_k` on `3k + 4` vertices for every `k ≥ 3`. -/
theorem exists_bound_three_mul_add_four (k : ℕ) (hk : 3 ≤ k) :
    ∃ T : Fin (3 * k + 4) → Fin (3 * k + 4) → Prop, IsTournament T ∧ IsBound k T := by
  sorry

end InversionCriticalM3.Statement
