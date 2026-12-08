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
# Statement-layer definitions

The definitions of `Challenge.lean`, verbatim, so that
`InversionCriticalM3.MainTheorems` proves every compared theorem under the
same name and type.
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

end InversionCriticalM3.Statement
