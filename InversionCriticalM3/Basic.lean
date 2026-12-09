/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Relation

import Mathlib.Tactic

/-!
# Finite Tournaments, Inversion Number, Bounds, and `k`-Inversion-Critical Tournaments

Foundational definitions and unconditional theorems for `InversionCriticalM3`
(Alon–Powierski–Savery–Scott–Wilmer SIDMA 2024 Question 4; Bang-Jensen–da Silva–Havet
DMTCS 2022 Problem 1.14; Pouzet–Si Kaddour–Thatte DMTCS 2022 Question 3.4):

1. **Tournaments (`Tournament V`):** irreflexive, asymmetric, complete binary relations on `V`,
   with isomorphism (`Iso`), injective pullback (`comap`), induced subtournament (`induce`,
   `induceFinset`), and vertex deletion (`delete v`).
2. **Subset Inversion & GF(2) Label Characterization:**
   - Single-set inversion `invertSet T X`, iterated inversion `invertMany T Xs`, and
     GF(2) dot-product inversion `invertByLabels T y`.
   - Exact equivalence `invertMany_edge_iff_invertByLabels`: `invertMany T Xs` reverses arc
     `u, v` iff `gf2Dot (labelOf Xs u) (labelOf Xs v) = true`.
3. **Acyclicity / Transitivity / No-3-Cycle / Linear-Order Equivalences:**
   - `isTransitive_iff_hasNo3Cycle`, `isAcyclic_iff_isTransitive`, and (on finite types)
     `isTransitive_iff_hasLinearOrder` via the in-degree bijection.
4. **Inversion Number `invNum`, Bounds, and `IC_k`:**
   - `HasInvLe T k`, heredity under `comap`/`induce`/`delete`, isomorphism invariance, and
     the unconditional `+2` vertex-addition bound `hasInvLe_delete_add_two`
     (`HasInvLe (T.delete v) k → HasInvLe T (k + 2)`).
   - Canonical `invNum T : ℕ := Nat.find (hasInvLe_exists T)` with exact characterizations.
   - `IsBound k T` (minimal obstruction to `I_k = {T | inv(T) ≤ k}`) and
     `IsInvCritical k T` (`inv(T) = k` and `∀ v, inv(T - v) ≤ k - 1`), plus the unconditional
     sandwich `k + 1 ≤ invNum T ≤ k + 2` for every bound of `I_k`.
-/

@[expose] public section

namespace InversionCriticalM3

open Finset

universe u v

/-! ## 1. Tournaments, Isomorphism, and Subtournaments -/

/-- A tournament on vertex set `V`: an orientation of the complete graph on `V`. -/
structure Tournament (V : Type u) where
  edge : V → V → Prop
  irrefl : ∀ x, ¬ edge x x
  asymm : ∀ x y, edge x y → ¬ edge y x
  total : ∀ x y, x ≠ y → edge x y ∨ edge y x

/-- Construct a tournament from a Boolean adjacency matrix. -/
def Tournament.ofBool {V : Type u} (adj : V → V → Bool)
    (hirrefl : ∀ x, adj x x = false)
    (hasymm : ∀ x y, adj x y = true → adj y x = false)
    (htotal : ∀ x y, x ≠ y → adj x y = true ∨ adj y x = true) : Tournament V where
  edge x y := adj x y = true
  irrefl x h := by rw [hirrefl x] at h; exact Bool.false_ne_true h
  asymm x y hxy hyx := by rw [hasymm x y hxy] at hyx; exact Bool.false_ne_true hyx
  total x y hne := htotal x y hne

theorem Tournament.ne_of_edge {V : Type u} (T : Tournament V) {x y : V}
    (h : T.edge x y) : x ≠ y := by
  intro heq
  subst heq
  exact T.irrefl x h

theorem Tournament.not_edge_iff {V : Type u} (T : Tournament V) {x y : V}
    (hne : x ≠ y) : ¬ T.edge x y ↔ T.edge y x := by
  constructor
  · intro h
    rcases T.total x y hne with hxy | hyx
    · exact absurd hxy h
    · exact hyx
  · intro hyx hxy
    exact T.asymm x y hxy hyx

/-- Isomorphism between two tournaments. -/
structure Iso {V₁ : Type u} {V₂ : Type v} (T₁ : Tournament V₁) (T₂ : Tournament V₂) where
  toEquiv : V₁ ≃ V₂
  map_edge : ∀ x y, T₁.edge x y ↔ T₂.edge (toEquiv x) (toEquiv y)

/-- Identity tournament isomorphism. -/
def Iso.refl {V : Type u} (T : Tournament V) : Iso T T where
  toEquiv := Equiv.refl V
  map_edge _ _ := Iff.rfl

/-- Inverse of a tournament isomorphism. -/
def Iso.symm {V₁ : Type u} {V₂ : Type v} {T₁ : Tournament V₁} {T₂ : Tournament V₂}
    (φ : Iso T₁ T₂) : Iso T₂ T₁ where
  toEquiv := φ.toEquiv.symm
  map_edge x y := by
    have h := φ.map_edge (φ.toEquiv.symm x) (φ.toEquiv.symm y)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm

/-- Composition of tournament isomorphisms. -/
def Iso.trans {V₁ : Type u} {V₂ : Type v} {V₃ : Type*}
    {T₁ : Tournament V₁} {T₂ : Tournament V₂} {T₃ : Tournament V₃}
    (φ : Iso T₁ T₂) (ψ : Iso T₂ T₃) : Iso T₁ T₃ where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  map_edge x y := (φ.map_edge x y).trans (ψ.map_edge (φ.toEquiv x) (φ.toEquiv y))

/-- Pullback of a tournament along an injective map (an induced subtournament). -/
def Tournament.comap {V : Type u} {W : Type v} (T : Tournament V)
    (f : W → V) (hf : Function.Injective f) : Tournament W where
  edge x y := T.edge (f x) (f y)
  irrefl x := T.irrefl (f x)
  asymm x y := T.asymm (f x) (f y)
  total x y hne := T.total (f x) (f y) (fun h => hne (hf h))

/-- Induced subtournament on a predicate `P : V → Prop`. -/
def Tournament.induce {V : Type u} (T : Tournament V) (P : V → Prop) :
    Tournament {x : V // P x} :=
  T.comap Subtype.val Subtype.val_injective

/-- Induced subtournament on a `Finset V`. -/
def Tournament.induceFinset {V : Type u} (T : Tournament V) (S : Finset V) :
    Tournament {x : V // x ∈ S} :=
  T.induce (· ∈ S)

/-- Deletion of a single vertex `v` from a tournament `T`. -/
def Tournament.delete {V : Type u} (T : Tournament V) (v : V) :
    Tournament {x : V // x ≠ v} :=
  T.induce (· ≠ v)

/-- Transport a tournament along an equivalence `V₁ ≃ V₂`. -/
def Tournament.reindex {V₁ : Type u} {V₂ : Type v} (T : Tournament V₁) (e : V₁ ≃ V₂) :
    Tournament V₂ :=
  T.comap e.symm e.symm.injective

/-- Canonical isomorphism `T ≃ T.reindex e`. -/
def Tournament.reindexIso {V₁ : Type u} {V₂ : Type v} (T : Tournament V₁) (e : V₁ ≃ V₂) :
    Iso T (T.reindex e) where
  toEquiv := e
  map_edge x y := by
    simp [Tournament.reindex, Tournament.comap]

/-- Deleting corresponding vertices under an isomorphism preserves isomorphism. -/
def Iso.delete {V₁ : Type u} {V₂ : Type v} {T₁ : Tournament V₁} {T₂ : Tournament V₂}
    (φ : Iso T₁ T₂) (v : V₁) : Iso (T₁.delete v) (T₂.delete (φ.toEquiv v)) where
  toEquiv :=
    { toFun := fun x => ⟨φ.toEquiv x.1, fun h => x.2 (φ.toEquiv.injective h)⟩
      invFun := fun y => ⟨φ.toEquiv.symm y.1, fun h => y.2 (by
        have h' := congrArg φ.toEquiv h
        simpa using h')⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp }
  map_edge x y := φ.map_edge x.1 y.1

/-! ## 2. Subset Inversion and the GF(2) Label Characterization -/

/-- Invert all arcs with both endpoints in the subset `X : V → Bool`. -/
def invertSet {V : Type u} (T : Tournament V) (X : V → Bool) : Tournament V where
  edge x y := if X x && X y then T.edge y x else T.edge x y
  irrefl x := by
    cases h : (X x && X x) <;> simp [T.irrefl x]
  asymm x y := by
    have hcomm : (X y && X x) = (X x && X y) := Bool.and_comm (X y) (X x)
    cases h : (X x && X y)
    · simp only [h, Bool.false_eq_true, ↓reduceIte, hcomm]
      exact T.asymm x y
    · simp only [h, ↓reduceIte, hcomm]
      exact T.asymm y x
  total x y hne := by
    have hcomm : (X y && X x) = (X x && X y) := Bool.and_comm (X y) (X x)
    cases h : (X x && X y)
    · simp only [h, Bool.false_eq_true, ↓reduceIte, hcomm]
      exact T.total x y hne
    · simp only [h, ↓reduceIte, hcomm]
      exact (T.total x y hne).symm

/-- Invert a list of subsets sequentially. -/
def invertList {V : Type u} (T : Tournament V) (Xs : List (V → Bool)) : Tournament V :=
  Xs.foldl invertSet T

/-- Invert a `k`-tuple of vertex subsets `Xs : Fin k → V → Bool`. -/
def invertMany {V : Type u} {k : ℕ} (T : Tournament V) (Xs : Fin k → V → Bool) : Tournament V :=
  invertList T (List.ofFn Xs)

/-- Characteristic vector of a vertex `x` under a `k`-tuple of subsets `Xs`. -/
def labelOf {V : Type u} {k : ℕ} (Xs : Fin k → V → Bool) (x : V) : Fin k → Bool :=
  fun i => Xs i x

/-- GF(2) dot product on `Fin k → Bool`, computed directly as a fold over `List.finRange k`. -/
def gf2Dot {k : ℕ} (a b : Fin k → Bool) : Bool :=
  (List.finRange k).foldl (fun acc i => xor acc (a i && b i)) false

private lemma foldl_xor_init {α : Type*} (f : α → Bool) (l : List α) (init : Bool) :
    l.foldl (fun acc x => xor acc (f x)) init =
      xor init (l.foldl (fun acc x => xor acc (f x)) false) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (xor init (f a)), ih (f a), Bool.xor_assoc]

theorem gf2Dot_comm {k : ℕ} (a b : Fin k → Bool) : gf2Dot a b = gf2Dot b a := by
  unfold gf2Dot
  congr 1
  funext acc i
  rw [Bool.and_comm]

theorem gf2Dot_zero_left {k : ℕ} (b : Fin k → Bool) :
    gf2Dot (fun _ => false) b = false := by
  unfold gf2Dot
  have h : ∀ l : List (Fin k),
      l.foldl (fun acc i => xor acc (false && b i)) false = false := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih => simp
  exact h (List.finRange k)

theorem gf2Dot_zero_right {k : ℕ} (a : Fin k → Bool) :
    gf2Dot a (fun _ => false) = false := by
  rw [gf2Dot_comm, gf2Dot_zero_left]

theorem gf2Dot_xor_left {k : ℕ} (a₁ a₂ b : Fin k → Bool) :
    gf2Dot (fun i => xor (a₁ i) (a₂ i)) b = xor (gf2Dot a₁ b) (gf2Dot a₂ b) := by
  unfold gf2Dot
  suffices h : ∀ l : List (Fin k),
      l.foldl (fun acc i => xor acc (xor (a₁ i) (a₂ i) && b i)) false =
        xor (l.foldl (fun acc i => xor acc (a₁ i && b i)) false)
            (l.foldl (fun acc i => xor acc (a₂ i && b i)) false) from h (List.finRange k)
  intro l
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [foldl_xor_init (fun i => xor (a₁ i) (a₂ i) && b i),
        foldl_xor_init (fun i => a₁ i && b i),
        foldl_xor_init (fun i => a₂ i && b i), ih]
    cases a₁ a <;> cases a₂ a <;> cases b a <;>
      cases (t.foldl (fun acc i => xor acc (a₁ i && b i)) false) <;>
      cases (t.foldl (fun acc i => xor acc (a₂ i && b i)) false) <;> rfl

/-- Standard dot product in `Fin k → ZMod 2`. -/
def zmodDot {k : ℕ} (a b : Fin k → ZMod 2) : ZMod 2 :=
  ∑ i : Fin k, a i * b i

/-- Embedding `Bool → ZMod 2`. -/
def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

theorem boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (xor a b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

theorem boolToZMod2_and (a b : Bool) :
    boolToZMod2 (a && b) = boolToZMod2 a * boolToZMod2 b := by
  cases a <;> cases b <;> decide

theorem boolToZMod2_gf2Dot {k : ℕ} (a b : Fin k → Bool) :
    boolToZMod2 (gf2Dot a b) = zmodDot (fun i => boolToZMod2 (a i)) (fun i => boolToZMod2 (b i)) := by
  unfold gf2Dot zmodDot
  have hfold : ∀ (l : List (Fin k)),
      boolToZMod2 (l.foldl (fun acc i => xor acc (a i && b i)) false) =
        (l.map (fun i => boolToZMod2 (a i) * boolToZMod2 (b i))).sum := by
    intro l
    induction l with
    | nil => simp [boolToZMod2]
    | cons x xs ih =>
      simp only [List.foldl_cons, Bool.false_xor, List.map_cons, List.sum_cons]
      rw [foldl_xor_init (fun i => a i && b i), boolToZMod2_xor, boolToZMod2_and, ih]
  have hfin : (Finset.univ : Finset (Fin k)) = (List.finRange k).toFinset := by
    ext i
    simp
  have hsum : ∀ (l : List (Fin k)), l.Nodup →
      (l.map (fun i => boolToZMod2 (a i) * boolToZMod2 (b i))).sum =
        ∑ i ∈ l.toFinset, boolToZMod2 (a i) * boolToZMod2 (b i) := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.sum_cons, List.toFinset_cons,
        Finset.sum_insert (by simpa using hl.1), ih hl.2]
  rw [hfold, hfin, ← hsum (List.finRange k) (List.nodup_finRange k)]

/-- Invert a tournament `T` directly from vertex labels `y : V → Fin k → Bool`,
flipping arc `(u, v)` iff `gf2Dot (y u) (y v) = true`. -/
def invertByLabels {V : Type u} {k : ℕ} (T : Tournament V) (y : V → Fin k → Bool) :
    Tournament V where
  edge u v := if gf2Dot (y u) (y v) then T.edge v u else T.edge u v
  irrefl u := by
    cases h : gf2Dot (y u) (y u) <;> simp [T.irrefl u]
  asymm u v := by
    rw [gf2Dot_comm (y v) (y u)]
    cases h : gf2Dot (y u) (y v)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact T.asymm u v
    · simp only [↓reduceIte]
      exact T.asymm v u
  total u v hne := by
    rw [gf2Dot_comm (y v) (y u)]
    cases h : gf2Dot (y u) (y v)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact T.total u v hne
    · simp only [↓reduceIte]
      exact (T.total u v hne).symm

/-- Exact parity characterization of iterated list inversion. -/
theorem invertList_edge_iff {V : Type u} (T : Tournament V) (Xs : List (V → Bool)) (u v : V) :
    (invertList T Xs).edge u v ↔
      if Xs.foldl (fun acc X => xor acc (X u && X v)) false then T.edge v u else T.edge u v := by
  induction Xs generalizing T with
  | nil => simp [invertList]
  | cons X Xs ih =>
    simp only [invertList, List.foldl_cons, Bool.false_xor] at ih ⊢
    rw [ih (invertSet T X)]
    rw [foldl_xor_init (fun Y => Y u && Y v) Xs (X u && X v)]
    cases hXu : X u <;> cases hXv : X v <;>
      cases hRest : Xs.foldl (fun acc Y => xor acc (Y u && Y v)) false <;>
      simp [invertSet, hXu, hXv]

/-- Exact GF(2) label characterization: `invertMany T Xs` flips `(u, v)` iff
`gf2Dot (labelOf Xs u) (labelOf Xs v) = true`. -/
theorem invertMany_edge_iff_invertByLabels {V : Type u} {k : ℕ}
    (T : Tournament V) (Xs : Fin k → V → Bool) (u v : V) :
    (invertMany T Xs).edge u v ↔ (invertByLabels T (labelOf Xs)).edge u v := by
  unfold invertMany invertByLabels labelOf gf2Dot
  rw [invertList_edge_iff]
  have hfold :
      (List.ofFn Xs).foldl (fun acc X => xor acc (X u && X v)) false =
        (List.finRange k).foldl (fun acc i => xor acc (Xs i u && Xs i v)) false := by
    rw [List.ofFn_eq_map, List.foldl_map]
  rw [hfold]

/-- Subset family reconstructed from vertex labels `y : V → Fin k → Bool`. -/
def setsOfLabels {V : Type u} {k : ℕ} (y : V → Fin k → Bool) : Fin k → V → Bool :=
  fun i v => y v i

theorem invertMany_setsOfLabels_edge_iff {V : Type u} {k : ℕ}
    (T : Tournament V) (y : V → Fin k → Bool) (u v : V) :
    (invertMany T (setsOfLabels y)).edge u v ↔ (invertByLabels T y).edge u v :=
  invertMany_edge_iff_invertByLabels T (setsOfLabels y) u v

/-! ## 3. Acyclicity, Transitivity, No-3-Cycle, and Linear Ordering -/

/-- A tournament is transitive iff `u → v` and `v → w` imply `u → w`. -/
def IsTransitive {V : Type u} (T : Tournament V) : Prop :=
  ∀ u v w, T.edge u v → T.edge v w → T.edge u w

/-- A tournament has no directed 3-cycle. -/
def HasNo3Cycle {V : Type u} (T : Tournament V) : Prop :=
  ∀ u v w, ¬ (T.edge u v ∧ T.edge v w ∧ T.edge w u)

/-- A tournament is acyclic iff `T.edge` has no directed cycle of any length. -/
def IsAcyclic {V : Type u} (T : Tournament V) : Prop :=
  ∀ u, ¬ Relation.TransGen T.edge u u

/-- A finite tournament admits a linear ordering of its vertices. -/
def HasLinearOrder {V : Type u} [Fintype V] (T : Tournament V) : Prop :=
  ∃ e : V ≃ Fin (Fintype.card V), ∀ u v, T.edge u v ↔ e u < e v

theorem isTransitive_iff_hasNo3Cycle {V : Type u} (T : Tournament V) :
    IsTransitive T ↔ HasNo3Cycle T := by
  constructor
  · intro htr u v w ⟨huv, hvw, hwu⟩
    exact T.asymm u w (htr u v w huv hvw) hwu
  · intro hno u v w huv hvw
    have hne : u ≠ w := by
      intro heq
      subst heq
      exact T.asymm u v huv hvw
    rcases T.total u w hne with huw | hwu
    · exact huw
    · exact False.elim (hno u v w ⟨huv, hvw, hwu⟩)

theorem isAcyclic_iff_isTransitive {V : Type u} (T : Tournament V) :
    IsAcyclic T ↔ IsTransitive T := by
  constructor
  · intro hacyc
    rw [isTransitive_iff_hasNo3Cycle]
    intro u v w ⟨huv, hvw, hwu⟩
    have hpath : Relation.TransGen T.edge u u :=
      Relation.TransGen.tail (Relation.TransGen.tail (Relation.TransGen.single huv) hvw) hwu
    exact hacyc u hpath
  · intro htr u hpath
    have hstep : ∀ {a b}, Relation.TransGen T.edge a b → T.edge a b := by
      intro a b hab
      induction hab with
      | single h => exact h
      | tail _ hbc ih => exact htr _ _ _ ih hbc
    exact T.irrefl u (hstep hpath)

theorem isAcyclic_iff_hasNo3Cycle {V : Type u} (T : Tournament V) :
    IsAcyclic T ↔ HasNo3Cycle T :=
  (isAcyclic_iff_isTransitive T).trans (isTransitive_iff_hasNo3Cycle T)

theorem isAcyclic_congr {V : Type u} {T₁ T₂ : Tournament V}
    (h : ∀ u v, T₁.edge u v ↔ T₂.edge u v) : IsAcyclic T₁ ↔ IsAcyclic T₂ := by
  rw [isAcyclic_iff_hasNo3Cycle, isAcyclic_iff_hasNo3Cycle]
  constructor <;> intro hno u v w ⟨h1, h2, h3⟩
  · exact hno u v w ⟨(h u v).2 h1, (h v w).2 h2, (h w u).2 h3⟩
  · exact hno u v w ⟨(h u v).1 h1, (h v w).1 h2, (h w u).1 h3⟩

theorem isTransitive_iff_hasLinearOrder {V : Type u} [Fintype V] (T : Tournament V) :
    IsTransitive T ↔ HasLinearOrder T := by
  classical
  constructor
  · intro htr
    let inSet : V → Finset V := fun u => Finset.univ.filter (fun w => T.edge w u)
    have hlt_card : ∀ u, (inSet u).card < Fintype.card V := by
      intro u
      have hss : inSet u ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, ?_⟩
        intro heq
        have hu : u ∈ inSet u := by rw [heq]; exact Finset.mem_univ u
        simp only [inSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact T.irrefl u hu
      exact Finset.card_lt_card hss
    let f : V → Fin (Fintype.card V) := fun u => ⟨(inSet u).card, hlt_card u⟩
    have hf_mono : ∀ u v, T.edge u v → f u < f v := by
      intro u v huv
      change (inSet u).card < (inSet v).card
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨u, ?_, ?_⟩
        · simp [inSet, huv]
        · simp [inSet, T.irrefl u]
      · intro w hw
        simp only [inSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact htr w u v hw huv
    have hf_inj : Function.Injective f := by
      intro u v huv
      by_contra hne
      rcases T.total u v hne with h | h
      · exact ne_of_lt (hf_mono u v h) huv
      · exact ne_of_gt (hf_mono v u h) huv
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).2 ⟨hf_inj, (Fintype.card_fin _).symm⟩
    refine ⟨Equiv.ofBijective f hf_bij, ?_⟩
    intro u v
    constructor
    · exact hf_mono u v
    · intro hlt
      have hne : u ≠ v := by
        intro heq
        subst heq
        exact lt_irrefl _ hlt
      rcases T.total u v hne with huv | hvu
      · exact huv
      · exact False.elim (lt_asymm hlt (hf_mono v u hvu))
  · rintro ⟨e, he⟩ u v w huv hvw
    rw [he] at huv hvw ⊢
    exact lt_trans huv hvw

theorem isTransitive_comap {V : Type u} {W : Type v} {T : Tournament V}
    (hT : IsTransitive T) (f : W → V) (hf : Function.Injective f) :
    IsTransitive (T.comap f hf) :=
  fun _ _ _ huv hvw => hT _ _ _ huv hvw

theorem isAcyclic_iso {V₁ : Type u} {V₂ : Type v} {T₁ : Tournament V₁} {T₂ : Tournament V₂}
    (φ : Iso T₁ T₂) : IsAcyclic T₁ ↔ IsAcyclic T₂ := by
  rw [isAcyclic_iff_isTransitive, isAcyclic_iff_isTransitive]
  constructor
  · intro htr u v w huv hvw
    have h1 := (φ.map_edge (φ.toEquiv.symm u) (φ.toEquiv.symm v)).2 (by simpa using huv)
    have h2 := (φ.map_edge (φ.toEquiv.symm v) (φ.toEquiv.symm w)).2 (by simpa using hvw)
    have h3 := (φ.map_edge (φ.toEquiv.symm u) (φ.toEquiv.symm w)).1 (htr _ _ _ h1 h2)
    simpa using h3
  · intro htr u v w huv hvw
    exact (φ.map_edge u w).2 (htr _ _ _ ((φ.map_edge u v).1 huv) ((φ.map_edge v w).1 hvw))

theorem exists_max_of_isTransitive {V : Type u} (T : Tournament V) (hT : IsTransitive T)
    (S : Finset V) (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S, x ≠ m → T.edge x m := by
  classical
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hS)
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hmax⟩ := ih hs
      have hne : a ≠ m := fun h => ha (h ▸ hm)
      rcases T.total a m hne with ham | hma
      · refine ⟨m, Finset.mem_insert_of_mem hm, ?_⟩
        intro x hx hxm
        rcases Finset.mem_insert.1 hx with rfl | hxs
        · exact ham
        · exact hmax x hxs hxm
      · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
        intro x hx hxa
        rcases Finset.mem_insert.1 hx with rfl | hxs
        · exact absurd rfl hxa
        · by_cases hxm : x = m
          · subst hxm; exact hma
          · exact hT x m a (hmax x hxs hxm) hma
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      refine ⟨a, Finset.mem_singleton_self a, ?_⟩
      intro x hx hxa
      exact absurd (Finset.mem_singleton.1 hx) hxa

/-! ## 4. Inversion Number `HasInvLe`, `+2` Bound, `invNum`, Bounds, and `IC_k` -/

/-- `HasInvLe T k` asserts that `T` can be made acyclic by inverting `k` vertex subsets. -/
def HasInvLe {V : Type u} (T : Tournament V) (k : ℕ) : Prop :=
  ∃ Xs : Fin k → V → Bool, IsAcyclic (invertMany T Xs)

theorem hasInvLe_iff_labels {V : Type u} (T : Tournament V) (k : ℕ) :
    HasInvLe T k ↔ ∃ y : V → Fin k → Bool, IsTransitive (invertByLabels T y) := by
  constructor
  · rintro ⟨Xs, hacyc⟩
    refine ⟨labelOf Xs, ?_⟩
    rw [← isAcyclic_iff_isTransitive]
    exact (isAcyclic_congr (invertMany_edge_iff_invertByLabels T Xs)).1 hacyc
  · rintro ⟨y, htr⟩
    refine ⟨setsOfLabels y, ?_⟩
    rw [isAcyclic_congr (invertMany_setsOfLabels_edge_iff T y), isAcyclic_iff_isTransitive]
    exact htr

theorem hasInvLe_iff_labels_no3Cycle {V : Type u} (T : Tournament V) (k : ℕ) :
    HasInvLe T k ↔ ∃ y : V → Fin k → Bool, HasNo3Cycle (invertByLabels T y) := by
  rw [hasInvLe_iff_labels]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, (isTransitive_iff_hasNo3Cycle _).1 hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, (isTransitive_iff_hasNo3Cycle _).2 hy⟩

theorem hasInvLe_zero_iff {V : Type u} (T : Tournament V) :
    HasInvLe T 0 ↔ IsAcyclic T := by
  rw [hasInvLe_iff_labels, isAcyclic_iff_isTransitive]
  constructor
  · rintro ⟨y, htr⟩
    have heq : ∀ u v, (invertByLabels T y).edge u v ↔ T.edge u v := by
      intro u v
      simp [invertByLabels, gf2Dot]
    intro u v w huv hvw
    exact (heq u w).1 (htr u v w ((heq u v).2 huv) ((heq v w).2 hvw))
  · intro htr
    refine ⟨fun _ i => Fin.elim0 i, ?_⟩
    intro u v w huv hvw
    have heq : ∀ a b, (invertByLabels T (fun _ i => Fin.elim0 i)).edge a b ↔ T.edge a b := by
      intro a b
      simp [invertByLabels, gf2Dot]
    exact (heq u w).2 (htr u v w ((heq u v).1 huv) ((heq v w).1 hvw))

theorem HasInvLe.mono {V : Type u} {T : Tournament V} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : HasInvLe T k₁) : HasInvLe T k₂ := by
  rw [hasInvLe_iff_labels] at h ⊢
  obtain ⟨y, hy⟩ := h
  let y' : V → Fin k₂ → Bool := fun v i =>
    if hi : i.val < k₁ then y v ⟨i.val, hi⟩ else false
  have hdot : ∀ u v, gf2Dot (y' u) (y' v) = gf2Dot (y u) (y v) := by
    intro u v
    have hmul : ∀ n (a b : Fin n → Bool),
        gf2Dot a b = (List.range n).foldl
          (fun acc j => if hj : j < n then xor acc (a ⟨j, hj⟩ && b ⟨j, hj⟩) else acc) false := by
      intro n a b
      unfold gf2Dot
      have hr : List.finRange n = (List.range n).pmap (fun j hj => ⟨j, hj⟩) (fun _ h => List.mem_range.1 h) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2; simp
      rw [hr]
      have aux : ∀ (l : List ℕ) (hl : ∀ j ∈ l, j < n) (init : Bool),
          (l.pmap (fun j hj => (⟨j, hj⟩ : Fin n)) hl).foldl (fun acc i => xor acc (a i && b i)) init =
            l.foldl (fun acc j => if hj : j < n then xor acc (a ⟨j, hj⟩ && b ⟨j, hj⟩) else acc) init := by
        intro l hl init
        induction l generalizing init with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.pmap, List.foldl_cons]
          have hx : x < n := hl x List.mem_cons_self
          simp only [hx, ↓reduceDIte]
          exact ih (fun j hj => hl j (List.mem_cons_of_mem x hj)) _
      exact aux (List.range n) (fun _ h => List.mem_range.1 h) false
    rw [hmul k₂ (y' u) (y' v), hmul k₁ (y u) (y v)]
    have hsplit : List.range k₂ = List.range k₁ ++ (List.range (k₂ - k₁)).map (· + k₁) := by
      have hk2 : k₂ = k₁ + (k₂ - k₁) := (Nat.add_sub_cancel' hk).symm
      conv_lhs => rw [hk2, List.range_add]
      congr 1
      apply List.map_congr_left
      intro a _
      omega
    rw [hsplit, List.foldl_append]
    have hleft : ∀ (l : List ℕ) (hl : ∀ j ∈ l, j < k₁) (init : Bool),
        l.foldl (fun acc j => if hj : j < k₂ then xor acc (y' u ⟨j, hj⟩ && y' v ⟨j, hj⟩) else acc) init =
          l.foldl (fun acc j => if hj : j < k₁ then xor acc (y u ⟨j, hj⟩ && y v ⟨j, hj⟩) else acc) init := by
      intro l hl init
      induction l generalizing init with
      | nil => rfl
      | cons x xs ih =>
        have hx1 : x < k₁ := hl x List.mem_cons_self
        have hx2 : x < k₂ := lt_of_lt_of_le hx1 hk
        simp only [List.foldl_cons, hx1, hx2, ↓reduceDIte, y']
        exact ih (fun j hj => hl j (List.mem_cons_of_mem x hj)) _
    have hright : ∀ (l : List ℕ) (hl : ∀ j ∈ l, k₁ ≤ j) (init : Bool),
        l.foldl (fun acc j => if hj : j < k₂ then xor acc (y' u ⟨j, hj⟩ && y' v ⟨j, hj⟩) else acc) init = init := by
      intro l hl init
      induction l generalizing init with
      | nil => rfl
      | cons x xs ih =>
        have hnot : ¬ x < k₁ := not_lt.2 (hl x List.mem_cons_self)
        simp only [List.foldl_cons]
        have hstep : (if hj : x < k₂ then xor init (y' u ⟨x, hj⟩ && y' v ⟨x, hj⟩) else init) = init := by
          split_ifs with hj
          · simp [y', hnot]
          · rfl
        rw [hstep]
        exact ih (fun j hj => hl j (List.mem_cons_of_mem x hj)) init
    rw [hright _ (by intro j hj; obtain ⟨a, _, rfl⟩ := List.mem_map.1 hj; omega)]
    exact hleft (List.range k₁) (fun _ h => List.mem_range.1 h) false
  refine ⟨y', ?_⟩
  intro u v w huv hvw
  simp only [invertByLabels, hdot] at huv hvw ⊢
  exact hy u v w huv hvw

theorem HasInvLe.comap {V : Type u} {W : Type v} {T : Tournament V} {k : ℕ}
    (h : HasInvLe T k) (f : W → V) (hf : Function.Injective f) :
    HasInvLe (T.comap f hf) k := by
  rw [hasInvLe_iff_labels] at h ⊢
  obtain ⟨y, hy⟩ := h
  refine ⟨fun w => y (f w), ?_⟩
  intro u v w huv hvw
  exact hy (f u) (f v) (f w) huv hvw

theorem HasInvLe.induce {V : Type u} {T : Tournament V} {k : ℕ}
    (h : HasInvLe T k) (P : V → Prop) : HasInvLe (T.induce P) k :=
  h.comap Subtype.val Subtype.val_injective

theorem HasInvLe.induceFinset {V : Type u} {T : Tournament V} {k : ℕ}
    (h : HasInvLe T k) (S : Finset V) : HasInvLe (T.induceFinset S) k :=
  h.induce (· ∈ S)

theorem HasInvLe.delete {V : Type u} {T : Tournament V} {k : ℕ}
    (h : HasInvLe T k) (v : V) : HasInvLe (T.delete v) k :=
  h.induce (· ≠ v)

theorem HasInvLe.iso {V₁ : Type u} {V₂ : Type v} {T₁ : Tournament V₁} {T₂ : Tournament V₂}
    {k : ℕ} (φ : Iso T₁ T₂) : HasInvLe T₁ k ↔ HasInvLe T₂ k := by
  constructor
  · intro h
    have h' := h.comap φ.toEquiv.symm φ.toEquiv.symm.injective
    rw [hasInvLe_iff_labels] at h' ⊢
    obtain ⟨y, hy⟩ := h'
    refine ⟨y, ?_⟩
    intro u v w huv hvw
    have hed : ∀ a b, (invertByLabels (T₁.comap φ.toEquiv.symm φ.toEquiv.symm.injective) y).edge a b ↔
        (invertByLabels T₂ y).edge a b := by
      intro a b
      simp only [invertByLabels, Tournament.comap]
      cases gf2Dot (y a) (y b) <;> simp [φ.map_edge]
    exact (hed u w).1 (hy u v w ((hed u v).2 huv) ((hed v w).2 hvw))
  · intro h
    have h' := h.comap φ.toEquiv φ.toEquiv.injective
    rw [hasInvLe_iff_labels] at h' ⊢
    obtain ⟨y, hy⟩ := h'
    refine ⟨y, ?_⟩
    intro u v w huv hvw
    have hed : ∀ a b, (invertByLabels (T₂.comap φ.toEquiv φ.toEquiv.injective) y).edge a b ↔
        (invertByLabels T₁ y).edge a b := by
      intro a b
      simp only [invertByLabels, Tournament.comap]
      cases gf2Dot (y a) (y b) <;> simp [φ.map_edge]
    exact (hed u w).1 (hy u v w ((hed u v).2 huv) ((hed v w).2 hvw))

/-- Adding one vertex increases the inversion number by at most 2: invert the `k` sets
for `T - v`, then invert `A = N^+(v)` and `A ∪ {v}` so `v` becomes a sink while all arcs
inside `T - v` flip an even number of times. -/
theorem hasInvLe_delete_add_two {V : Type u} (T : Tournament V) (v : V) {k : ℕ}
    (h : HasInvLe (T.delete v) k) : HasInvLe T (k + 2) := by
  classical
  obtain ⟨Xs, hacyc⟩ := h
  let ext : Fin k → V → Bool := fun i u =>
    if hu : u ≠ v then Xs i ⟨u, hu⟩ else false
  let T1 : Tournament V := invertMany T ext
  let A : V → Bool := fun u => decide (T.edge v u)
  let B : V → Bool := fun u => decide (u = v ∨ T.edge v u)
  let Ys : Fin (k + 2) → V → Bool := fun i =>
    if h1 : i.val < k then ext ⟨i.val, h1⟩
    else if i.val = k then A
    else B
  have hlist : List.ofFn Ys = List.ofFn ext ++ [A, B] := by
    apply List.ext_getElem
    · simp
    · intro idx h1 h2
      simp only [List.length_ofFn] at h1
      simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
      by_cases hlt : idx < k
      · simp [Ys, hlt]
      · simp only [hlt, ↓reduceDIte]
        by_cases heq : idx = k
        · subst heq
          simp [Ys]
        · have heq2 : idx - k = 1 := by omega
          simp [Ys, hlt, heq, heq2]
  have hinv_eq : ∀ x y, (invertMany T Ys).edge x y ↔ (invertSet (invertSet T1 A) B).edge x y := by
    intro x y
    unfold invertMany invertList T1
    rw [hlist, List.foldl_append]
    rfl
  have hT1_del : ∀ (x y : {u : V // u ≠ v}), T1.edge x.1 y.1 ↔ (invertMany (T.delete v) Xs).edge x y := by
    intro x y
    rw [invertMany_edge_iff_invertByLabels, invertMany_edge_iff_invertByLabels]
    have hdot : gf2Dot (labelOf ext x.1) (labelOf ext y.1) = gf2Dot (labelOf Xs x) (labelOf Xs y) := by
      congr 1 <;> funext i <;> simp [labelOf, ext, x.2, y.2]
    simp [invertByLabels, Tournament.delete, Tournament.induce, Tournament.comap, hdot]
  have hT1_v : ∀ u, u ≠ v → (T1.edge v u ↔ T.edge v u) := by
    intro u _
    rw [invertMany_edge_iff_invertByLabels]
    have hv0 : labelOf ext v = fun _ => false := by
      funext i; simp [labelOf, ext]
    simp [invertByLabels, hv0, gf2Dot_zero_left]
  have hAu : ∀ u, u ≠ v → B u = A u := by
    intro u hu
    simp [A, B, hu]
  have hT2_final : ∀ x y,
      (invertSet (invertSet T1 A) B).edge x y ↔
        (x ≠ v ∧ y = v) ∨ (x ≠ v ∧ y ≠ v ∧ T1.edge x y) := by
    intro x y
    by_cases hx : x = v
    · subst hx
      by_cases hy : y = x
      · subst hy; simp [(invertSet (invertSet T1 A) B).irrefl y]
      · have hAv : A x = false := by simp [A, T.irrefl x]
        have hBv : B x = true := by simp [B]
        have hBy : B y = A y := hAu y hy
        simp only [invertSet, hBv, Bool.true_and, hBy, hAv, Bool.false_and, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, false_and, or_self,
          iff_false]
        cases hAy : A y
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hnot : ¬ T.edge x y := by simpa [A] using hAy
          exact fun h => hnot ((hT1_v y hy).1 h)
        · simp only [↓reduceIte]
          have hvy : T.edge x y := by simpa [A] using hAy
          have hT1vy : T1.edge x y := (hT1_v y hy).2 hvy
          exact T1.asymm x y hT1vy
    · by_cases hy : y = v
      · subst hy
        have hAv : A y = false := by simp [A, T.irrefl y]
        have hBv : B y = true := by simp [B]
        have hBx : B x = A x := hAu x hx
        simp only [invertSet, hBv, Bool.and_true, hBx, hAv, Bool.and_false, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, ne_eq, hx, not_false_eq_true, and_self, true_or,
          iff_true]
        cases hAx_val : A x
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hnot : ¬ T.edge y x := by simpa [A] using hAx_val
          exact (T1.not_edge_iff (Ne.symm hx)).1 (fun h => hnot ((hT1_v x hx).1 h))
        · simp only [↓reduceIte]
          have hyx : T.edge y x := by simpa [A] using hAx_val
          exact (hT1_v x hx).2 hyx
      · have hBx : B x = A x := hAu x hx
        have hBy : B y = A y := hAu y hy
        simp only [invertSet, hBx, hBy, ne_eq, hx, hy, not_false_eq_true, and_false,
          true_and, false_or]
        cases hAxv : A x <;> cases hAyv : A y <;> simp
  refine ⟨Ys, ?_⟩
  rw [isAcyclic_congr hinv_eq, isAcyclic_iff_isTransitive]
  have hT1_tr : IsTransitive (invertMany (T.delete v) Xs) :=
    (isAcyclic_iff_isTransitive _).1 hacyc
  intro x y z hxy hyz
  rw [hT2_final] at hxy hyz ⊢
  rcases hxy with ⟨hx, rfl⟩ | ⟨hx, hy, hT1xy⟩
  · rcases hyz with ⟨hcontra, _⟩ | ⟨hcontra, _⟩ <;> exact absurd rfl hcontra
  · rcases hyz with ⟨_, rfl⟩ | ⟨_, hz, hT1yz⟩
    · exact Or.inl ⟨hx, rfl⟩
    · refine Or.inr ⟨hx, hz, ?_⟩
      exact (hT1_del ⟨x, hx⟩ ⟨z, hz⟩).2
        (hT1_tr ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
          ((hT1_del ⟨x, hx⟩ ⟨y, hy⟩).1 hT1xy)
          ((hT1_del ⟨y, hy⟩ ⟨z, hz⟩).1 hT1yz))

/-- Every finite tournament has a finite inversion number (at most `2 * |V|`). -/
theorem hasInvLe_exists {V : Type u} [Fintype V] (T : Tournament V) :
    ∃ k : ℕ, HasInvLe T k := by
  suffices h : ∀ n (W : Type u) [Fintype W] (S : Tournament W),
      Fintype.card W = n → ∃ k, HasInvLe S k from h (Fintype.card V) V T rfl
  intro n
  induction n with
  | zero =>
    intro W _ S hcard
    refine ⟨0, ?_⟩
    rw [hasInvLe_zero_iff, isAcyclic_iff_isTransitive]
    intro u
    exact False.elim (Fintype.card_eq_zero_iff.1 hcard |>.false u)
  | succ m ih =>
    intro W _ S hcard
    classical
    have hne : Nonempty W := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨v⟩ := hne
    have hcard_del : Fintype.card {u : W // u ≠ v} = m := by
      rw [Fintype.card_subtype_compl, hcard, Fintype.card_unique]
      omega
    obtain ⟨k, hk⟩ := ih {u : W // u ≠ v} (S.delete v) hcard_del
    exact ⟨k + 2, hasInvLe_delete_add_two S v hk⟩

/-- The inversion number `inv(T)` of a finite tournament `T`. -/
noncomputable def invNum {V : Type u} [Fintype V] (T : Tournament V) : ℕ := by
  classical
  exact Nat.find (hasInvLe_exists T)

theorem invNum_spec {V : Type u} [Fintype V] (T : Tournament V) :
    HasInvLe T (invNum T) := by
  classical
  exact Nat.find_spec (hasInvLe_exists T)

theorem invNum_le_iff {V : Type u} [Fintype V] (T : Tournament V) (k : ℕ) :
    invNum T ≤ k ↔ HasInvLe T k := by
  classical
  constructor
  · intro hle
    exact (invNum_spec T).mono hle
  · intro hk
    exact Nat.find_min' (hasInvLe_exists T) hk

theorem lt_invNum_iff {V : Type u} [Fintype V] (T : Tournament V) (k : ℕ) :
    k < invNum T ↔ ¬ HasInvLe T k := by
  rw [← not_le, invNum_le_iff]

theorem invNum_eq_iff {V : Type u} [Fintype V] (T : Tournament V) (k : ℕ) :
    invNum T = k ↔ HasInvLe T k ∧ (k = 0 ∨ ¬ HasInvLe T (k - 1)) := by
  constructor
  · intro heq
    subst heq
    refine ⟨invNum_spec T, ?_⟩
    by_cases h0 : invNum T = 0
    · exact Or.inl h0
    · right
      rw [← lt_invNum_iff]
      omega
  · rintro ⟨hk, h0 | hprev⟩
    · subst h0
      exact Nat.eq_zero_of_le_zero ((invNum_le_iff T 0).2 hk)
    · have hle : invNum T ≤ k := (invNum_le_iff T k).2 hk
      have hgt : k - 1 < invNum T := (lt_invNum_iff T (k - 1)).2 hprev
      omega

theorem invNum_comap_le {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    (T : Tournament V) (f : W → V) (hf : Function.Injective f) :
    invNum (T.comap f hf) ≤ invNum T :=
  (invNum_le_iff _ _).2 ((invNum_spec T).comap f hf)

theorem invNum_delete_le {V : Type u} [Fintype V] [DecidableEq V]
    (T : Tournament V) (v : V) :
    invNum (T.delete v) ≤ invNum T :=
  invNum_comap_le T Subtype.val Subtype.val_injective

theorem invNum_le_delete_add_two {V : Type u} [Fintype V] [DecidableEq V]
    (T : Tournament V) (v : V) :
    invNum T ≤ invNum (T.delete v) + 2 :=
  (invNum_le_iff T _).2 (hasInvLe_delete_add_two T v (invNum_spec (T.delete v)))

theorem invNum_iso {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    {T₁ : Tournament V₁} {T₂ : Tournament V₂} (φ : Iso T₁ T₂) :
    invNum T₁ = invNum T₂ := by
  apply le_antisymm
  · exact (invNum_le_iff T₁ _).2 ((HasInvLe.iso φ).2 (invNum_spec T₂))
  · exact (invNum_le_iff T₂ _).2 ((HasInvLe.iso φ).1 (invNum_spec T₁))

/-- A tournament `T` is a **bound** (minimal forbidden obstruction) of `I_k = {inv ≤ k}` iff
`inv(T) > k` and every one-vertex deletion `T - v` satisfies `inv(T - v) ≤ k`. -/
def IsBound {V : Type u} (k : ℕ) (T : Tournament V) : Prop :=
  ¬ HasInvLe T k ∧ ∀ v : V, HasInvLe (T.delete v) k

/-- Internal helper for **`k`-inversion-criticality** (`T ∈ IC_k` for `k ≥ 1`):
`inv(T) = k` and every one-vertex deletion `T - v` satisfies `HasInvLe (T.delete v) (k - 1)`.
For `k ≥ 1`, this coincides with the strict-deletion predicate `IsCritical` in `Challenge.lean`
(`inv(T) = k` and every deletion has `inv < k`). At `k = 0`, truncated `ℕ` subtraction
`0 - 1 = 0` makes every finite acyclic tournament satisfy `IsInvCritical 0 T`; all
maximum-order interpretations and theorems (`maxInvCriticalOrder`) restrict to `1 ≤ k`. -/
def IsInvCritical {V : Type u} [Fintype V] (k : ℕ) (T : Tournament V) : Prop :=
  invNum T = k ∧ ∀ v : V, HasInvLe (T.delete v) (k - 1)

theorem IsBound.iso {V₁ : Type u} {V₂ : Type v} {T₁ : Tournament V₁} {T₂ : Tournament V₂}
    {k : ℕ} (φ : Iso T₁ T₂) : IsBound k T₁ ↔ IsBound k T₂ := by
  constructor
  · rintro ⟨hnot, hdel⟩
    refine ⟨fun h => hnot ((HasInvLe.iso φ).2 h), fun w => ?_⟩
    have h1 := hdel (φ.toEquiv.symm w)
    have hiso := φ.delete (φ.toEquiv.symm w)
    have heq : φ.toEquiv (φ.toEquiv.symm w) = w := φ.toEquiv.apply_symm_apply w
    rw [heq] at hiso
    exact (HasInvLe.iso hiso).1 h1
  · rintro ⟨hnot, hdel⟩
    refine ⟨fun h => hnot ((HasInvLe.iso φ).1 h), fun v => ?_⟩
    exact (HasInvLe.iso (φ.delete v)).2 (hdel (φ.toEquiv v))

theorem IsInvCritical.iso {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    {T₁ : Tournament V₁} {T₂ : Tournament V₂} {k : ℕ} (φ : Iso T₁ T₂) :
    IsInvCritical k T₁ ↔ IsInvCritical k T₂ := by
  constructor
  · rintro ⟨hinv, hdel⟩
    refine ⟨(invNum_iso φ).symm.trans hinv, fun w => ?_⟩
    have h1 := hdel (φ.toEquiv.symm w)
    have hiso := φ.delete (φ.toEquiv.symm w)
    have heq : φ.toEquiv (φ.toEquiv.symm w) = w := φ.toEquiv.apply_symm_apply w
    rw [heq] at hiso
    exact (HasInvLe.iso hiso).1 h1
  · rintro ⟨hinv, hdel⟩
    refine ⟨(invNum_iso φ).trans hinv, fun v => ?_⟩
    exact (HasInvLe.iso (φ.delete v)).2 (hdel (φ.toEquiv v))

theorem IsBound.nonempty {V : Type u} {k : ℕ} {T : Tournament V} (h : IsBound k T) :
    Nonempty V := by
  by_contra hne
  have hemp : IsEmpty V := not_nonempty_iff.1 hne
  have h0 : HasInvLe T 0 := by
    rw [hasInvLe_zero_iff, isAcyclic_iff_isTransitive]
    intro u
    exact hemp.elim u
  exact h.1 (h0.mono (Nat.zero_le k))

theorem IsBound.invNum_ge {V : Type u} [Fintype V] {k : ℕ} {T : Tournament V}
    (h : IsBound k T) : k + 1 ≤ invNum T := by
  have hlt : k < invNum T := (lt_invNum_iff T k).2 h.1
  omega

theorem IsBound.invNum_le {V : Type u} [Fintype V] {k : ℕ} {T : Tournament V}
    (h : IsBound k T) : invNum T ≤ k + 2 := by
  obtain ⟨v⟩ := h.nonempty
  exact (invNum_le_iff T (k + 2)).2 (hasInvLe_delete_add_two T v (h.2 v))

theorem IsInvCritical.isBound {V : Type u} [Fintype V] {k : ℕ} {T : Tournament V}
    (hk : 1 ≤ k) (h : IsInvCritical k T) : IsBound (k - 1) T := by
  refine ⟨?_, h.2⟩
  rw [← lt_invNum_iff, h.1]
  omega

theorem IsBound.isInvCritical_of_invNum_eq {V : Type u} [Fintype V] {k : ℕ} {T : Tournament V}
    (h : IsBound k T) (hinv : invNum T = k + 1) : IsInvCritical (k + 1) T :=
  ⟨hinv, by simpa using h.2⟩

end InversionCriticalM3
