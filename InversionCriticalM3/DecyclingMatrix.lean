/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import InversionCriticalM3.SmallCasesAndT10
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic

/-!
# GF(2) Decycling Matrices, Tournament Minimum Rank (`tmr`), Property Z, and Join Lemmas

100% unconditional pure-kernel formalization of the GF(2) decycling-matrix / tournament-minimum-rank
engine underlying `R22-2-1` and `R22-2-2` (Behague–Gaudart-Wifling, arXiv:2509.10232;
`docs/shadow/round22/R22-2/`):

1. **Tournament Operations (`converse`, `join`, `joinPow`, `IsOverfull`):**
   - `T.converse`, `join T₁ T₂` (`T₁ → T₂`), iterated `j`-fold join `joinPow T j` (`[T]_j`),
     isomorphism compatibility, and `HasInvLe (join T₁ T₂) (k₁ + k₂)`.
   - `IsOverfull T := invNum (join C3 T) = invNum T`.
2. **GF(2) Decycling Matrices, `tmr(T)`, `PropertyZ`, and `StarProp` (`(*)`):**
   - `invertByMatrix T M hsym`, `IsDecyclingMatrix T M`, `HasTmrLe T r`, and canonical `tmr T`.
   - `PropertyZ T` (every minimum-rank decycling matrix has zero diagonal).
   - `IsBadDecyclingMatrix T M` and `StarProp T` (exact certificate `(*)` definition).
3. **GF(2) Symmetric Matrix Algebra & Lempel's Factorization Theorem:**
   - Exact `1×1` and `2×2` Schur-complement rank congruence (`M.rank = S.rank + 1`,
     `M.rank = S.rank + 2`) over `ZMod 2`.
   - **Alternating rank parity:** every zero-diagonal symmetric `ZMod 2` matrix has even rank.
   - **Lempel's factorization theorem:** every symmetric `ZMod 2` matrix of rank `r` with a nonzero
     diagonal factors as `X Xᵀ` over `Fin r` (and every symmetric matrix factors over `Fin (r + 1)`).
   - Consequences: `tmr T ≤ invNum T ≤ tmr T + 1`, `PropertyZ T → tmr T + 1 ≤ invNum T`, and
     `¬ HasInvLe T (2 * r + 1) → 2 * r + 2 ≤ tmr T`.
   - **Zero-computation algebraic proof of `StarProp`:** `¬ HasInvLe T 2 → StarProp T`.
4. **Behague–Gaudart-Wifling Projection Lemma 1 & `R22-2` Lemma 2:**
   - Nonsingular `2×2` principal submatrix for every symmetric `ZMod 2` matrix of rank `≥ 2`.
   - `1×1` and `2×2` Schur-complement projection lemmas for `join O P`, giving
     `1 ≤ tmr O → tmr P + 1 ≤ tmr (join O P)`, `2 ≤ tmr O → tmr P + 2 ≤ tmr (join O P)`,
     and their right-sided counterparts via `converse`.
   - **`R22-2` Lemma 2 (`lemma2_join`):** if `tmr O = 2`, `StarProp O`, and `PropertyZ P`, then
     `tmr (join O P) = tmr P + 2`, `PropertyZ (join O P)`, and `tmr P + 3 ≤ invNum (join O P)`.
-/

@[expose] public section

namespace InversionCriticalM3

open Finset Matrix

universe u v w

/-! ## 1. Tournament Converse, Join (`T₁ → T₂`), Iterated Join (`[T]_j`), and `IsOverfull` -/

/-- The converse (arc-reversal) of a tournament `T`. -/
def Tournament.converse {V : Type u} (T : Tournament V) : Tournament V where
  edge x y := T.edge y x
  irrefl x := T.irrefl x
  asymm x y := T.asymm y x
  total x y hne := (T.total x y hne).symm

theorem Tournament.converse_converse {V : Type u} (T : Tournament V) :
    T.converse.converse = T := rfl

theorem isTransitive_converse {V : Type u} {T : Tournament V} (h : IsTransitive T) :
    IsTransitive T.converse :=
  fun x y z hxy hyz => h z y x hyz hxy

theorem hasInvLe_converse_iff {V : Type u} (T : Tournament V) (k : ℕ) :
    HasInvLe T.converse k ↔ HasInvLe T k := by
  rw [hasInvLe_iff_labels, hasInvLe_iff_labels]
  constructor <;> rintro ⟨y, hy⟩ <;> refine ⟨y, ?_⟩
  · intro x y' z hxy hyz
    have hinv : ∀ a b, (invertByLabels T y).edge a b ↔ (invertByLabels T.converse y).edge b a := by
      intro a b
      simp only [invertByLabels, Tournament.converse, gf2Dot_comm (y a) (y b)]
    exact (hinv x z).2 (hy z y' x ((hinv y' z).1 hyz) ((hinv x y').1 hxy))
  · intro x y' z hxy hyz
    have hinv : ∀ a b, (invertByLabels T.converse y).edge a b ↔ (invertByLabels T y).edge b a := by
      intro a b
      simp only [invertByLabels, Tournament.converse, gf2Dot_comm (y a) (y b)]
    exact (hinv x z).2 (hy z y' x ((hinv y' z).1 hyz) ((hinv x y').1 hxy))

theorem invNum_converse {V : Type u} [Fintype V] (T : Tournament V) :
    invNum T.converse = invNum T := by
  apply le_antisymm
  · exact (invNum_le_iff _ _).2 ((hasInvLe_converse_iff T _).2 (invNum_spec T))
  · exact (invNum_le_iff _ _).2 ((hasInvLe_converse_iff T _).1 (invNum_spec T.converse))

/-- The tournament join `T₁ → T₂` on `V₁ ⊕ V₂`: all arcs from `T₁` to `T₂` point forward. -/
def join {V₁ : Type u} {V₂ : Type v} (T₁ : Tournament V₁) (T₂ : Tournament V₂) :
    Tournament (V₁ ⊕ V₂) where
  edge x y :=
    match x, y with
    | .inl a, .inl b => T₁.edge a b
    | .inr a, .inr b => T₂.edge a b
    | .inl _, .inr _ => True
    | .inr _, .inl _ => False
  irrefl x := by
    cases x with
    | inl a => exact T₁.irrefl a
    | inr a => exact T₂.irrefl a
  asymm x y := by
    cases x <;> cases y
    · exact T₁.asymm _ _
    · intro _ h; exact h
    · intro h _; exact h
    · exact T₂.asymm _ _
  total x y hne := by
    cases x with
    | inl a =>
      cases y with
      | inl b => exact T₁.total a b (fun h => hne (congrArg Sum.inl h))
      | inr b => exact Or.inl trivial
    | inr a =>
      cases y with
      | inl b => exact Or.inr trivial
      | inr b => exact T₂.total a b (fun h => hne (congrArg Sum.inr h))

theorem join_edge_inl_inl {V₁ : Type u} {V₂ : Type v} (T₁ : Tournament V₁) (T₂ : Tournament V₂)
    (a b : V₁) : (join T₁ T₂).edge (.inl a) (.inl b) ↔ T₁.edge a b := Iff.rfl

theorem join_edge_inr_inr {V₁ : Type u} {V₂ : Type v} (T₁ : Tournament V₁) (T₂ : Tournament V₂)
    (a b : V₂) : (join T₁ T₂).edge (.inr a) (.inr b) ↔ T₂.edge a b := Iff.rfl

theorem join_edge_inl_inr {V₁ : Type u} {V₂ : Type v} (T₁ : Tournament V₁) (T₂ : Tournament V₂)
    (a : V₁) (b : V₂) : (join T₁ T₂).edge (.inl a) (.inr b) := trivial

theorem join_not_edge_inr_inl {V₁ : Type u} {V₂ : Type v} (T₁ : Tournament V₁) (T₂ : Tournament V₂)
    (a : V₂) (b : V₁) : ¬ (join T₁ T₂).edge (.inr a) (.inl b) := id

/-- Congruence of tournament join under isomorphisms. -/
def Iso.join {V₁ V₁' V₂ V₂' : Type*} {T₁ : Tournament V₁} {T₁' : Tournament V₁'}
    {T₂ : Tournament V₂} {T₂' : Tournament V₂'} (φ₁ : Iso T₁ T₁') (φ₂ : Iso T₂ T₂') :
    Iso (join T₁ T₂) (join T₁' T₂') where
  toEquiv := Equiv.sumCongr φ₁.toEquiv φ₂.toEquiv
  map_edge x y := by
    cases x <;> cases y
    · exact φ₁.map_edge _ _
    · exact Iff.rfl
    · exact Iff.rfl
    · exact φ₂.map_edge _ _

/-- Converse reverses the order of a tournament join: `(T₁ → T₂)ᶜ ≃ (T₂ᶜ → T₁ᶜ)`. -/
def joinConverseIso {V₁ : Type u} {V₂ : Type v} (T₁ : Tournament V₁) (T₂ : Tournament V₂) :
    Iso (join T₁ T₂).converse (join T₂.converse T₁.converse) where
  toEquiv := Equiv.sumComm V₁ V₂
  map_edge x y := by
    cases x <;> cases y <;> exact Iff.rfl

/-- Subadditivity of inversion number under join: `HasInvLe (join T₁ T₂) (k₁ + k₂)`. -/
theorem hasInvLe_join {V₁ : Type u} {V₂ : Type v} {T₁ : Tournament V₁} {T₂ : Tournament V₂}
    {k₁ k₂ : ℕ} (h₁ : HasInvLe T₁ k₁) (h₂ : HasInvLe T₂ k₂) :
    HasInvLe (join T₁ T₂) (k₁ + k₂) := by
  rw [hasInvLe_iff_labels] at h₁ h₂ ⊢
  obtain ⟨y₁, hy₁⟩ := h₁
  obtain ⟨y₂, hy₂⟩ := h₂
  let y : V₁ ⊕ V₂ → Vec (k₁ + k₂) := fun x i =>
    match x with
    | .inl a => if h : i.val < k₁ then y₁ a ⟨i.val, h⟩ else false
    | .inr b => if h : k₁ ≤ i.val then y₂ b ⟨i.val - k₁, by omega⟩ else false
  have hdot_inl_inl : ∀ a b : V₁, gf2Dot (y (.inl a)) (y (.inl b)) = gf2Dot (y₁ a) (y₁ b) := by
    intro a b
    have h := boolToZMod2_gf2Dot (y (.inl a)) (y (.inl b))
    have h' := boolToZMod2_gf2Dot (y₁ a) (y₁ b)
    suffices hsum : zmodDot (fun i => boolToZMod2 (y (.inl a) i))
        (fun i => boolToZMod2 (y (.inl b) i)) =
        zmodDot (fun i => boolToZMod2 (y₁ a i)) (fun i => boolToZMod2 (y₁ b i)) by
      rw [hsum] at h
      have hEq : boolToZMod2 (gf2Dot (y (.inl a)) (y (.inl b))) =
          boolToZMod2 (gf2Dot (y₁ a) (y₁ b)) := h.trans h'.symm
      cases h1 : gf2Dot (y (.inl a)) (y (.inl b)) <;> cases h2 : gf2Dot (y₁ a) (y₁ b) <;>
        simp [h1, h2, boolToZMod2] at hEq ⊢
    unfold zmodDot
    rw [Fin.sum_univ_add]
    have hright : ∑ i : Fin k₂,
        boolToZMod2 (y (.inl a) (Fin.natAdd k₁ i)) *
        boolToZMod2 (y (.inl b) (Fin.natAdd k₁ i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hnot : ¬ (Fin.natAdd k₁ i).val < k₁ := by simp
      simp [y, boolToZMod2]
    rw [hright, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [y]
  have hdot_inr_inr : ∀ a b : V₂, gf2Dot (y (.inr a)) (y (.inr b)) = gf2Dot (y₂ a) (y₂ b) := by
    intro a b
    have h := boolToZMod2_gf2Dot (y (.inr a)) (y (.inr b))
    have h' := boolToZMod2_gf2Dot (y₂ a) (y₂ b)
    suffices hsum : zmodDot (fun i => boolToZMod2 (y (.inr a) i))
        (fun i => boolToZMod2 (y (.inr b) i)) =
        zmodDot (fun i => boolToZMod2 (y₂ a i)) (fun i => boolToZMod2 (y₂ b i)) by
      rw [hsum] at h
      have hEq : boolToZMod2 (gf2Dot (y (.inr a)) (y (.inr b))) =
          boolToZMod2 (gf2Dot (y₂ a) (y₂ b)) := h.trans h'.symm
      cases h1 : gf2Dot (y (.inr a)) (y (.inr b)) <;> cases h2 : gf2Dot (y₂ a) (y₂ b) <;>
        simp [h1, h2, boolToZMod2] at hEq ⊢
    unfold zmodDot
    rw [Fin.sum_univ_add]
    have hleft : ∑ i : Fin k₁,
        boolToZMod2 (y (.inr a) (Fin.castAdd k₂ i)) *
        boolToZMod2 (y (.inr b) (Fin.castAdd k₂ i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hnot : ¬ k₁ ≤ (Fin.castAdd k₂ i).val := by simp [Nat.not_le_of_lt i.isLt]
      simp [y, boolToZMod2]
    rw [hleft, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [y]
  have hdot_inl_inr : ∀ (a : V₁) (b : V₂), gf2Dot (y (.inl a)) (y (.inr b)) = false := by
    intro a b
    have h := boolToZMod2_gf2Dot (y (.inl a)) (y (.inr b))
    have hsum : zmodDot (fun i => boolToZMod2 (y (.inl a) i))
        (fun i => boolToZMod2 (y (.inr b) i)) = 0 := by
      unfold zmodDot
      apply Finset.sum_eq_zero
      intro i _
      by_cases hlt : i.val < k₁
      · have hnot : ¬ k₁ ≤ i.val := by omega
        simp [y, hlt, hnot, boolToZMod2]
      · simp [y, hlt, boolToZMod2]
    rw [hsum] at h
    cases h1 : gf2Dot (y (.inl a)) (y (.inr b)) <;> simp [h1, boolToZMod2] at h ⊢
  refine ⟨y, ?_⟩
  intro x₁ x₂ x₃ h12 h23
  cases x₁ with
  | inl a =>
    cases x₂ with
    | inl b =>
      cases x₃ with
      | inl c =>
        simp only [invertByLabels, hdot_inl_inl, join] at h12 h23 ⊢
        exact hy₁ a b c h12 h23
      | inr c =>
        simp only [invertByLabels, hdot_inl_inr, Bool.false_eq_true, ↓reduceIte, join]
    | inr b =>
      cases x₃ with
      | inl c =>
        simp only [invertByLabels, gf2Dot_comm (y (.inr b)) (y (.inl c)), hdot_inl_inr,
          Bool.false_eq_true, ↓reduceIte, join] at h23
      | inr c =>
        simp only [invertByLabels, hdot_inl_inr, Bool.false_eq_true, ↓reduceIte, join]
  | inr a =>
    cases x₂ with
    | inl b =>
      simp only [invertByLabels, gf2Dot_comm (y (.inr a)) (y (.inl b)), hdot_inl_inr,
        Bool.false_eq_true, ↓reduceIte, join] at h12
    | inr b =>
      cases x₃ with
      | inl c =>
        simp only [invertByLabels, gf2Dot_comm (y (.inr b)) (y (.inl c)), hdot_inl_inr,
          Bool.false_eq_true, ↓reduceIte, join] at h23
      | inr c =>
        simp only [invertByLabels, hdot_inr_inr, join] at h12 h23 ⊢
        exact hy₂ a b c h12 h23

theorem invNum_join_le {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    (T₁ : Tournament V₁) (T₂ : Tournament V₂) :
    invNum (join T₁ T₂) ≤ invNum T₁ + invNum T₂ :=
  (invNum_le_iff _ _).2 (hasInvLe_join (invNum_spec T₁) (invNum_spec T₂))

/-- Iterated `j`-fold join `[T]_j` on `Fin j × V`: copy `a` dominates copy `b` for `a < b`. -/
def joinPow {V : Type u} (T : Tournament V) (j : ℕ) : Tournament (Fin j × V) where
  edge x y := x.1 < y.1 ∨ (x.1 = y.1 ∧ T.edge x.2 y.2)
  irrefl x := by
    rintro (hlt | ⟨_, he⟩)
    · exact lt_irrefl _ hlt
    · exact T.irrefl x.2 he
  asymm x y := by
    rintro (hlt | ⟨heq, he⟩) (hlt' | ⟨heq', he'⟩)
    · exact lt_asymm hlt hlt'
    · exact (ne_of_lt hlt) heq'.symm
    · exact (ne_of_lt hlt') heq.symm
    · exact T.asymm _ _ he he'
  total x y hne := by
    by_cases h1 : x.1 < y.1
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : y.1 < x.1
      · exact Or.inr (Or.inl h2)
      · have heq : x.1 = y.1 := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
        have hne2 : x.2 ≠ y.2 := fun h => hne (Prod.ext heq h)
        rcases T.total x.2 y.2 hne2 with he | he
        · exact Or.inl (Or.inr ⟨heq, he⟩)
        · exact Or.inr (Or.inr ⟨heq.symm, he⟩)

/-- `[T]_1 ≃ T`. -/
def joinPowOneIso {V : Type u} (T : Tournament V) : Iso (joinPow T 1) T where
  toEquiv :=
    { toFun := fun x => x.2
      invFun := fun v => (0, v)
      left_inv := fun ⟨i, v⟩ => by
        have hi : i = 0 := Fin.eq_zero i
        subst hi; rfl
      right_inv := fun _ => rfl }
  map_edge x y := by
    have hx : x.1 = 0 := Fin.eq_zero x.1
    have hy : y.1 = 0 := Fin.eq_zero y.1
    simp [joinPow, hx, hy]

/-- `[T]_{j+1} ≃ (T → [T]_j)`. -/
def joinPowSuccIso {V : Type u} (T : Tournament V) (j : ℕ) :
    Iso (joinPow T (j + 1)) (join T (joinPow T j)) where
  toEquiv :=
    { toFun := fun ⟨i, v⟩ =>
        if h : i.val = 0 then .inl v else .inr (⟨i.val - 1, by omega⟩, v)
      invFun := fun s =>
        match s with
        | .inl v => (0, v)
        | .inr ⟨i, v⟩ => (i.succ, v)
      left_inv := fun ⟨i, v⟩ => by
        by_cases h : i.val = 0
        · simp only [h, ↓reduceDIte]
          exact Prod.ext (Fin.ext h.symm) rfl
        · simp only [h, ↓reduceDIte]
          refine Prod.ext (Fin.ext ?_) rfl
          simp only [Fin.val_succ]
          omega
      right_inv := fun s => by
        cases s with
        | inl v => simp
        | inr p => simp }
  map_edge x y := by
    rcases x with ⟨ix, vx⟩
    rcases y with ⟨iy, vy⟩
    dsimp only [Equiv.coe_fn_mk]
    by_cases hx : ix.val = 0 <;> by_cases hy : iy.val = 0
    · simp only [hx, hy, ↓reduceDIte, join, joinPow, Fin.lt_def, Fin.ext_iff, lt_irrefl,
        false_or, true_and]
    · simp only [hx, hy, ↓reduceDIte, join, joinPow, Fin.lt_def, Fin.ext_iff, iff_true]
      left; omega
    · simp only [hx, hy, ↓reduceDIte, join, joinPow, Fin.lt_def, Fin.ext_iff, iff_false]
      rintro (hlt | ⟨heq, _⟩) <;> omega
    · simp only [hx, hy, ↓reduceDIte, join, joinPow, Fin.lt_def, Fin.ext_iff]
      constructor
      · rintro (hlt | ⟨heq, he⟩)
        · left; omega
        · right; exact ⟨by omega, he⟩
      · rintro (hlt | ⟨heq, he⟩)
        · left; omega
        · right; exact ⟨by omega, he⟩

/-- Overfull tournament (Behague–Gaudart-Wifling, arXiv:2509.10232; `R22-2/README.md`):
`inv(C_3 → T) = inv(T)`. -/
def IsOverfull {V : Type u} [Fintype V] (T : Tournament V) : Prop :=
  invNum (join C3 T) = invNum T

/-! ## 2. GF(2) Decycling Matrices, `tmr`, `PropertyZ`, and `StarProp` (`(*)`) -/

/-- Flip all arcs `(u, v)` of `T` where the symmetric `ZMod 2` matrix `M` has `M u v = 1`. -/
def invertByMatrix {V : Type u} (T : Tournament V) (M : Matrix V V (ZMod 2))
    (hsym : M.IsSymm) : Tournament V where
  edge x y := if M x y = 1 then T.edge y x else T.edge x y
  irrefl x := by
    split_ifs <;> exact T.irrefl x
  asymm x y := by
    have hxy : M y x = M x y := by
      have h := congrFun (congrFun hsym x) y
      simpa [Matrix.transpose_apply] using h
    rw [hxy]
    split_ifs
    · exact T.asymm y x
    · exact T.asymm x y
  total x y hne := by
    have hxy : M y x = M x y := by
      have h := congrFun (congrFun hsym x) y
      simpa [Matrix.transpose_apply] using h
    rw [hxy]
    split_ifs
    · exact (T.total x y hne).symm
    · exact T.total x y hne

/-- A symmetric `ZMod 2` matrix `M` is a **decycling matrix** of `T` iff reversing all arcs
with `M u v = 1` turns `T` into a transitive tournament (the diagonal of `M` is unconstrained). -/
def IsDecyclingMatrix {V : Type u} (T : Tournament V) (M : Matrix V V (ZMod 2)) : Prop :=
  ∃ hsym : M.IsSymm, IsTransitive (invertByMatrix T M hsym)

theorem IsDecyclingMatrix.isSymm {V : Type u} {T : Tournament V} {M : Matrix V V (ZMod 2)}
    (h : IsDecyclingMatrix T M) : M.IsSymm := h.1

theorem IsDecyclingMatrix.apply_symm {V : Type u} {T : Tournament V} {M : Matrix V V (ZMod 2)}
    (h : IsDecyclingMatrix T M) (u v : V) : M u v = M v u := by
  have h1 := congrFun (congrFun h.1 v) u
  simpa [Matrix.transpose_apply] using h1

theorem isDecyclingMatrix_converse_iff {V : Type u} (T : Tournament V) (M : Matrix V V (ZMod 2)) :
    IsDecyclingMatrix T.converse M ↔ IsDecyclingMatrix T M := by
  constructor <;> rintro ⟨hsym, htr⟩ <;> refine ⟨hsym, ?_⟩
  · intro x y z hxy hyz
    have hsym_eq : ∀ a b, M a b = M b a := fun a b => by
      have h1 := congrFun (congrFun hsym b) a
      simpa [Matrix.transpose_apply] using h1
    have hflip : ∀ a b, (invertByMatrix T M hsym).edge a b ↔
        (invertByMatrix T.converse M hsym).edge b a := by
      intro a b
      simp only [invertByMatrix, Tournament.converse, hsym_eq a b]
    exact (hflip x z).2 (htr z y x ((hflip y z).1 hyz) ((hflip x y).1 hxy))
  · intro x y z hxy hyz
    have hsym_eq : ∀ a b, M a b = M b a := fun a b => by
      have h1 := congrFun (congrFun hsym b) a
      simpa [Matrix.transpose_apply] using h1
    have hflip : ∀ a b, (invertByMatrix T.converse M hsym).edge a b ↔
        (invertByMatrix T M hsym).edge b a := by
      intro a b
      simp only [invertByMatrix, Tournament.converse, hsym_eq a b]
    exact (hflip x z).2 (htr z y x ((hflip y z).1 hyz) ((hflip x y).1 hxy))

theorem IsDecyclingMatrix.comap {V : Type u} {W : Type v} {T : Tournament V}
    {M : Matrix V V (ZMod 2)} (h : IsDecyclingMatrix T M)
    (f : W → V) (hf : Function.Injective f) :
    IsDecyclingMatrix (T.comap f hf) (M.submatrix f f) := by
  obtain ⟨hsym, htr⟩ := h
  have hsym' : (M.submatrix f f).IsSymm := by
    ext a b
    have h1 := congrFun (congrFun hsym (f a)) (f b)
    simpa [Matrix.transpose_apply, Matrix.submatrix_apply] using h1
  refine ⟨hsym', ?_⟩
  intro x y z hxy hyz
  exact htr (f x) (f y) (f z) hxy hyz

/-- `T` has a decycling matrix over `GF(2)` of rank at most `r`. -/
def HasTmrLe {V : Type u} [Fintype V] (T : Tournament V) (r : ℕ) : Prop :=
  ∃ M : Matrix V V (ZMod 2), IsDecyclingMatrix T M ∧ M.rank ≤ r

theorem HasTmrLe.mono {V : Type u} [Fintype V] {T : Tournament V} {r₁ r₂ : ℕ}
    (h : HasTmrLe T r₁) (hle : r₁ ≤ r₂) : HasTmrLe T r₂ := by
  obtain ⟨M, hM, hr⟩ := h
  exact ⟨M, hM, hr.trans hle⟩

theorem HasTmrLe.comap {V : Type u} {W : Type v} [Fintype V] [Fintype W] {T : Tournament V}
    {r : ℕ} (h : HasTmrLe T r) (f : W → V) (hf : Function.Injective f) :
    HasTmrLe (T.comap f hf) r := by
  obtain ⟨M, hM, hr⟩ := h
  exact ⟨M.submatrix f f, hM.comap f hf, (Matrix.rank_submatrix_le M f f).trans hr⟩

theorem HasTmrLe.iso {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    {T₁ : Tournament V₁} {T₂ : Tournament V₂} {r : ℕ} (φ : Iso T₁ T₂) :
    HasTmrLe T₁ r ↔ HasTmrLe T₂ r := by
  constructor
  · intro h
    obtain ⟨M, ⟨hsym, htr⟩, hr⟩ := h
    have hsym' : (M.submatrix φ.toEquiv.symm φ.toEquiv.symm).IsSymm := by
      ext a b
      have h1 := congrFun (congrFun hsym (φ.toEquiv.symm a)) (φ.toEquiv.symm b)
      simpa [Matrix.transpose_apply, Matrix.submatrix_apply] using h1
    refine ⟨M.submatrix φ.toEquiv.symm φ.toEquiv.symm, ⟨hsym', ?_⟩, ?_⟩
    · intro x y z hxy hyz
      have hedge : ∀ a b,
          (invertByMatrix T₂ (M.submatrix φ.toEquiv.symm φ.toEquiv.symm) hsym').edge a b ↔
            (invertByMatrix T₁ M hsym).edge (φ.toEquiv.symm a) (φ.toEquiv.symm b) := by
        intro a b
        simp only [invertByMatrix, Matrix.submatrix_apply]
        by_cases h1 : M (φ.toEquiv.symm a) (φ.toEquiv.symm b) = 1
        · simp only [h1, ↓reduceIte]; exact φ.symm.map_edge b a
        · simp only [h1, ↓reduceIte]; exact φ.symm.map_edge a b
      exact (hedge x z).2 (htr _ _ _ ((hedge x y).1 hxy) ((hedge y z).1 hyz))
    · rw [Matrix.rank_submatrix]
      exact hr
  · intro h
    obtain ⟨M, ⟨hsym, htr⟩, hr⟩ := h
    have hsym' : (M.submatrix φ.toEquiv φ.toEquiv).IsSymm := by
      ext a b
      have h1 := congrFun (congrFun hsym (φ.toEquiv a)) (φ.toEquiv b)
      simpa [Matrix.transpose_apply, Matrix.submatrix_apply] using h1
    refine ⟨M.submatrix φ.toEquiv φ.toEquiv, ⟨hsym', ?_⟩, ?_⟩
    · intro x y z hxy hyz
      have hedge : ∀ a b,
          (invertByMatrix T₁ (M.submatrix φ.toEquiv φ.toEquiv) hsym').edge a b ↔
            (invertByMatrix T₂ M hsym).edge (φ.toEquiv a) (φ.toEquiv b) := by
        intro a b
        simp only [invertByMatrix, Matrix.submatrix_apply]
        by_cases h1 : M (φ.toEquiv a) (φ.toEquiv b) = 1
        · simp only [h1, ↓reduceIte]; exact φ.map_edge b a
        · simp only [h1, ↓reduceIte]; exact φ.map_edge a b
      exact (hedge x z).2 (htr _ _ _ ((hedge x y).1 hxy) ((hedge y z).1 hyz))
    · rw [Matrix.rank_submatrix]
      exact hr

/-- A `k`-labelling `y` produces a Gram decycling matrix `X * Xᵀ` of rank at most `k`. -/
theorem hasTmrLe_of_hasInvLe {V : Type u} [Fintype V] {T : Tournament V} {k : ℕ}
    (h : HasInvLe T k) : HasTmrLe T k := by
  rw [hasInvLe_iff_labels] at h
  obtain ⟨y, hy⟩ := h
  let X : Matrix V (Fin k) (ZMod 2) := Matrix.of fun u i => boolToZMod2 (y u i)
  let M : Matrix V V (ZMod 2) := X * Xᵀ
  have hM_apply : ∀ u v, M u v = boolToZMod2 (gf2Dot (y u) (y v)) := by
    intro u v
    have hd := boolToZMod2_gf2Dot (y u) (y v)
    rw [hd]
    simp only [M, X, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, zmodDot]
  have hsym : M.IsSymm := by
    ext u v
    simp only [Matrix.transpose_apply, hM_apply, gf2Dot_comm]
  have hdec : IsDecyclingMatrix T M := by
    refine ⟨hsym, ?_⟩
    intro a b c hab hbc
    have hedge : ∀ u v, (invertByMatrix T M hsym).edge u v ↔ (invertByLabels T y).edge u v := by
      intro u v
      simp only [invertByMatrix, invertByLabels, hM_apply]
      cases gf2Dot (y u) (y v) <;> simp [boolToZMod2]
    exact (hedge a c).2 (hy a b c ((hedge a b).1 hab) ((hedge b c).1 hbc))
  have hrank : M.rank ≤ k := by
    calc M.rank = (X * Xᵀ).rank := rfl
      _ ≤ X.rank := Matrix.rank_mul_le_left X Xᵀ
      _ ≤ Fintype.card (Fin k) := Matrix.rank_le_card_width X
      _ = k := Fintype.card_fin k
  exact ⟨M, hdec, hrank⟩

theorem hasTmrLe_exists {V : Type u} [Fintype V] (T : Tournament V) :
    ∃ r : ℕ, HasTmrLe T r :=
  let ⟨k, hk⟩ := hasInvLe_exists T
  ⟨k, hasTmrLe_of_hasInvLe hk⟩

/-- Tournament minimum rank `tmr(T)` over `GF(2)` (Behague–Gaudart-Wifling, arXiv:2509.10232). -/
noncomputable def tmr {V : Type u} [Fintype V] (T : Tournament V) : ℕ := by
  classical
  exact Nat.find (hasTmrLe_exists T)

theorem tmr_spec {V : Type u} [Fintype V] (T : Tournament V) : HasTmrLe T (tmr T) := by
  classical
  exact Nat.find_spec (hasTmrLe_exists T)

theorem tmr_le_iff {V : Type u} [Fintype V] (T : Tournament V) (r : ℕ) :
    tmr T ≤ r ↔ HasTmrLe T r := by
  classical
  constructor
  · intro hle
    exact (tmr_spec T).mono hle
  · intro hr
    exact Nat.find_min' (hasTmrLe_exists T) hr

theorem lt_tmr_iff {V : Type u} [Fintype V] (T : Tournament V) (r : ℕ) :
    r < tmr T ↔ ¬ HasTmrLe T r := by
  rw [← not_le, tmr_le_iff]

theorem tmr_eq_iff {V : Type u} [Fintype V] (T : Tournament V) (r : ℕ) :
    tmr T = r ↔ HasTmrLe T r ∧ (r = 0 ∨ ¬ HasTmrLe T (r - 1)) := by
  constructor
  · intro heq
    subst heq
    refine ⟨tmr_spec T, ?_⟩
    by_cases h0 : tmr T = 0
    · exact Or.inl h0
    · right
      rw [← lt_tmr_iff]
      omega
  · rintro ⟨hr, h0 | hprev⟩
    · subst h0
      exact Nat.eq_zero_of_le_zero ((tmr_le_iff T 0).2 hr)
    · have hle : tmr T ≤ r := (tmr_le_iff T r).2 hr
      have hgt : r - 1 < tmr T := (lt_tmr_iff T (r - 1)).2 hprev
      omega

theorem tmr_le_of_decyclingMatrix {V : Type u} [Fintype V] {T : Tournament V}
    {M : Matrix V V (ZMod 2)} (hM : IsDecyclingMatrix T M) : tmr T ≤ M.rank :=
  (tmr_le_iff T M.rank).2 ⟨M, hM, le_rfl⟩

theorem tmr_iso {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    {T₁ : Tournament V₁} {T₂ : Tournament V₂} (φ : Iso T₁ T₂) :
    tmr T₁ = tmr T₂ := by
  apply le_antisymm
  · exact (tmr_le_iff T₁ _).2 ((HasTmrLe.iso φ).2 (tmr_spec T₂))
  · exact (tmr_le_iff T₂ _).2 ((HasTmrLe.iso φ).1 (tmr_spec T₁))

theorem tmr_converse {V : Type u} [Fintype V] (T : Tournament V) :
    tmr T.converse = tmr T := by
  have hiff : ∀ r, HasTmrLe T.converse r ↔ HasTmrLe T r := fun r => by
    unfold HasTmrLe
    simp_rw [isDecyclingMatrix_converse_iff]
  apply le_antisymm
  · exact (tmr_le_iff _ _).2 ((hiff _).2 (tmr_spec T))
  · exact (tmr_le_iff _ _).2 ((hiff _).1 (tmr_spec T.converse))

theorem tmr_comap_le {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    (T : Tournament V) (f : W → V) (hf : Function.Injective f) :
    tmr (T.comap f hf) ≤ tmr T :=
  (tmr_le_iff _ _).2 ((tmr_spec T).comap f hf)

theorem tmr_le_invNum {V : Type u} [Fintype V] (T : Tournament V) : tmr T ≤ invNum T :=
  (tmr_le_iff T _).2 (hasTmrLe_of_hasInvLe (invNum_spec T))

/-- **Property Z** (`R22-2/README.md`): every minimum-rank decycling matrix of `T` has zero
diagonal. -/
def PropertyZ {V : Type u} [Fintype V] (T : Tournament V) : Prop :=
  ∀ M : Matrix V V (ZMod 2), IsDecyclingMatrix T M → M.rank = tmr T → ∀ v : V, M v v = 0

theorem PropertyZ.iso {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    {T₁ : Tournament V₁} {T₂ : Tournament V₂} (φ : Iso T₁ T₂) :
    PropertyZ T₁ ↔ PropertyZ T₂ := by
  constructor
  · intro hZ M ⟨hsym, htr⟩ hrank v
    have hsym' : (M.submatrix φ.toEquiv φ.toEquiv).IsSymm := by
      ext a b
      have h1 := congrFun (congrFun hsym (φ.toEquiv a)) (φ.toEquiv b)
      simpa [Matrix.transpose_apply, Matrix.submatrix_apply] using h1
    have hdec' : IsDecyclingMatrix T₁ (M.submatrix φ.toEquiv φ.toEquiv) := by
      refine ⟨hsym', ?_⟩
      intro x y z hxy hyz
      have hedge : ∀ a b,
          (invertByMatrix T₁ (M.submatrix φ.toEquiv φ.toEquiv) hsym').edge a b ↔
            (invertByMatrix T₂ M hsym).edge (φ.toEquiv a) (φ.toEquiv b) := by
        intro a b
        simp only [invertByMatrix, Matrix.submatrix_apply]
        by_cases h1 : M (φ.toEquiv a) (φ.toEquiv b) = 1
        · simp only [h1, ↓reduceIte]; exact φ.map_edge b a
        · simp only [h1, ↓reduceIte]; exact φ.map_edge a b
      exact (hedge x z).2 (htr _ _ _ ((hedge x y).1 hxy) ((hedge y z).1 hyz))
    have hrank' : (M.submatrix φ.toEquiv φ.toEquiv).rank = tmr T₁ := by
      rw [Matrix.rank_submatrix, hrank, tmr_iso φ]
    have hv := hZ (M.submatrix φ.toEquiv φ.toEquiv) hdec' hrank' (φ.toEquiv.symm v)
    simpa [Matrix.submatrix_apply] using hv
  · intro hZ M ⟨hsym, htr⟩ hrank v
    have hsym' : (M.submatrix φ.toEquiv.symm φ.toEquiv.symm).IsSymm := by
      ext a b
      have h1 := congrFun (congrFun hsym (φ.toEquiv.symm a)) (φ.toEquiv.symm b)
      simpa [Matrix.transpose_apply, Matrix.submatrix_apply] using h1
    have hdec' : IsDecyclingMatrix T₂ (M.submatrix φ.toEquiv.symm φ.toEquiv.symm) := by
      refine ⟨hsym', ?_⟩
      intro x y z hxy hyz
      have hedge : ∀ a b,
          (invertByMatrix T₂ (M.submatrix φ.toEquiv.symm φ.toEquiv.symm) hsym').edge a b ↔
            (invertByMatrix T₁ M hsym).edge (φ.toEquiv.symm a) (φ.toEquiv.symm b) := by
        intro a b
        simp only [invertByMatrix, Matrix.submatrix_apply]
        by_cases h1 : M (φ.toEquiv.symm a) (φ.toEquiv.symm b) = 1
        · simp only [h1, ↓reduceIte]; exact φ.symm.map_edge b a
        · simp only [h1, ↓reduceIte]; exact φ.symm.map_edge a b
      exact (hedge x z).2 (htr _ _ _ ((hedge x y).1 hxy) ((hedge y z).1 hyz))
    have hrank' : (M.submatrix φ.toEquiv.symm φ.toEquiv.symm).rank = tmr T₂ := by
      rw [Matrix.rank_submatrix, hrank, ← tmr_iso φ]
    have hv := hZ (M.submatrix φ.toEquiv.symm φ.toEquiv.symm) hdec' hrank' (φ.toEquiv v)
    simpa [Matrix.submatrix_apply] using hv

/-- A decycling matrix `A` of `O` is **bad** (`R22-2/README.md`, `star.c`) iff its diagonal
`d(x) = A x x` is nonzero and lies in `span(col_u(A), col_w(A))` for every pair `u ≠ w` whose
`2×2` principal submatrix `A[{u, w}]` is nonsingular over `GF(2)`. -/
def IsBadDecyclingMatrix {V : Type u} (O : Tournament V) (A : Matrix V V (ZMod 2)) : Prop :=
  IsDecyclingMatrix O A ∧
    (∃ v : V, A v v = 1) ∧
    ∀ u w : V, u ≠ w → A u u * A w w + A u w * A w u = 1 →
      ∃ a b : ZMod 2, ∀ x : V, A x x = a * A x u + b * A x w

/-- **Certificate `(*)`** (`R22-2/README.md`): `O` has no bad decycling matrix. -/
def StarProp {V : Type u} (O : Tournament V) : Prop :=
  ∀ A : Matrix V V (ZMod 2), ¬ IsBadDecyclingMatrix O A

/-! ## 3. Zero-Computation Algebraic Characterization of `StarProp` (`(*)`) -/

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_add_self' (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

private lemma zmod2_sub_eq_add (x y : ZMod 2) : x - y = x + y := by
  fin_cases x <;> fin_cases y <;> rfl

private lemma zmod2_neg_eq (x : ZMod 2) : -x = x := by
  fin_cases x <;> rfl

/-- **Algebraic Characterization of `StarProp`:** Every bad decycling matrix of `O` factors as
a 2-column Gram matrix over `GF(2)`, giving `HasInvLe O 2`. Contrapositively, every tournament
with `inv(O) ≥ 3` (`¬ HasInvLe O 2`) unconditionally satisfies `StarProp O` with zero search. -/
theorem hasInvLe_two_of_isBadDecyclingMatrix {V : Type u} {O : Tournament V}
    {A : Matrix V V (ZMod 2)} (hbad : IsBadDecyclingMatrix O A) : HasInvLe O 2 := by
  classical
  obtain ⟨hdec, ⟨u₀, hu₀⟩, hspan⟩ := hbad
  have hsym : ∀ x y, A x y = A y x := hdec.apply_symm
  -- Step 1: A vanishes on distinct pairs in Z = {v | A v v = 0}.
  have hZZ : ∀ u w : V, A u u = 0 → A w w = 0 → u ≠ w → A u w = 0 := by
    intro u w hu hw hne
    rcases zmod2_cases (A u w) with h0 | h1
    · exact h0
    · exfalso
      have hdet : A u u * A w w + A u w * A w u = 1 := by
        rw [hu, hw, hsym w u, h1]; decide
      obtain ⟨a, b, hab⟩ := hspan u w hne hdet
      have hbu : b = 0 := by
        have := hab u; rw [hu, h1] at this; simpa using this.symm
      have haw : a = 0 := by
        have := hab w; rw [hw, hsym w u, h1] at this; simpa using this.symm
      have hu0_eq := hab u₀
      rw [hu₀, haw, hbu, zero_mul, zero_mul, add_zero] at hu0_eq
      exact absurd hu0_eq (by decide)
  -- Step 2: Any edge between S = {A v v = 1} and Z forces col_w = diag.
  have hSZ : ∀ u w : V, A u u = 1 → A w w = 0 → A u w = 1 → ∀ x : V, A x w = A x x := by
    intro u w hu hw h1 x
    have hne : u ≠ w := fun h => by rw [h, hw] at hu; exact absurd hu (by decide)
    have hdet : A u u * A w w + A u w * A w u = 1 := by
      rw [hu, hw, hsym w u, h1]; decide
    obtain ⟨a, b, hab⟩ := hspan u w hne hdet
    have ha : a = 0 := by
      have := hab w; rw [hw, hsym w u, h1] at this; simpa using this.symm
    have hb : b = 1 := by
      have := hab u; rw [hu, ha, h1] at this; simpa using this.symm
    have hx := hab x
    rw [ha, hb] at hx
    simpa using hx.symm
  -- Step 3: Any 0-entry inside S forces A x u + A x w = A x x for all x.
  have hSS0 : ∀ u w : V, A u u = 1 → A w w = 1 → A u w = 0 →
      ∀ x : V, A x x = A x u + A x w := by
    intro u w hu hw h0 x
    have hne : u ≠ w := fun h => by rw [h, hw] at h0; exact absurd h0 (by decide)
    have hdet : A u u * A w w + A u w * A w u = 1 := by
      rw [hu, hw, hsym w u, h0]; decide
    obtain ⟨a, b, hab⟩ := hspan u w hne hdet
    have ha : a = 1 := by
      have := hab u; rw [hu, h0] at this; simpa using this.symm
    have hb : b = 1 := by
      have := hab w; rw [hw, hsym w u, h0] at this; simpa using this.symm
    have hx := hab x
    rw [ha, hb] at hx
    simpa using hx
  -- Partition V into Z₀ (00), S₁ (10), S₂ (01), Z₁ (11).
  let lab : V → Lab2 := fun v =>
    if A v v = 1 then
      if A v u₀ = 1 then .c1 else .c2
    else
      if ∃ u : V, A u u = 1 ∧ A u v = 1 then .c3 else .c0
  have hlab_eq : ∀ x y : V, boolToZMod2 ((lab x).dot (lab y)) = A x y := by
    intro x y
    rcases zmod2_cases (A x x) with hx0 | hx1 <;> rcases zmod2_cases (A y y) with hy0 | hy1
    · -- x ∈ Z, y ∈ Z
      have hAxy : A x y = 0 := by
        by_cases hxy : x = y
        · subst hxy; exact hx0
        · exact hZZ x y hx0 hy0 hxy
      rw [hAxy]
      have hxne : A x x ≠ 1 := by rw [hx0]; decide
      have hyne : A y y ≠ 1 := by rw [hy0]; decide
      simp only [lab, hxne, hyne, ↓reduceIte]
      split_ifs <;> rfl
    · -- x ∈ Z, y ∈ S
      have hxne : A x x ≠ 1 := by rw [hx0]; decide
      simp only [lab, hxne, hy1, ↓reduceIte]
      by_cases hex : ∃ u : V, A u u = 1 ∧ A u x = 1
      · obtain ⟨u, hu1, hux⟩ := hex
        have hAyx : A y x = 1 := by rw [hSZ u x hu1 hx0 hux y, hy1]
        rw [hsym x y, hAyx]
        have hex' : ∃ u : V, A u u = 1 ∧ A u x = 1 := ⟨u, hu1, hux⟩
        simp only [hex', ↓reduceIte]
        split_ifs <;> rfl
      · have hAxy : A x y = 0 := by
          rcases zmod2_cases (A x y) with h0 | h1
          · exact h0
          · exfalso; exact hex ⟨y, hy1, by rw [hsym y x]; exact h1⟩
        rw [hAxy]
        simp only [hex, ↓reduceIte]
        split_ifs <;> rfl
    · -- x ∈ S, y ∈ Z
      have hyne : A y y ≠ 1 := by rw [hy0]; decide
      simp only [lab, hx1, hyne, ↓reduceIte]
      by_cases hex : ∃ u : V, A u u = 1 ∧ A u y = 1
      · obtain ⟨u, hu1, huy⟩ := hex
        have hAxy : A x y = 1 := by rw [hSZ u y hu1 hy0 huy x, hx1]
        rw [hAxy]
        have hex' : ∃ u : V, A u u = 1 ∧ A u y = 1 := ⟨u, hu1, huy⟩
        simp only [hex', ↓reduceIte]
        split_ifs <;> rfl
      · have hAxy : A x y = 0 := by
          rcases zmod2_cases (A x y) with h0 | h1
          · exact h0
          · exfalso; exact hex ⟨x, hx1, h1⟩
        rw [hAxy]
        simp only [hex, ↓reduceIte]
        split_ifs <;> rfl
    · -- x ∈ S, y ∈ S
      simp only [lab, hx1, hy1, ↓reduceIte]
      rcases zmod2_cases (A x u₀) with hxu0 | hxu1 <;>
        rcases zmod2_cases (A y u₀) with hyu0 | hyu1
      · -- x ∈ S₂, y ∈ S₂ ⇒ A x y = 1
        have h1 := hSS0 x u₀ hx1 hu₀ hxu0 y
        rw [hy1, hyu0, add_zero] at h1
        have hAxy : A x y = 1 := by rw [hsym x y]; exact h1.symm
        have hxne : A x u₀ ≠ 1 := by rw [hxu0]; decide
        have hyne : A y u₀ ≠ 1 := by rw [hyu0]; decide
        simp [hxne, hyne, hAxy, Lab2.dot, boolToZMod2]
      · -- x ∈ S₂, y ∈ S₁ ⇒ A x y = 0
        have h1 := hSS0 x u₀ hx1 hu₀ hxu0 y
        rw [hy1, hyu1] at h1
        have hAyx : A y x = 0 := by
          rcases zmod2_cases (A y x) with h0 | h1'
          · exact h0
          · rw [h1'] at h1; exact absurd h1 (by decide)
        have hxne : A x u₀ ≠ 1 := by rw [hxu0]; decide
        simp [hxne, hyu1, hsym x y, hAyx, Lab2.dot, boolToZMod2]
      · -- x ∈ S₁, y ∈ S₂ ⇒ A x y = 0
        have h1 := hSS0 y u₀ hy1 hu₀ hyu0 x
        rw [hx1, hxu1] at h1
        have hAxy : A x y = 0 := by
          rcases zmod2_cases (A x y) with h0 | h1'
          · exact h0
          · rw [h1'] at h1; exact absurd h1 (by decide)
        have hyne : A y u₀ ≠ 1 := by rw [hyu0]; decide
        simp [hxu1, hyne, hAxy, Lab2.dot, boolToZMod2]
      · -- x ∈ S₁, y ∈ S₁ ⇒ A x y = 1
        have hAxy : A x y = 1 := by
          rcases zmod2_cases (A x y) with h0 | h1
          · exfalso
            have h2 := hSS0 x y hx1 hy1 h0 u₀
            rw [hu₀, hsym u₀ x, hxu1, hsym u₀ y, hyu1] at h2
            exact absurd h2 (by decide)
          · exact h1
        simp [hxu1, hyu1, hAxy, Lab2.dot, boolToZMod2]
  rw [hasInvLe_iff_labels]
  refine ⟨fun v => (lab v).toVec, ?_⟩
  obtain ⟨hsymA, htr⟩ := hdec
  intro a b c hab hbc
  have hedge : ∀ u v, (invertByLabels O (fun z => (lab z).toVec)).edge u v ↔
      (invertByMatrix O A hsymA).edge u v := by
    intro u v
    simp only [invertByLabels, invertByMatrix, ← Lab2.dot_eq_gf2Dot, ← hlab_eq u v]
    cases (lab u).dot (lab v) <;> simp [boolToZMod2]
  exact (hedge a c).2 (htr a b c ((hedge a b).1 hab) ((hedge b c).1 hbc))

/-- **Unconditional `StarProp` Theorem:** Every tournament `O` with `inv(O) ≥ 3` (`¬ HasInvLe O 2`)
satisfies certificate `(*)` (`StarProp O`). -/
theorem starProp_of_not_hasInvLe_two {V : Type u} {O : Tournament V} (h : ¬ HasInvLe O 2) :
    StarProp O :=
  fun _ hbad => h (hasInvLe_two_of_isBadDecyclingMatrix hbad)

/-! ## 4. GF(2) Matrix Rank Lemmas, Schur Complements, and Lempel's Theorem -/

/-- Subadditivity of matrix rank over `ZMod 2`. -/
theorem rank_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n (ZMod 2)) :
    (A + B).rank ≤ A.rank + B.rank := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Matrix.rank, Matrix.rank, Matrix.rank]
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    have hadd : (A + B).mulVecLin x = A.mulVecLin x + B.mulVecLin x := by
      ext i; simp [Matrix.mulVec, dotProduct]
    rw [hadd]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ x)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have hmono : Module.finrank (ZMod 2) (LinearMap.range (A + B).mulVecLin) ≤
      Module.finrank (ZMod 2) ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :=
    Submodule.finrank_mono hle
  omega

/-- Rank of a block-diagonal matrix `fromBlocks A 0 0 B` equals `A.rank + B.rank`. -/
theorem rank_fromBlocks_zero {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype n₁] [Fintype n₂]
    (A : Matrix m₁ n₁ (ZMod 2)) (B : Matrix m₂ n₂ (ZMod 2)) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Matrix.rank, Matrix.rank, Matrix.rank]
  let eOut : (m₁ ⊕ m₂ → ZMod 2) ≃ₗ[ZMod 2] (m₁ → ZMod 2) × (m₂ → ZMod 2) :=
    LinearEquiv.sumArrowLequivProdArrow m₁ m₂ (ZMod 2) (ZMod 2)
  have heOut_apply : ∀ f : m₁ ⊕ m₂ → ZMod 2, eOut f = (f ∘ Sum.inl, f ∘ Sum.inr) := fun _ => rfl
  have hrange : Submodule.map (eOut : _ →ₗ[ZMod 2] _)
      (LinearMap.range (Matrix.fromBlocks A 0 0 B).mulVecLin) =
      (LinearMap.range A.mulVecLin).prod (LinearMap.range B.mulVecLin) := by
    ext ⟨y₁, y₂⟩
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_prod, LinearEquiv.coe_coe,
      heOut_apply]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, hEq⟩
      have h1 : A *ᵥ (x ∘ Sum.inl) = y₁ := by
        have := congrArg Prod.fst hEq
        ext i
        have hi := congrFun this i
        simpa [Function.comp_apply, Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec] using hi
      have h2 : B *ᵥ (x ∘ Sum.inr) = y₂ := by
        have := congrArg Prod.snd hEq
        ext i
        have hi := congrFun this i
        simpa [Function.comp_apply, Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec] using hi
      exact ⟨⟨x ∘ Sum.inl, h1⟩, ⟨x ∘ Sum.inr, h2⟩⟩
    · rintro ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
      refine ⟨(Matrix.fromBlocks A 0 0 B).mulVecLin (Sum.elim x₁ x₂), ⟨Sum.elim x₁ x₂, rfl⟩, ?_⟩
      apply Prod.ext
      · ext i
        simpa [Function.comp_apply, Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec] using
          congrFun hx₁ i
      · ext i
        simpa [Function.comp_apply, Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec] using
          congrFun hx₂ i
  have h1 := LinearEquiv.finrank_map_eq eOut (LinearMap.range (Matrix.fromBlocks A 0 0 B).mulVecLin)
  rw [hrange] at h1
  let eProd : ↥((LinearMap.range A.mulVecLin).prod (LinearMap.range B.mulVecLin)) ≃ₗ[ZMod 2]
      ↥(LinearMap.range A.mulVecLin) × ↥(LinearMap.range B.mulVecLin) :=
    { toFun := fun ⟨⟨a, b⟩, ha, hb⟩ => (⟨a, ha⟩, ⟨b, hb⟩)
      invFun := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => ⟨⟨a, b⟩, ha, hb⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [← h1, eProd.finrank_eq, Module.finrank_prod]

/-- `1×1` Schur complement of a symmetric `ZMod 2` matrix `M` at a diagonal pivot `M u u = 1`. -/
def schur1 {V : Type u} (M : Matrix V V (ZMod 2)) (u : V) : Matrix V V (ZMod 2) :=
  Matrix.of fun x y => M x y + M x u * M u y

theorem schur1_isSymm {V : Type u} {M : Matrix V V (ZMod 2)} (hsym : M.IsSymm) (u : V) :
    (schur1 M u).IsSymm := by
  ext x y
  have h : ∀ a b, M a b = M b a := fun a b => by
    have h1 := congrFun (congrFun hsym b) a
    simpa [Matrix.transpose_apply] using h1
  simp only [Matrix.transpose_apply, schur1, Matrix.of_apply, h y x, h y u, h u x, mul_comm]

theorem schur1_zero_row {V : Type u} {M : Matrix V V (ZMod 2)} {u : V} (hu : M u u = 1) (y : V) :
    schur1 M u u y = 0 := by
  simp only [schur1, Matrix.of_apply, hu, one_mul, zmod2_add_self']

theorem schur1_zero_col {V : Type u} {M : Matrix V V (ZMod 2)} {u : V} (hu : M u u = 1) (x : V) :
    schur1 M u x u = 0 := by
  simp only [schur1, Matrix.of_apply, hu, mul_one, zmod2_add_self']

/-- Exact rank drop for a `1×1` Schur complement at a diagonal pivot `M u u = 1`:
`M.rank = (schur1 M u).rank + 1`. -/
theorem rank_eq_rank_schur1_add_one {V : Type u} [Fintype V] [DecidableEq V]
    {M : Matrix V V (ZMod 2)} (hsym : M.IsSymm) {u : V} (hu : M u u = 1) :
    M.rank = (schur1 M u).rank + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsym_eq : ∀ a b, M a b = M b a := fun a b => by
    have h1 := congrFun (congrFun hsym b) a
    simpa [Matrix.transpose_apply] using h1
  -- Elementary congruence matrix P: P * M * Pᵀ = blockDiag(1, S_rest)
  let P : Matrix V V (ZMod 2) := Matrix.of fun x y =>
    (if x = y then 1 else 0) + (if x ≠ u ∧ y = u then M x u else 0)
  have hPP : P * P = 1 := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.one_apply, P, Matrix.of_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    have hrest : ∑ z ∈ Finset.univ.erase u,
        ((if x = z then (1 : ZMod 2) else 0) + (if x ≠ u ∧ z = u then M x u else 0)) *
        ((if z = y then (1 : ZMod 2) else 0) + (if z ≠ u ∧ y = u then M z u else 0)) =
        if x ≠ u then (if x = y then 1 else 0) + (if y = u then M x u else 0) else 0 := by
      by_cases hxu : x = u
      · subst hxu
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro z hz
        have hzu : z ≠ x := (Finset.mem_erase.1 hz).1
        simp [Ne.symm hzu]
      · simp only [hxu, ne_eq, not_false_eq_true, ↓reduceIte]
        have hxmem : x ∈ Finset.univ.erase u := Finset.mem_erase.2 ⟨hxu, Finset.mem_univ x⟩
        rw [Finset.sum_eq_single x]
        · simp [hxu]
        · intro z hz hzx
          have hzu : z ≠ u := (Finset.mem_erase.1 hz).1
          simp [Ne.symm hzx, hzu]
        · intro hxnot; exact absurd hxmem hxnot
    rw [hrest]
    by_cases hxu : x = u <;> by_cases hyu : y = u
    · subst hxu; subst hyu; simp
    · subst hxu; simp [hyu, Ne.symm hyu]
    · subst hyu; simp [hxu, zmod2_add_self']
    · simp [hxu, hyu, Ne.symm hyu]
  have hPdet : P.det ≠ 0 := by
    intro h0
    have h1 : (P * P).det = 1 := by rw [hPP, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hPtdet : Pᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  let N : Matrix V V (ZMod 2) := P * M * Pᵀ
  have hN_rank : N.rank = M.rank := by
    rw [Matrix.rank_mul_eq_left_of_det_ne_zero Pᵀ (P * M) hPtdet,
        Matrix.rank_mul_eq_right_of_det_ne_zero P M hPdet]
  have hPM : ∀ x y, (P * M) x y = if x = u then M u y else schur1 M u x y := by
    intro x y
    simp only [Matrix.mul_apply, P, Matrix.of_apply, schur1]
    by_cases hxu : x = u
    · subst hxu
      simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, add_zero]
      rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hzx; simp [Ne.symm hzx]
      · intro h; exact absurd (Finset.mem_univ x) h
    · simp only [hxu, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
      have hsum : ∑ z : V, ((if x = z then (1 : ZMod 2) else 0) + (if z = u then M x u else 0)) * M z y =
          (∑ z : V, (if x = z then (1 : ZMod 2) else 0) * M z y) +
          (∑ z : V, (if z = u then M x u else 0) * M z y) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ => by ring
      rw [hsum]
      simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  have hN_eq : ∀ x y, N x y =
      if x = u ∧ y = u then 1 else if x = u ∨ y = u then 0 else schur1 M u x y := by
    intro x y
    simp only [N, Matrix.mul_apply, Matrix.transpose_apply, hPM, P, Matrix.of_apply]
    have hsplit : ∑ z : V, (if x = u then M u z else schur1 M u x z) *
        ((if y = z then 1 else 0) + (if y ≠ u ∧ z = u then M y u else 0)) =
        (∑ z : V, (if x = u then M u z else schur1 M u x z) * (if y = z then 1 else 0)) +
        (∑ z : V, (if x = u then M u z else schur1 M u x z) * (if y ≠ u ∧ z = u then M y u else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [hsplit]
    have h1 : ∑ z : V, (if x = u then M u z else schur1 M u x z) * (if y = z then 1 else 0) =
        if x = u then M u y else schur1 M u x y := by
      rw [Finset.sum_eq_single y]
      · simp
      · intro z _ hzy; simp [Ne.symm hzy]
      · intro h; exact absurd (Finset.mem_univ y) h
    have h2 : ∑ z : V, (if x = u then M u z else schur1 M u x z) * (if y ≠ u ∧ z = u then M y u else 0) =
        if y ≠ u then (if x = u then M u u else schur1 M u x u) * M y u else 0 := by
      by_cases hyu : y = u
      · simp [hyu]
      · simp only [hyu, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
        rw [Finset.sum_eq_single u]
        · simp
        · intro z _ hzu; simp [hzu]
        · intro h; exact absurd (Finset.mem_univ u) h
    rw [h1, h2]
    by_cases hxu : x = u <;> by_cases hyu : y = u
    · subst hxu; subst hyu; simp [hu]
    · subst hxu; simp [hyu, hu, hsym_eq x y, zmod2_add_self']
    · subst hyu; simp [hxu, schur1_zero_col hu]
    · simp [hxu, hyu, schur1_zero_col hu]
  -- Reindex V ≃ Unit ⊕ {x : V // x ≠ u}
  let e : Unit ⊕ {x : V // x ≠ u} ≃ V :=
    { toFun := fun s => match s with | .inl () => u | .inr ⟨x, _⟩ => x
      invFun := fun x => if h : x = u then .inl () else .inr ⟨x, h⟩
      left_inv := fun s => by cases s with | inl a => cases a; simp | inr x => simp [x.2]
      right_inv := fun x => by by_cases h : x = u <;> simp [h] }
  let Ssub : Matrix {x : V // x ≠ u} {x : V // x ≠ u} (ZMod 2) :=
    (schur1 M u).submatrix Subtype.val Subtype.val
  have hN_block : N.submatrix e e = Matrix.fromBlocks (1 : Matrix Unit Unit (ZMod 2)) 0 0 Ssub := by
    ext a b
    cases a with
    | inl a =>
      cases a
      cases b with
      | inl b => cases b; simp [e, hN_eq]
      | inr b => simp [e, hN_eq, b.2]
    | inr a =>
      cases b with
      | inl b => cases b; simp [e, hN_eq, a.2]
      | inr b => simp [e, hN_eq, a.2, b.2, Ssub]
  have hS_block : (schur1 M u).submatrix e e = Matrix.fromBlocks (0 : Matrix Unit Unit (ZMod 2)) 0 0 Ssub := by
    ext a b
    cases a with
    | inl a =>
      cases a
      cases b with
      | inl b => cases b; simp [e, schur1_zero_row hu]
      | inr b => simp [e, schur1_zero_row hu]
    | inr a =>
      cases b with
      | inl b => cases b; simp [e, schur1_zero_col hu]
      | inr b => simp [e, Ssub]
  have h1 : M.rank = 1 + Ssub.rank := by
    rw [← hN_rank, ← Matrix.rank_submatrix N e e, hN_block, rank_fromBlocks_zero, Matrix.rank_one,
      Fintype.card_unique]
  have h2 : (schur1 M u).rank = Ssub.rank := by
    rw [← Matrix.rank_submatrix (schur1 M u) e e, hS_block, rank_fromBlocks_zero, Matrix.rank_zero,
      zero_add]
  omega

/-- `2×2` Schur complement of a symmetric `ZMod 2` matrix `M` at a nonsingular `2×2` principal
submatrix `M[{u, w}]` (`M u u * M w w + M u w * M w u = 1`). -/
def schur2 {V : Type u} (M : Matrix V V (ZMod 2)) (u w : V) : Matrix V V (ZMod 2) :=
  Matrix.of fun x y =>
    M x y + (M w w * M x u * M u y + M u w * M x u * M w y +
      M u w * M x w * M u y + M u u * M x w * M w y)

theorem schur2_isSymm {V : Type u} {M : Matrix V V (ZMod 2)} (hsym : M.IsSymm) (u w : V) :
    (schur2 M u w).IsSymm := by
  ext x y
  have h : ∀ a b, M a b = M b a := fun a b => by
    have h1 := congrFun (congrFun hsym b) a
    simpa [Matrix.transpose_apply] using h1
  simp only [Matrix.transpose_apply, schur2, Matrix.of_apply, h y x, h y u, h u x, h y w, h w x]
  ring

theorem schur2_zero_row_u {V : Type u} {M : Matrix V V (ZMod 2)} (hsym : M.IsSymm) {u w : V}
    (hdet : M u u * M w w + M u w * M w u = 1) (y : V) :
    schur2 M u w u y = 0 := by
  have hwu : M w u = M u w := by
    have h1 := congrFun (congrFun hsym u) w; simpa [Matrix.transpose_apply] using h1
  simp only [schur2, Matrix.of_apply]
  rw [hwu] at hdet
  have hcalc : M u y + (M w w * M u u * M u y + M u w * M u u * M w y +
      M u w * M u w * M u y + M u u * M u w * M w y) =
      (1 + (M u u * M w w + M u w * M u w)) * M u y + (M u u * M u w + M u u * M u w) * M w y := by
    ring
  rw [hcalc, hdet, zmod2_add_self', zmod2_add_self', zero_mul, zero_mul, add_zero]

theorem schur2_zero_row_w {V : Type u} {M : Matrix V V (ZMod 2)} (hsym : M.IsSymm) {u w : V}
    (hdet : M u u * M w w + M u w * M w u = 1) (y : V) :
    schur2 M u w w y = 0 := by
  have hwu : M w u = M u w := by
    have h1 := congrFun (congrFun hsym u) w; simpa [Matrix.transpose_apply] using h1
  simp only [schur2, Matrix.of_apply, hwu]
  rw [hwu] at hdet
  have hcalc : M w y + (M w w * M u w * M u y + M u w * M u w * M w y +
      M u w * M w w * M u y + M u u * M w w * M w y) =
      (1 + (M u u * M w w + M u w * M u w)) * M w y + (M w w * M u w + M w w * M u w) * M u y := by
    ring
  rw [hcalc, hdet, zmod2_add_self', zmod2_add_self', zero_mul, zero_mul, add_zero]

theorem schur2_zero_col_u {V : Type u} {M : Matrix V V (ZMod 2)} (hsym : M.IsSymm) {u w : V}
    (hdet : M u u * M w w + M u w * M w u = 1) (x : V) :
    schur2 M u w x u = 0 := by
  have h1 := congrFun (congrFun (schur2_isSymm hsym u w) u) x
  rw [Matrix.transpose_apply] at h1
  exact h1.trans (schur2_zero_row_u hsym hdet x)

theorem schur2_zero_col_w {V : Type u} {M : Matrix V V (ZMod 2)} (hsym : M.IsSymm) {u w : V}
    (hdet : M u u * M w w + M u w * M w u = 1) (x : V) :
    schur2 M u w x w = 0 := by
  have h1 := congrFun (congrFun (schur2_isSymm hsym u w) w) x
  rw [Matrix.transpose_apply] at h1
  exact h1.trans (schur2_zero_row_w hsym hdet x)

/-- Exact rank drop for a `2×2` Schur complement at a nonsingular principal submatrix `M[{u, w}]`:
`M.rank = (schur2 M u w).rank + 2`. -/
theorem rank_eq_rank_schur2_add_two {V : Type u} [Fintype V] [DecidableEq V]
    {M : Matrix V V (ZMod 2)} (hsym : M.IsSymm) {u w : V} (hne : u ≠ w)
    (hdet : M u u * M w w + M u w * M w u = 1) :
    M.rank = (schur2 M u w).rank + 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsym_eq : ∀ a b, M a b = M b a := fun a b => by
    have h1 := congrFun (congrFun hsym b) a
    simpa [Matrix.transpose_apply] using h1
  have hwu : M w u = M u w := hsym_eq w u
  -- Coefficients of M[{u,w}]⁻¹ * [M x u, M x w]ᵀ
  let cu : V → ZMod 2 := fun x => M w w * M x u + M u w * M x w
  let cw : V → ZMod 2 := fun x => M u w * M x u + M u u * M x w
  -- Block lower-triangular involutive congruence matrix P: P * P = 1
  let P : Matrix V V (ZMod 2) := Matrix.of fun x y =>
    (if x = y then 1 else 0) +
      (if x ≠ u ∧ x ≠ w then (if y = u then cu x else 0) + (if y = w then cw x else 0) else 0)
  have hPP : P * P = 1 := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.one_apply, P, Matrix.of_apply]
    by_cases hxu : x = u
    · subst hxu
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero]
      rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hzx; simp [Ne.symm hzx]
      · intro h; exact absurd (Finset.mem_univ x) h
    · by_cases hxw : x = w
      · subst hxw
        simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero]
        rw [Finset.sum_eq_single x]
        · simp
        · intro z _ hzx; simp [Ne.symm hzx]
        · intro h; exact absurd (Finset.mem_univ x) h
      · have hterm : ∀ z : V,
            ((if x = z then (1 : ZMod 2) else 0) +
              (if x ≠ u ∧ x ≠ w then (if z = u then cu x else 0) + (if z = w then cw x else 0) else 0)) *
            ((if z = y then (1 : ZMod 2) else 0) +
              (if z ≠ u ∧ z ≠ w then (if y = u then cu z else 0) + (if y = w then cw z else 0) else 0)) =
            (if z = x then (if x = y then 1 else 0) + (if y = u then cu x else 0) + (if y = w then cw x else 0) else 0) +
            (if z = u then cu x * (if u = y then 1 else 0) else 0) +
            (if z = w then cw x * (if w = y then 1 else 0) else 0) := by
          intro z
          by_cases hzx : z = x
          · subst hzx; simp [hxu, hxw, add_assoc]
          · by_cases hzu : z = u
            · subst hzu; simp [hxu, hxw, hne, hzx]
            · by_cases hzw : z = w
              · subst hzw; simp [hxu, hxw, hne.symm, hzx]
              · simp [hzx, Ne.symm hzx, hzu, hzw]
        simp_rw [hterm, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases hyu : y = u
        · subst hyu; simp [hxu, hne, hne.symm, zmod2_add_self']
        · by_cases hyw : y = w
          · subst hyw; simp [hxw, hyu, hne, zmod2_add_self']
          · simp [hyu, hyw, Ne.symm hyu, Ne.symm hyw]
  have hPdet : P.det ≠ 0 := by
    intro h0
    have h1 : (P * P).det = 1 := by rw [hPP, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hPtdet : Pᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  let N : Matrix V V (ZMod 2) := P * M * Pᵀ
  have hN_rank : N.rank = M.rank := by
    rw [Matrix.rank_mul_eq_left_of_det_ne_zero Pᵀ (P * M) hPtdet,
        Matrix.rank_mul_eq_right_of_det_ne_zero P M hPdet]
  have hPM : ∀ x y, (P * M) x y =
      if x = u ∨ x = w then M x y else schur2 M u w x y := by
    intro x y
    simp only [Matrix.mul_apply, P, Matrix.of_apply, schur2]
    by_cases hxw_or : x = u ∨ x = w
    · have hnot : ¬ (x ≠ u ∧ x ≠ w) := by rcases hxw_or with rfl | rfl <;> simp
      simp only [hxw_or, hnot, ↓reduceIte, add_zero]
      rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hzx; simp [Ne.symm hzx]
      · intro h; exact absurd (Finset.mem_univ x) h
    · push Not at hxw_or
      obtain ⟨hxu, hxw⟩ := hxw_or
      simp only [hxu, hxw, or_self, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      have hterm : ∀ z : V,
          ((if x = z then (1 : ZMod 2) else 0) + ((if z = u then cu x else 0) + (if z = w then cw x else 0))) * M z y =
          (if z = x then M x y else 0) + (if z = u then cu x * M u y else 0) + (if z = w then cw x * M w y else 0) := by
        intro z
        by_cases hzx : z = x
        · subst hzx; simp [hxu, hxw]
        · by_cases hzu : z = u
          · subst hzu; simp [hzx, Ne.symm hzx, hne]
          · by_cases hzw : z = w
            · subst hzw; simp [hzx, Ne.symm hzx, hne.symm]
            · simp [hzx, Ne.symm hzx, hzu, hzw]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, cu, cw]
      ring
  have hN_eq : ∀ x y, N x y =
      if (x = u ∨ x = w) ∧ (y = u ∨ y = w) then M x y
      else if (x = u ∨ x = w) ∨ (y = u ∨ y = w) then 0
      else schur2 M u w x y := by
    intro x y
    simp only [N, Matrix.mul_apply, Matrix.transpose_apply, hPM, P, Matrix.of_apply]
    by_cases hy : y = u ∨ y = w
    · have hnot : ¬ (y ≠ u ∧ y ≠ w) := by rcases hy with rfl | rfl <;> simp
      simp only [hy, hnot, ↓reduceIte, add_zero, and_true, or_true]
      rw [Finset.sum_eq_single y]
      · by_cases hx : x = u ∨ x = w
        · simp [hx]
        · simp only [hx, ↓reduceIte, mul_one]
          rcases hy with rfl | rfl
          · exact schur2_zero_col_u hsym hdet x
          · exact schur2_zero_col_w hsym hdet x
      · intro z _ hzy; simp [Ne.symm hzy]
      · intro h; exact absurd (Finset.mem_univ y) h
    · push Not at hy
      obtain ⟨hyu, hyw⟩ := hy
      have hterm : ∀ z : V,
          (if x = u ∨ x = w then M x z else schur2 M u w x z) *
          ((if y = z then 1 else 0) +
            (if y ≠ u ∧ y ≠ w then (if z = u then cu y else 0) + (if z = w then cw y else 0) else 0)) =
          (if z = y then (if x = u ∨ x = w then M x y else schur2 M u w x y) else 0) +
          (if z = u then (if x = u ∨ x = w then M x u else schur2 M u w x u) * cu y else 0) +
          (if z = w then (if x = u ∨ x = w then M x w else schur2 M u w x w) * cw y else 0) := by
        intro z
        by_cases hzy : z = y
        · subst hzy; simp [hyu, hyw]
        · by_cases hzu : z = u
          · subst hzu; simp [hzy, Ne.symm hzy, hyw, hne]
          · by_cases hzw : z = w
            · subst hzw; simp [hzy, Ne.symm hzy, hyu, hne.symm]
            · simp [hzy, Ne.symm hzy, hzu, hzw, hyu, hyw]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hyu, hyw, or_self, and_false, or_false]
      by_cases hx : x = u ∨ x = w
      · simp only [hx, ↓reduceIte]
        rw [hwu] at hdet
        rcases hx with hxu | hxw
        · subst hxu
          simp only [cu, cw, hsym_eq y x, hsym_eq y w]
          have hcalc : M x y + M x x * (M w w * M x y + M x w * M w y) +
              M x w * (M x w * M x y + M x x * M w y) =
              (1 + (M x x * M w w + M x w * M x w)) * M x y +
              (M x x * M x w + M x x * M x w) * M w y := by ring
          rw [hcalc, hdet, zmod2_add_self', zmod2_add_self', zero_mul, zero_mul, add_zero]
        · subst hxw
          simp only [cu, cw, hsym_eq y u, hsym_eq y x, hwu]
          have hcalc : M x y + M u x * (M x x * M u y + M u x * M x y) +
              M x x * (M u x * M u y + M u u * M x y) =
              (1 + (M u u * M x x + M u x * M u x)) * M x y +
              (M u x * M x x + M u x * M x x) * M u y := by ring
          rw [hcalc, hdet, zmod2_add_self', zmod2_add_self', zero_mul, zero_mul, add_zero]
      · simp only [hx, ↓reduceIte, schur2_zero_col_u hsym hdet, schur2_zero_col_w hsym hdet,
          zero_mul, add_zero]
  -- Reindex V ≃ Bool ⊕ {x : V // x ≠ u ∧ x ≠ w}
  let e : Bool ⊕ {x : V // x ≠ u ∧ x ≠ w} ≃ V :=
    { toFun := fun s => match s with | .inl false => u | .inl true => w | .inr ⟨x, _⟩ => x
      invFun := fun x =>
        if h1 : x = u then .inl false
        else if h2 : x = w then .inl true
        else .inr ⟨x, h1, h2⟩
      left_inv := fun s => by
        cases s with
        | inl b => cases b <;> simp [hne.symm]
        | inr x => simp [x.2.1, x.2.2]
      right_inv := fun x => by
        by_cases h1 : x = u
        · simp [h1]
        · by_cases h2 : x = w <;> simp [h1, h2, hne.symm] }
  let A2 : Matrix Bool Bool (ZMod 2) := Matrix.of fun a b =>
    M (if a then w else u) (if b then w else u)
  let Ssub : Matrix {x : V // x ≠ u ∧ x ≠ w} {x : V // x ≠ u ∧ x ≠ w} (ZMod 2) :=
    (schur2 M u w).submatrix Subtype.val Subtype.val
  have hA2_det : A2.det = 1 := by
    have hdet2 : A2.det = A2 false false * A2 true true - A2 false true * A2 true false := by
      rw [Matrix.det_apply]
      have huniv : (Finset.univ : Finset (Equiv.Perm Bool)) = {1, Equiv.swap false true} := by
        ext σ
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        by_cases h0 : σ false = false
        · left
          ext b
          cases b
          · exact h0
          · cases h1 : σ true with
            | false => exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
            | true => rfl
        · right
          have h0' : σ false = true := by cases h : σ false <;> simp_all
          ext b
          cases b
          · exact h0'
          · cases h1 : σ true with
            | false => rfl
            | true => exact absurd (σ.injective (h1.trans h0'.symm)) (by decide)
      rw [huniv, Finset.sum_pair (by intro h; have := congrArg (fun f => f false) h; simp at this)]
      have hsw0 : Equiv.swap false true false = true := rfl
      have hsw1 : Equiv.swap false true true = false := rfl
      simp only [Fintype.prod_bool, Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq,
        Equiv.Perm.sign_swap (by decide : (false : Bool) ≠ true), sub_eq_add_neg, zmod2_neg_eq,
        hsw0, hsw1, Units.smul_def, Units.val_neg, Units.val_one, neg_smul]
      ring
    rw [hdet2, zmod2_sub_eq_add]
    simpa [A2] using hdet
  have hA2_rank : A2.rank = 2 := by
    have hne0 : A2.det ≠ 0 := by rw [hA2_det]; exact one_ne_zero
    simpa using Matrix.rank_of_det_ne_zero hne0
  have hN_block : N.submatrix e e = Matrix.fromBlocks A2 0 0 Ssub := by
    ext a b
    cases a with
    | inl a =>
      cases b with
      | inl b => cases a <;> cases b <;> simp [e, hN_eq, A2]
      | inr b => cases a <;> simp [e, hN_eq, b.2.1, b.2.2]
    | inr a =>
      cases b with
      | inl b => cases b <;> simp [e, hN_eq, a.2.1, a.2.2]
      | inr b => simp [e, hN_eq, a.2.1, a.2.2, b.2.1, b.2.2, Ssub]
  have hS_block : (schur2 M u w).submatrix e e = Matrix.fromBlocks (0 : Matrix Bool Bool (ZMod 2)) 0 0 Ssub := by
    ext a b
    cases a with
    | inl a =>
      cases b with
      | inl b => cases a <;> cases b <;> simp [e, schur2_zero_row_u hsym hdet, schur2_zero_row_w hsym hdet]
      | inr b => cases a <;> simp [e, schur2_zero_row_u hsym hdet, schur2_zero_row_w hsym hdet]
    | inr a =>
      cases b with
      | inl b => cases b <;> simp [e, schur2_zero_col_u hsym hdet, schur2_zero_col_w hsym hdet]
      | inr b => simp [e, Ssub]
  have h1 : M.rank = 2 + Ssub.rank := by
    rw [← hN_rank, ← Matrix.rank_submatrix N e e, hN_block, rank_fromBlocks_zero, hA2_rank]
  have h2 : (schur2 M u w).rank = Ssub.rank := by
    rw [← Matrix.rank_submatrix (schur2 M u w) e e, hS_block, rank_fromBlocks_zero, Matrix.rank_zero,
      zero_add]
  omega

/-- Every symmetric `ZMod 2` matrix with zero diagonal has even rank (alternating rank parity). -/
theorem even_rank_of_isSymm_zero_diag {V : Type u} [Fintype V] [DecidableEq V]
    (M : Matrix V V (ZMod 2)) (hsym : M.IsSymm) (hdiag : ∀ v : V, M v v = 0) :
    Even M.rank := by
  suffices h : ∀ r : ℕ, ∀ (A : Matrix V V (ZMod 2)),
      A.rank = r → A.IsSymm → (∀ v, A v v = 0) → Even r from h M.rank M rfl hsym hdiag
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro A hr hAsym hAdiag
    by_cases hA0 : A = 0
    · rw [hA0, Matrix.rank_zero] at hr
      subst hr
      exact ⟨0, rfl⟩
    · have hex : ∃ u w : V, A u w ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hA0 (by ext u w; exact hall u w)
      obtain ⟨u, w, huw⟩ := hex
      have hne : u ≠ w := fun h => by subst h; exact huw (hAdiag u)
      have h1 : A u w = 1 := by
        rcases zmod2_cases (A u w) with h0 | h1
        · exact absurd h0 huw
        · exact h1
      have hwu : A w u = 1 := by
        have h := congrFun (congrFun hAsym u) w
        simpa [Matrix.transpose_apply, h1] using h
      have hdet : A u u * A w w + A u w * A w u = 1 := by
        rw [hAdiag u, hAdiag w, h1, hwu]; decide
      have hrank := rank_eq_rank_schur2_add_two hAsym hne hdet
      have hSdiag : ∀ x, schur2 A u w x x = 0 := by
        intro x
        have hsym_x : ∀ a b, A a b = A b a := fun a b => by
          have h := congrFun (congrFun hAsym b) a; simpa [Matrix.transpose_apply] using h
        simp only [schur2, Matrix.of_apply, hAdiag, zero_mul, zero_add, add_zero, hsym_x u x,
          hsym_x w x, h1, one_mul]
        have hcomm : A x u * A x w + A x w * A x u = 0 := by
          rw [mul_comm (A x w) (A x u)]; exact zmod2_add_self' _
        exact hcomm
      have hlt : (schur2 A u w).rank < r := by omega
      have hev := ih (schur2 A u w).rank hlt (schur2 A u w) rfl (schur2_isSymm hAsym u w) hSdiag
      rcases hev with ⟨m, hm⟩
      refine ⟨m + 1, ?_⟩
      omega

/-- **Behague–Gaudart-Wifling Lemma 3.1:** Every symmetric `ZMod 2` matrix of rank `≥ 2` has a
nonsingular `2×2` principal submatrix. -/
theorem exists_nonsingular_two_by_two_of_two_le_rank {V : Type u} [Fintype V] [DecidableEq V]
    {M : Matrix V V (ZMod 2)} (hsym : M.IsSymm) (hr : 2 ≤ M.rank) :
    ∃ u w : V, u ≠ w ∧ M u u * M w w + M u w * M w u = 1 := by
  by_contra hnone
  push Not at hnone
  have hdet0 : ∀ u w : V, u ≠ w → M u u * M w w + M u w * M w u = 0 := by
    intro u w hne
    rcases zmod2_cases (M u u * M w w + M u w * M w u) with h0 | h1
    · exact h0
    · exact absurd h1 (hnone u w hne)
  have hsym_eq : ∀ a b, M a b = M b a := fun a b => by
    have h1 := congrFun (congrFun hsym b) a; simpa [Matrix.transpose_apply] using h1
  -- M is rank ≤ 1: M u w = M u u * M w w for all u, w!
  have hrank1 : M = Matrix.vecMulVec (fun u => M u u) (fun w => M w w) := by
    ext u w
    simp only [Matrix.vecMulVec_apply]
    by_cases hne : u = w
    · subst hne; exact (zmod2_mul_self (M u u)).symm
    · have h0 := hdet0 u w hne
      rw [hsym_eq w u, zmod2_mul_self] at h0
      rcases zmod2_cases (M u u * M w w) with ha | ha <;>
        rcases zmod2_cases (M u w) with hb | hb <;>
        simp [ha, hb] at h0 ⊢
  have hle1 : M.rank ≤ 1 := by
    rw [hrank1]
    exact Matrix.rank_vecMulVec_le _ _
  omega

/-- **Lempel's Factorization Theorem (nonzero diagonal):** Every symmetric `ZMod 2` matrix `M`
of rank `r` with a nonzero diagonal factors as `M = X * Xᵀ` with `r` columns. -/
theorem exists_gram_of_isSymm_nonzero_diag {V : Type u} [Fintype V] [DecidableEq V]
    (M : Matrix V V (ZMod 2)) (hsym : M.IsSymm) (hnz : ∃ u : V, M u u = 1) :
    ∃ X : V → Fin M.rank → ZMod 2, ∀ x y : V, M x y = zmodDot (X x) (X y) := by
  suffices h : ∀ r : ℕ, ∀ (A : Matrix V V (ZMod 2)),
      A.rank = r → A.IsSymm → (∃ u : V, A u u = 1) →
      ∃ X : V → Fin r → ZMod 2, ∀ x y : V, A x y = zmodDot (X x) (X y) from
    h M.rank M rfl hsym hnz
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro A hr hAsym ⟨u, hu⟩
    have hAsym_eq : ∀ a b, A a b = A b a := fun a b => by
      have h := congrFun (congrFun hAsym b) a; simpa [Matrix.transpose_apply] using h
    let S := schur1 A u
    have hSsym : S.IsSymm := schur1_isSymm hAsym u
    have hSr : A.rank = S.rank + 1 := rank_eq_rank_schur1_add_one hAsym hu
    have hr_pos : 1 ≤ r := by omega
    by_cases hS0 : S = 0
    · -- r = 1: A = v vᵀ where v x = A x u
      have hr1 : r = 1 := by rw [hS0, Matrix.rank_zero] at hSr; omega
      subst hr1
      refine ⟨fun x _ => A x u, ?_⟩
      intro x y
      have h0 : S x y = 0 := congrFun (congrFun hS0 x) y
      simp only [S, schur1, Matrix.of_apply] at h0
      have heq : A x y = A x u * A u y := by
        rcases zmod2_cases (A x y) with ha | ha <;>
          rcases zmod2_cases (A x u * A u y) with hb | hb <;> simp [ha, hb] at h0 ⊢
      rw [heq, hAsym_eq u y]
      simp [zmodDot]
    · by_cases hSnz : ∃ w : V, S w w = 1
      · -- Case 1: S has nonzero diagonal; induct on S (rank r - 1)
        obtain ⟨Y, hY⟩ := ih S.rank (by omega) S rfl hSsym hSnz
        let X : V → Fin r → ZMod 2 := fun x i =>
          if hi : i.val < S.rank then Y x ⟨i.val, hi⟩ else A x u
        refine ⟨X, ?_⟩
        intro x y
        have hdot : zmodDot (X x) (X y) = zmodDot (Y x) (Y y) + A x u * A y u := by
          unfold zmodDot
          have hr_eq : r = S.rank + 1 := by omega
          subst hr_eq
          rw [Fin.sum_univ_castSucc]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            simp [X, i.isLt]
          · simp [X]
        rw [hdot, ← hY x y, hAsym_eq y u]
        simp only [S, schur1, Matrix.of_apply]
        rw [add_assoc, zmod2_add_self', add_zero]
      · -- Case 2: S ≠ 0 has zero diagonal! Use I₁ ⊕ H ≅ I₃:
        -- A = S'' + (v + r_a)(v + r_a)ᵀ + (v + r_b)(v + r_b)ᵀ + (v + r_a + r_b)(v + r_a + r_b)ᵀ
        -- Letting A_next = S'' + (v + r_a + r_b)(v + r_a + r_b)ᵀ has rank r - 2 and diagonal 1 at u!
        push Not at hSnz
        have hSdiag : ∀ w : V, S w w = 0 := fun w => by
          rcases zmod2_cases (S w w) with h0 | h1
          · exact h0
          · exact absurd h1 (hSnz w)
        have hex : ∃ a b : V, S a b ≠ 0 := by
          by_contra hall; push Not at hall
          exact hS0 (by ext a b; exact hall a b)
        obtain ⟨a, b, hab_ne0⟩ := hex
        have hab_ne : a ≠ b := fun h => by subst h; exact hab_ne0 (hSdiag a)
        have hab1 : S a b = 1 := by
          rcases zmod2_cases (S a b) with h0 | h1
          · exact absurd h0 hab_ne0
          · exact h1
        have hba1 : S b a = 1 := by
          have h := congrFun (congrFun hSsym a) b
          simpa [Matrix.transpose_apply, hab1] using h
        have hSdet : S a a * S b b + S a b * S b a = 1 := by
          rw [hSdiag a, hSdiag b, hab1, hba1]; decide
        let S2 := schur2 S a b
        have hS2sym : S2.IsSymm := schur2_isSymm hSsym a b
        have hS2r : S.rank = S2.rank + 2 := rank_eq_rank_schur2_add_two hSsym hab_ne hSdet
        -- Define v x = A x u, ra x = S x a, rb x = S x b, w3 x = v x + ra x + rb x
        let v : V → ZMod 2 := fun x => A x u
        let ra : V → ZMod 2 := fun x => S x a
        let rb : V → ZMod 2 := fun x => S x b
        let w1 : V → ZMod 2 := fun x => v x + ra x
        let w2 : V → ZMod 2 := fun x => v x + rb x
        let w3 : V → ZMod 2 := fun x => v x + ra x + rb x
        -- Note S2 u _ = 0, ra u = 0, rb u = 0, v u = 1
        have hrau : ra u = 0 := schur1_zero_row hu a
        have hrbu : rb u = 0 := schur1_zero_row hu b
        have hS2u : ∀ y, S2 u y = 0 := fun y => by
          simp only [S2, schur2, Matrix.of_apply, S, schur1_zero_row hu, mul_zero, zero_mul, add_zero]
        let B : Matrix V V (ZMod 2) := S2 + Matrix.vecMulVec w3 w3
        have hBsym : B.IsSymm := by
          ext x y
          have h2 := congrFun (congrFun hS2sym y) x
          simp only [B, Matrix.transpose_apply, Matrix.add_apply, Matrix.vecMulVec_apply] at h2 ⊢
          rw [h2, mul_comm (w3 y) (w3 x)]
        have hBu : B u u = 1 := by
          simp only [B, Matrix.add_apply, Matrix.vecMulVec_apply, hS2u u, zero_add, w3, v, hu,
            hrau, hrbu, add_zero, mul_one]
        have hschurB : schur1 B u = S2 := by
          ext x y
          have hBu_row : ∀ z, B u z = w3 z := fun z => by
            simp only [B, Matrix.add_apply, Matrix.vecMulVec_apply, hS2u z, zero_add, w3, v, hu,
              hrau, hrbu, add_zero, one_mul]
          have hBu_col : ∀ z, B z u = w3 z := fun z => by
            have h := congrFun (congrFun hBsym u) z
            simpa [Matrix.transpose_apply, hBu_row z] using h
          simp only [schur1, Matrix.of_apply, hBu_row, hBu_col, B, Matrix.add_apply,
            Matrix.vecMulVec_apply, add_assoc, zmod2_add_self', add_zero]
        have hBr : B.rank = r - 2 := by
          have h1 := rank_eq_rank_schur1_add_one hBsym hBu
          rw [hschurB] at h1
          omega
        -- Induct on B (rank r - 2 < r, nonzero diagonal at u)!
        obtain ⟨Y, hY⟩ := ih B.rank (by omega) B rfl hBsym ⟨u, hBu⟩
        have hS_decomp : ∀ x y, S x y = S2 x y + (ra x * rb y + rb x * ra y) := by
          intro x y
          have hSsym_eq : ∀ p q, S p q = S q p := fun p q => by
            have h := congrFun (congrFun hSsym q) p; simpa [Matrix.transpose_apply] using h
          simp only [S2, schur2, Matrix.of_apply, hSdiag, zero_mul, zero_add, add_zero, hab1,
            one_mul, ra, rb, hSsym_eq a y, hSsym_eq b y]
          rw [add_assoc, zmod2_add_self', add_zero]
        have hA_decomp : ∀ x y, A x y = B x y + w1 x * w1 y + w2 x * w2 y := by
          intro x y
          have hAS : A x y = S x y + v x * v y := by
            simp only [S, schur1, Matrix.of_apply, v, hAsym_eq u y, add_assoc, zmod2_add_self',
              add_zero]
          rw [hAS, hS_decomp x y]
          simp only [B, Matrix.add_apply, Matrix.vecMulVec_apply, w1, w2, w3]
          -- Algebraic identity in ZMod 2:
          -- v x * v y + ra x * rb y + rb x * ra y = w3 x * w3 y + w1 x * w1 y + w2 x * w2 y
          have hid : ∀ p1 q1 p2 q2 p3 q3 : ZMod 2,
              p1 * q1 + (p2 * q3 + p3 * q2) =
                (p1 + p2 + p3) * (q1 + q2 + q3) + (p1 + p2) * (q1 + q2) + (p1 + p3) * (q1 + q3) := by
            intro p1 q1 p2 q2 p3 q3
            fin_cases p1 <;> fin_cases q1 <;> fin_cases p2 <;> fin_cases q2 <;>
              fin_cases p3 <;> fin_cases q3 <;> decide
          have hgoal := hid (v x) (v y) (ra x) (ra y) (rb x) (rb y)
          calc S2 x y + (ra x * rb y + rb x * ra y) + v x * v y
              = S2 x y + (v x * v y + (ra x * rb y + rb x * ra y)) := by ring
            _ = S2 x y + ((v x + ra x + rb x) * (v y + ra y + rb y) +
                  (v x + ra x) * (v y + ra y) + (v x + rb x) * (v y + rb y)) := by rw [hgoal]
            _ = S2 x y + (v x + ra x + rb x) * (v y + ra y + rb y) +
                  (v x + ra x) * (v y + ra y) + (v x + rb x) * (v y + rb y) := by ring
        have hr_eq : r = B.rank + 2 := by omega
        subst hr_eq
        let X : V → Fin (B.rank + 2) → ZMod 2 := fun x i =>
          if hi : i.val < B.rank then Y x ⟨i.val, hi⟩
          else if i.val = B.rank then w1 x
          else w2 x
        refine ⟨X, ?_⟩
        intro x y
        rw [hA_decomp x y, hY x y]
        unfold zmodDot
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have h1 : ∑ i : Fin B.rank, X x i.castSucc.castSucc * X y i.castSucc.castSucc =
            ∑ i : Fin B.rank, Y x i * Y y i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [X, i.isLt]
        have h2 : X x (Fin.last B.rank).castSucc = w1 x := by simp [X]
        have h3 : X y (Fin.last B.rank).castSucc = w1 y := by simp [X]
        have h4 : X x (Fin.last (B.rank + 1)) = w2 x := by simp [X]
        have h5 : X y (Fin.last (B.rank + 1)) = w2 y := by simp [X]
        rw [h1, h2, h3, h4, h5]

/-- **Lempel's Factorization Theorem (general `r + 1` columns):** Every symmetric `ZMod 2` matrix `M`
of rank `r` factors as `M = X * Xᵀ` with `r + 1` columns. -/
theorem exists_gram_succ_of_isSymm {V : Type u} [Fintype V] [DecidableEq V]
    (M : Matrix V V (ZMod 2)) (hsym : M.IsSymm) :
    ∃ X : V → Fin (M.rank + 1) → ZMod 2, ∀ x y : V, M x y = zmodDot (X x) (X y) := by
  by_cases hnz : ∃ u : V, M u u = 1
  · obtain ⟨X, hX⟩ := exists_gram_of_isSymm_nonzero_diag M hsym hnz
    refine ⟨fun x i => if hi : i.val < M.rank then X x ⟨i.val, hi⟩ else 0, ?_⟩
    intro x y
    rw [hX x y]
    unfold zmodDot
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false,
      mul_zero, add_zero]
  · -- Zero diagonal: either M = 0, or pad with an extra vertex having diagonal 1!
    push Not at hnz
    have hdiag : ∀ u : V, M u u = 0 := fun u => by
      rcases zmod2_cases (M u u) with h0 | h1
      · exact h0
      · exact absurd h1 (hnz u)
    let M' : Matrix (Option V) (Option V) (ZMod 2) := Matrix.of fun a b =>
      match a, b with
      | none, none => 1
      | none, some _ => 0
      | some _, none => 0
      | some x, some y => M x y
    have hM'sym : M'.IsSymm := by
      ext a b
      cases a with
      | none => cases b <;> rfl
      | some x =>
        cases b with
        | none => rfl
        | some y =>
          have h := congrFun (congrFun hsym x) y
          simpa [Matrix.transpose_apply, M'] using h
    have hM'nz : ∃ a : Option V, M' a a = 1 := ⟨none, rfl⟩
    have hM'rank : M'.rank = M.rank + 1 := by
      let e' : Unit ⊕ V ≃ Option V :=
        { toFun := fun s => match s with | .inl () => none | .inr x => some x
          invFun := fun o => match o with | none => .inl () | some x => .inr x
          left_inv := fun s => by cases s with | inl a => cases a; rfl | inr _ => rfl
          right_inv := fun o => by cases o <;> rfl }
      have hblock : M'.submatrix e' e' = Matrix.fromBlocks (1 : Matrix Unit Unit (ZMod 2)) 0 0 M := by
        ext a b
        cases a with
        | inl a => cases a; cases b with | inl b => cases b; rfl | inr b => rfl
        | inr a => cases b with | inl b => cases b; rfl | inr b => rfl
      rw [← Matrix.rank_submatrix M' e' e', hblock, rank_fromBlocks_zero, Matrix.rank_one,
        Fintype.card_unique, add_comm]
    obtain ⟨X', hX'⟩ := exists_gram_of_isSymm_nonzero_diag M' hM'sym hM'nz
    refine ⟨fun x i => X' (some x) (Fin.cast hM'rank.symm i), ?_⟩
    intro x y
    have hxy := hX' (some x) (some y)
    change M x y = zmodDot (X' (some x)) (X' (some y)) at hxy
    rw [hxy]
    unfold zmodDot
    exact (Fintype.sum_equiv (Fin.castOrderIso hM'rank.symm).toEquiv _ _ (fun _ => rfl)).symm

/-- Converting a `ZMod 2` Gram factorization into `HasInvLe`. -/
theorem hasInvLe_of_decyclingMatrix_gram {V : Type u} {T : Tournament V}
    {M : Matrix V V (ZMod 2)} (hM : IsDecyclingMatrix T M) {r : ℕ}
    (X : V → Fin r → ZMod 2) (hX : ∀ u v, M u v = zmodDot (X u) (X v)) :
    HasInvLe T r := by
  rw [hasInvLe_iff_labels]
  let lab : V → Vec r := fun u i => decide (X u i = 1)
  have hdot : ∀ u v, boolToZMod2 (gf2Dot (lab u) (lab v)) = M u v := by
    intro u v
    rw [boolToZMod2_gf2Dot, hX u v]
    unfold zmodDot
    refine Finset.sum_congr rfl fun i _ => ?_
    have hb : ∀ z : ZMod 2, boolToZMod2 (decide (z = 1)) = z := fun z => by
      fin_cases z <;> rfl
    dsimp only [lab]
    rw [hb, hb]
  obtain ⟨hsym, htr⟩ := hM
  refine ⟨lab, ?_⟩
  intro a b c hab hbc
  have hedge : ∀ u v, (invertByLabels T lab).edge u v ↔ (invertByMatrix T M hsym).edge u v := by
    intro u v
    simp only [invertByLabels, invertByMatrix, ← hdot u v]
    cases gf2Dot (lab u) (lab v) <;> simp [boolToZMod2]
  exact (hedge a c).2 (htr a b c ((hedge a b).1 hab) ((hedge b c).1 hbc))

/-- Any decycling matrix with a nonzero diagonal gives `HasInvLe T M.rank` (Lempel). -/
theorem hasInvLe_of_decyclingMatrix_nonzero_diag {V : Type u} [Fintype V] [DecidableEq V]
    {T : Tournament V} {M : Matrix V V (ZMod 2)} (hM : IsDecyclingMatrix T M)
    (hnz : ∃ u : V, M u u = 1) : HasInvLe T M.rank := by
  obtain ⟨X, hX⟩ := exists_gram_of_isSymm_nonzero_diag M hM.isSymm hnz
  exact hasInvLe_of_decyclingMatrix_gram hM X hX

/-- Any decycling matrix gives `HasInvLe T (M.rank + 1)` (Lempel). -/
theorem hasInvLe_of_decyclingMatrix_succ {V : Type u} [Fintype V] [DecidableEq V]
    {T : Tournament V} {M : Matrix V V (ZMod 2)} (hM : IsDecyclingMatrix T M) :
    HasInvLe T (M.rank + 1) := by
  obtain ⟨X, hX⟩ := exists_gram_succ_of_isSymm M hM.isSymm
  exact hasInvLe_of_decyclingMatrix_gram hM X hX

/-- Unconditional sandwich upper bound: `invNum T ≤ tmr T + 1`. -/
theorem invNum_le_tmr_add_one {V : Type u} [Fintype V] (T : Tournament V) :
    invNum T ≤ tmr T + 1 := by
  classical
  obtain ⟨M, hM, hr⟩ := tmr_spec T
  have hinv := (hasInvLe_of_decyclingMatrix_succ hM).mono (Nat.add_le_add_right hr 1)
  exact (invNum_le_iff T (tmr T + 1)).2 hinv

/-- If `T` cannot be decycled by an odd number `2*r + 1` of inversions, then `tmr T ≥ 2*r + 2`
(since a decycling matrix of odd rank `2*r + 1` cannot be alternating, so it would factor by
Lempel's theorem). -/
theorem two_mul_add_two_le_tmr_of_not_hasInvLe_odd {V : Type u} [Fintype V]
    {T : Tournament V} {r : ℕ} (h : ¬ HasInvLe T (2 * r + 1)) :
    2 * r + 2 ≤ tmr T := by
  classical
  by_contra hlt
  push Not at hlt
  have hle : tmr T ≤ 2 * r + 1 := by omega
  by_cases hlt' : tmr T ≤ 2 * r
  · have hinv : invNum T ≤ 2 * r + 1 := (invNum_le_tmr_add_one T).trans (by omega)
    exact h ((invNum_le_iff T _).1 hinv)
  · have heq : tmr T = 2 * r + 1 := by omega
    obtain ⟨M, hM, hMr⟩ := tmr_spec T
    have hMr_eq : M.rank = 2 * r + 1 := le_antisymm (hMr.trans (le_of_eq heq)) (heq ▸ tmr_le_of_decyclingMatrix hM)
    have hnz : ∃ u : V, M u u = 1 := by
      by_contra hall
      push Not at hall
      have hdiag : ∀ u : V, M u u = 0 := fun u => by
        rcases zmod2_cases (M u u) with h0 | h1
        · exact h0
        · exact absurd h1 (hall u)
      have hev := even_rank_of_isSymm_zero_diag M hM.isSymm hdiag
      rw [hMr_eq] at hev
      rcases hev with ⟨m, hm⟩
      omega
    have hinv := hasInvLe_of_decyclingMatrix_nonzero_diag hM hnz
    rw [hMr_eq] at hinv
    exact h hinv

/-- **Property Z implies `tmr T + 1 ≤ invNum T` for every non-transitive tournament (`1 ≤ tmr T`):**
a decycling family of `t = tmr T ≥ 1` sets gives a Gram matrix `X * Xᵀ` of rank `t`, so `X` has
full column rank `t` and trivial kernel; hence `X *ᵥ 1 ≠ 0`, so some row of `X` has odd weight
and `X * Xᵀ` has a `1` on its diagonal, contradicting Property Z. -/
theorem propertyZ_imp_tmr_add_one_le_invNum {V : Type u} [Fintype V] {T : Tournament V}
    (hZ : PropertyZ T) (ht : 1 ≤ tmr T) : tmr T + 1 ≤ invNum T := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra hlt
  push Not at hlt
  have hinv : HasInvLe T (tmr T) := (invNum_le_iff T (tmr T)).1 (by omega)
  rw [hasInvLe_iff_labels] at hinv
  obtain ⟨y, hy⟩ := hinv
  let t := tmr T
  let X : Matrix V (Fin t) (ZMod 2) := Matrix.of fun u i => boolToZMod2 (y u i)
  let M : Matrix V V (ZMod 2) := X * Xᵀ
  have hM_apply : ∀ u v, M u v = boolToZMod2 (gf2Dot (y u) (y v)) := by
    intro u v
    rw [boolToZMod2_gf2Dot]
    rfl
  have hsym : M.IsSymm := by
    ext u v
    simp only [Matrix.transpose_apply, hM_apply, gf2Dot_comm]
  have hdec : IsDecyclingMatrix T M := by
    refine ⟨hsym, ?_⟩
    intro a b c hab hbc
    have hedge : ∀ u v, (invertByMatrix T M hsym).edge u v ↔ (invertByLabels T y).edge u v := by
      intro u v
      simp only [invertByMatrix, invertByLabels, hM_apply]
      cases gf2Dot (y u) (y v) <;> simp [boolToZMod2]
    exact (hedge a c).2 (hy a b c ((hedge a b).1 hab) ((hedge b c).1 hbc))
  have hMr_le : M.rank ≤ t :=
    (Matrix.rank_mul_le_left X Xᵀ).trans ((Matrix.rank_le_card_width X).trans (Fintype.card_fin t).le)
  have hMr_eq : M.rank = t := le_antisymm hMr_le (tmr_le_of_decyclingMatrix hdec)
  have hXle : M.rank ≤ X.rank := Matrix.rank_mul_le_left X Xᵀ
  have hXub : X.rank ≤ t := (Matrix.rank_le_card_width X).trans (Fintype.card_fin t).le
  have hXr_eq : X.rank = t := by omega
  have hdiag0 : ∀ v : V, M v v = 0 := hZ M hdec hMr_eq
  -- Every row of X has even weight: X *ᵥ 1 = 0!
  have hXone : X.mulVecLin (fun _ : Fin t => (1 : ZMod 2)) = 0 := by
    ext v
    have hv := hdiag0 v
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, X, Matrix.of_apply] at hv
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, X, Matrix.of_apply,
      Pi.zero_apply, mul_one]
    convert hv using 1
    refine Finset.sum_congr rfl fun i _ => (zmod2_mul_self _).symm
  -- Rank-nullity on X.mulVecLin gives ker = ⊥, contradicting 1 ∈ ker (since t ≥ 1)!
  have hker0 : Module.finrank (ZMod 2) (LinearMap.ker X.mulVecLin) = 0 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    change X.rank + Module.finrank (ZMod 2) (LinearMap.ker X.mulVecLin) = t at hrn
    omega
  have hker_bot : LinearMap.ker X.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.1 hker0
  have hone_mem : (fun _ : Fin t => (1 : ZMod 2)) ∈ LinearMap.ker X.mulVecLin := by
    rw [LinearMap.mem_ker]
    exact hXone
  rw [hker_bot, Submodule.mem_bot] at hone_mem
  have h01 : (1 : ZMod 2) = 0 := congrFun hone_mem ⟨0, by omega⟩
  exact one_ne_zero h01

theorem propertyZ_imp_invNum_eq {V : Type u} [Fintype V] {T : Tournament V}
    (hZ : PropertyZ T) (ht : 1 ≤ tmr T) : invNum T = tmr T + 1 :=
  le_antisymm (invNum_le_tmr_add_one T) (propertyZ_imp_tmr_add_one_le_invNum hZ ht)

/-! ## 5. Behague–Gaudart-Wifling Projection Lemma 1 & `R22-2` Lemma 2 -/

/-- Block-diagonal sum of decycling matrices for `T₁` and `T₂` is a decycling matrix of `join T₁ T₂`. -/
theorem isDecyclingMatrix_fromBlocks_join {V₁ : Type u} {V₂ : Type v}
    {T₁ : Tournament V₁} {T₂ : Tournament V₂}
    {M₁ : Matrix V₁ V₁ (ZMod 2)} {M₂ : Matrix V₂ V₂ (ZMod 2)}
    (h₁ : IsDecyclingMatrix T₁ M₁) (h₂ : IsDecyclingMatrix T₂ M₂) :
    IsDecyclingMatrix (join T₁ T₂) (Matrix.fromBlocks M₁ 0 0 M₂) := by
  obtain ⟨hsym₁, htr₁⟩ := h₁
  obtain ⟨hsym₂, htr₂⟩ := h₂
  have hsym : (Matrix.fromBlocks M₁ 0 0 M₂).IsSymm := by
    ext a b
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have h := congrFun (congrFun hsym₁ a) b
        simpa [Matrix.transpose_apply] using h
      | inr b => simp [Matrix.transpose_apply]
    | inr a =>
      cases b with
      | inl b => simp [Matrix.transpose_apply]
      | inr b =>
        have h := congrFun (congrFun hsym₂ a) b
        simpa [Matrix.transpose_apply] using h
  refine ⟨hsym, ?_⟩
  intro x y z hxy hyz
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      cases z with
      | inl c =>
        have h1 : (invertByMatrix T₁ M₁ hsym₁).edge a b := by
          by_cases hm : M₁ a b = 1 <;> simp [invertByMatrix, join, hm] at hxy ⊢ <;> exact hxy
        have h2 : (invertByMatrix T₁ M₁ hsym₁).edge b c := by
          by_cases hm : M₁ b c = 1 <;> simp [invertByMatrix, join, hm] at hyz ⊢ <;> exact hyz
        have h3 := htr₁ a b c h1 h2
        by_cases hm : M₁ a c = 1 <;> simp [invertByMatrix, join, hm] at h3 ⊢ <;> exact h3
      | inr c =>
        simp [invertByMatrix, join]
    | inr b =>
      cases z with
      | inl c =>
        simp [invertByMatrix, join] at hyz
      | inr c =>
        simp [invertByMatrix, join]
  | inr a =>
    cases y with
    | inl b =>
      simp [invertByMatrix, join] at hxy
    | inr b =>
      cases z with
      | inl c =>
        simp [invertByMatrix, join] at hyz
      | inr c =>
        have h1 : (invertByMatrix T₂ M₂ hsym₂).edge a b := by
          by_cases hm : M₂ a b = 1 <;> simp [invertByMatrix, join, hm] at hxy ⊢ <;> exact hxy
        have h2 : (invertByMatrix T₂ M₂ hsym₂).edge b c := by
          by_cases hm : M₂ b c = 1 <;> simp [invertByMatrix, join, hm] at hyz ⊢ <;> exact hyz
        have h3 := htr₂ a b c h1 h2
        by_cases hm : M₂ a c = 1 <;> simp [invertByMatrix, join, hm] at h3 ⊢ <;> exact h3

theorem hasTmrLe_join {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    {T₁ : Tournament V₁} {T₂ : Tournament V₂} {r₁ r₂ : ℕ}
    (h₁ : HasTmrLe T₁ r₁) (h₂ : HasTmrLe T₂ r₂) :
    HasTmrLe (join T₁ T₂) (r₁ + r₂) := by
  obtain ⟨M₁, hM₁, hr₁⟩ := h₁
  obtain ⟨M₂, hM₂, hr₂⟩ := h₂
  refine ⟨Matrix.fromBlocks M₁ 0 0 M₂, isDecyclingMatrix_fromBlocks_join hM₁ hM₂, ?_⟩
  rw [rank_fromBlocks_zero]
  exact Nat.add_le_add hr₁ hr₂

theorem tmr_join_le {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    (T₁ : Tournament V₁) (T₂ : Tournament V₂) :
    tmr (join T₁ T₂) ≤ tmr T₁ + tmr T₂ :=
  (tmr_le_iff _ _).2 (hasTmrLe_join (tmr_spec T₁) (tmr_spec T₂))

/-- **`1×1` Schur Complement Projection Lemma:** If `M` is a decycling matrix of `join O P` and
`M (inl u) (inl u) = 1`, then the `P`-block of `schur1 M (inl u)` is a decycling matrix of `P`
of rank at most `M.rank - 1`. -/
theorem decyclingMatrix_schur1_join {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    {O : Tournament V₁} {P : Tournament V₂}
    {M : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) (ZMod 2)} (hM : IsDecyclingMatrix (join O P) M)
    {u : V₁} (hu : M (.inl u) (.inl u) = 1) :
    let B' := (schur1 M (.inl u)).submatrix Sum.inr Sum.inr
    IsDecyclingMatrix P B' ∧ B'.rank + 1 ≤ M.rank := by
  classical
  obtain ⟨hsym, htr⟩ := hM
  let L := invertByMatrix (join O P) M hsym
  have hsym_eq : ∀ a b, M a b = M b a := fun a b => by
    have h1 := congrFun (congrFun hsym b) a; simpa [Matrix.transpose_apply] using h1
  let B' := (schur1 M (.inl u)).submatrix Sum.inr Sum.inr
  have hB'sym : B'.IsSymm := by
    ext p q
    have h1 := congrFun (congrFun (schur1_isSymm hsym (.inl u)) (.inr p)) (.inr q)
    simpa [Matrix.transpose_apply, Matrix.submatrix_apply, B'] using h1
  -- Classify p ∈ V₂ by whether p lies before u in L (M (inr p) (inl u) = 1) or after u (= 0).
  have hMp_iff : ∀ p : V₂, M (.inr p) (.inl u) = 1 ↔ L.edge (.inr p) (.inl u) := by
    intro p
    simp only [L, invertByMatrix, join]
    split_ifs with h
    · simp [h]
    · simp [h]
  have hMp_zero : ∀ p : V₂, M (.inr p) (.inl u) = 0 ↔ L.edge (.inl u) (.inr p) := by
    intro p
    have hne : (Sum.inl u : V₁ ⊕ V₂) ≠ .inr p := by simp
    have htot := L.not_edge_iff hne.symm
    rw [← hMp_iff p] at htot
    rcases zmod2_cases (M (.inr p) (.inl u)) with h0 | h1
    · simp [h0] at htot ⊢; exact htot
    · simp [h1] at htot ⊢; exact htot
  -- In invertByMatrix P B', block 0 (before u) is reversed, block 1 (after u) is kept, 0 < 1.
  have hB'_edge : ∀ p q : V₂, (invertByMatrix P B' hB'sym).edge p q ↔
      (M (.inr p) (.inl u) = 1 ∧ M (.inr q) (.inl u) = 0) ∨
      (M (.inr p) (.inl u) = 1 ∧ M (.inr q) (.inl u) = 1 ∧ L.edge (.inr q) (.inr p)) ∨
      (M (.inr p) (.inl u) = 0 ∧ M (.inr q) (.inl u) = 0 ∧ L.edge (.inr p) (.inr q)) := by
    intro p q
    have hB'pq : B' p q = M (.inr p) (.inr q) + M (.inr p) (.inl u) * M (.inr q) (.inl u) := by
      simp only [B', Matrix.submatrix_apply, schur1, Matrix.of_apply, hsym_eq (.inl u) (.inr q)]
    have hLpq : L.edge (.inr p) (.inr q) ↔
        if M (.inr p) (.inr q) = 1 then P.edge q p else P.edge p q := Iff.rfl
    have hLqp : L.edge (.inr q) (.inr p) ↔
        if M (.inr p) (.inr q) = 1 then P.edge p q else P.edge q p := by
      simp only [L, invertByMatrix, join, hsym_eq (.inr q) (.inr p)]
    rcases zmod2_cases (M (.inr p) (.inl u)) with hp | hp <;>
      rcases zmod2_cases (M (.inr q) (.inl u)) with hq | hq
    · -- both 0: B' p q = M p q
      have hEq : B' p q = M (.inr p) (.inr q) := by rw [hB'pq, hp, hq]; ring
      simp only [invertByMatrix, hEq, hp, hq, hLpq, zero_ne_one, false_and, and_false,
        false_or, true_and]
    · -- p=0 (after u), q=1 (before u): L.edge (inr q) (inr p) by transitivity!
      have hEq : B' p q = M (.inr p) (.inr q) := by rw [hB'pq, hp, hq]; ring
      have hLq_p : L.edge (.inr q) (.inr p) :=
        htr (.inr q) (.inl u) (.inr p) ((hMp_iff q).1 hq) ((hMp_zero p).1 hp)
      have hnotLp_q : ¬ L.edge (.inr p) (.inr q) := L.asymm _ _ hLq_p
      simp only [invertByMatrix, hEq, hp, hq, zero_ne_one, one_ne_zero, false_and, and_false,
        or_self, iff_false]
      rwa [← hLpq]
    · -- p=1 (before u), q=0 (after u): L.edge (inr p) (inr q) by transitivity!
      have hEq : B' p q = M (.inr p) (.inr q) := by rw [hB'pq, hp, hq]; ring
      have hLp_q : L.edge (.inr p) (.inr q) :=
        htr (.inr p) (.inl u) (.inr q) ((hMp_iff p).1 hp) ((hMp_zero q).1 hq)
      simp only [invertByMatrix, hEq, hp, hq, and_self, true_or, iff_true]
      rwa [← hLpq]
    · -- both 1: B' p q = M p q + 1 (flipped!)
      have hEq : B' p q = M (.inr p) (.inr q) + 1 := by rw [hB'pq, hp, hq]; ring
      simp only [invertByMatrix, hEq, hp, hq, one_ne_zero, and_false, false_or, true_and,
        hLqp]
      rcases zmod2_cases (M (.inr p) (.inr q)) with hm | hm <;> simp [hm]
  have htr' : IsTransitive (invertByMatrix P B' hB'sym) := by
    intro p q r hpq hqr
    rw [hB'_edge] at hpq hqr ⊢
    rcases hpq with ⟨hp1, hq0⟩ | ⟨hp1, hq1, hLqp⟩ | ⟨hp0, hq0, hLpq⟩
    · rcases hqr with ⟨hq1, _⟩ | ⟨hq1, _, _⟩ | ⟨_, hr0, _⟩
      · rw [hq0] at hq1; exact absurd hq1 (by decide)
      · rw [hq0] at hq1; exact absurd hq1 (by decide)
      · exact Or.inl ⟨hp1, hr0⟩
    · rcases hqr with ⟨_, hr0⟩ | ⟨_, hr1, hLrq⟩ | ⟨hq0, _, _⟩
      · exact Or.inl ⟨hp1, hr0⟩
      · exact Or.inr (Or.inl ⟨hp1, hr1, htr _ _ _ hLrq hLqp⟩)
      · rw [hq1] at hq0; exact absurd hq0 (by decide)
    · rcases hqr with ⟨hq1, _⟩ | ⟨hq1, _, _⟩ | ⟨_, hr0, hLqr⟩
      · rw [hq0] at hq1; exact absurd hq1 (by decide)
      · rw [hq0] at hq1; exact absurd hq1 (by decide)
      · exact Or.inr (Or.inr ⟨hp0, hr0, htr _ _ _ hLpq hLqr⟩)
  refine ⟨⟨hB'sym, htr'⟩, ?_⟩
  have h1 := rank_eq_rank_schur1_add_one hsym hu
  have h2 : ((schur1 M (.inl u)).submatrix Sum.inr Sum.inr).rank ≤ (schur1 M (.inl u)).rank :=
    Matrix.rank_submatrix_le _ _ _
  omega

private def schur2Delta (a b c : ZMod 2) (cp cq : Fin 3) : ZMod 2 :=
  let xp : ZMod 2 := if cp = 0 then 1 else 0
  let yp : ZMod 2 := if cp = 2 then 0 else 1
  let xq : ZMod 2 := if cq = 0 then 1 else 0
  let yq : ZMod 2 := if cq = 2 then 0 else 1
  c * xp * xq + b * xp * yq + b * yp * xq + a * yp * yq

private def schur2Key (a b c : ZMod 2) (cp : Fin 3) : Fin 3 :=
  if a = 1 ∧ b = 1 ∧ c = 0 then cp
  else match cp with
    | 0 => 1
    | 1 => 0
    | 2 => 2

private def schur2Rev (a b c : ZMod 2) (cp : Fin 3) : Bool :=
  if a = 0 ∧ b = 1 ∧ c = 0 then false
  else if a = 1 ∧ b = 0 ∧ c = 1 then decide (cp = 1)
  else if a = 1 ∧ b = 1 ∧ c = 0 then decide (cp = 0 ∨ cp = 1)
  else decide (cp = 0)

private lemma schur2Delta_diag :
    ∀ (a b c : ZMod 2) (cp : Fin 3), a * c + b * b = 1 →
      schur2Delta a b c cp cp = if schur2Rev a b c cp then 1 else 0 := by
  decide +kernel

private lemma schur2Delta_lt :
    ∀ (a b c : ZMod 2) (cp cq : Fin 3), a * c + b * b = 1 → cp < cq →
      (schur2Delta a b c cp cq = 0 ↔ schur2Key a b c cp < schur2Key a b c cq) := by
  decide +kernel

private lemma schur2Delta_gt :
    ∀ (a b c : ZMod 2) (cp cq : Fin 3), a * c + b * b = 1 → cq < cp →
      (schur2Delta a b c cp cq = 1 ↔ schur2Key a b c cp < schur2Key a b c cq) := by
  decide +kernel

private lemma schur2Key_inj :
    ∀ (a b c : ZMod 2) (cp cq : Fin 3), schur2Key a b c cp = schur2Key a b c cq → cp = cq := by
  decide +kernel

/-- **Behague–Gaudart-Wifling Projection Lemma 1 (Lemma 3.2 of arXiv:2509.10232):**
If `M` is a decycling matrix of `join O P` and `u ≠ w : V₁` has nonsingular `2×2` principal
submatrix `M[{inl u, inl w}]`, then the `P`-block `B'` of `schur2 M (inl u) (inl w)` is a
decycling matrix of `P` with `B'.rank + 2 ≤ M.rank`. -/
theorem decyclingMatrix_schur2_join {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    {O : Tournament V₁} {P : Tournament V₂}
    {M : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) (ZMod 2)} (hM : IsDecyclingMatrix (join O P) M)
    {u w : V₁} (hne : u ≠ w)
    (hdet : M (.inl u) (.inl u) * M (.inl w) (.inl w) +
      M (.inl u) (.inl w) * M (.inl w) (.inl u) = 1) :
    let B' := (schur2 M (.inl u) (.inl w)).submatrix Sum.inr Sum.inr
    IsDecyclingMatrix P B' ∧ B'.rank + 2 ≤ M.rank := by
  classical
  -- First prove the helper when L.edge (inl u) (inl w), then symmetrize!
  have hordered : ∀ (u w : V₁),
      M (.inl u) (.inl u) * M (.inl w) (.inl w) +
        M (.inl u) (.inl w) * M (.inl w) (.inl u) = 1 →
      (invertByMatrix (join O P) M hM.1).edge (.inl u) (.inl w) →
      IsDecyclingMatrix P ((schur2 M (.inl u) (.inl w)).submatrix Sum.inr Sum.inr) := by
    intro u w hdet_uw hLuw
    obtain ⟨hsym, htr⟩ := hM
    let L := invertByMatrix (join O P) M hsym
    have hsym_eq : ∀ a b, M a b = M b a := fun a b => by
      have h1 := congrFun (congrFun hsym b) a; simpa [Matrix.transpose_apply] using h1
    let B' := (schur2 M (.inl u) (.inl w)).submatrix Sum.inr Sum.inr
    have hB'sym : B'.IsSymm := by
      ext p q
      have h1 := congrFun (congrFun (schur2_isSymm hsym (.inl u) (.inl w)) (.inr p)) (.inr q)
      simpa [Matrix.transpose_apply, Matrix.submatrix_apply, B'] using h1
    have hM_iff : ∀ (v : V₁) (p : V₂), M (.inr p) (.inl v) = 1 ↔ L.edge (.inr p) (.inl v) := by
      intro v p
      simp only [L, invertByMatrix, join]
      split_ifs with h <;> simp [h]
    have hM_zero : ∀ (v : V₁) (p : V₂), M (.inr p) (.inl v) = 0 ↔ L.edge (.inl v) (.inr p) := by
      intro v p
      have hne' : (Sum.inl v : V₁ ⊕ V₂) ≠ .inr p := by simp
      have htot := L.not_edge_iff hne'.symm
      rw [← hM_iff v p] at htot
      rcases zmod2_cases (M (.inr p) (.inl v)) with h0 | h1
      · simp [h0] at htot ⊢; exact htot
      · simp [h1] at htot ⊢; exact htot
    have hno10 : ∀ p : V₂, ¬ (M (.inr p) (.inl u) = 1 ∧ M (.inr p) (.inl w) = 0) := by
      rintro p ⟨hpu, hpw⟩
      have h1 : L.edge (.inr p) (.inl u) := (hM_iff u p).1 hpu
      have h2 : L.edge (.inl w) (.inr p) := (hM_zero w p).1 hpw
      exact L.irrefl (.inr p) (htr _ _ _ (htr _ _ _ h1 hLuw) h2)
    let cls : V₂ → Fin 3 := fun p =>
      if M (.inr p) (.inl u) = 1 then 0
      else if M (.inr p) (.inl w) = 1 then 1
      else 2
    have hcls_vec : ∀ p : V₂,
        M (.inr p) (.inl u) = (if cls p = 0 then 1 else 0) ∧
        M (.inr p) (.inl w) = (if cls p = 2 then 0 else 1) := by
      intro p
      rcases zmod2_cases (M (.inr p) (.inl u)) with hu | hu <;>
        rcases zmod2_cases (M (.inr p) (.inl w)) with hw | hw
      · simp [cls, hu, hw]
      · simp [cls, hu, hw]
      · exact absurd ⟨hu, hw⟩ (hno10 p)
      · simp [cls, hu, hw]
    have hcls_L : ∀ p q : V₂, cls p < cls q → L.edge (.inr p) (.inr q) := by
      intro p q hlt
      have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x => by fin_cases x <;> simp
      have hpv := hcls_vec p
      have hqv := hcls_vec q
      rcases hfin3 (cls p) with hp | hp | hp <;> rcases hfin3 (cls q) with hq | hq | hq
      all_goals try (rw [hp, hq] at hlt; exact absurd hlt (by decide))
      · rw [hp] at hpv; rw [hq] at hqv
        exact htr _ _ _ ((hM_iff u p).1 (by simpa using hpv.1)) ((hM_zero u q).1 (by simpa using hqv.1))
      · rw [hp] at hpv; rw [hq] at hqv
        exact htr _ _ _ ((hM_iff u p).1 (by simpa using hpv.1)) ((hM_zero u q).1 (by simpa using hqv.1))
      · rw [hp] at hpv; rw [hq] at hqv
        exact htr _ _ _ ((hM_iff w p).1 (by simpa using hpv.2)) ((hM_zero w q).1 (by simpa using hqv.2))
    let a := M (.inl u) (.inl u)
    let b := M (.inl u) (.inl w)
    let c := M (.inl w) (.inl w)
    have habc_det : a * c + b * b = 1 := by
      simpa [a, b, c, hsym_eq (.inl w) (.inl u)] using hdet_uw
    let key : V₂ → Fin 3 := fun p => schur2Key a b c (cls p)
    let rev : V₂ → Bool := fun p => schur2Rev a b c (cls p)
    have hB'_lex : ∀ p q : V₂, (invertByMatrix P B' hB'sym).edge p q ↔
        key p < key q ∨
        (key p = key q ∧ if rev p then L.edge (.inr q) (.inr p) else L.edge (.inr p) (.inr q)) := by
      intro p q
      have hB'pq : B' p q = M (.inr p) (.inr q) + schur2Delta a b c (cls p) (cls q) := by
        simp only [B', Matrix.submatrix_apply, schur2, Matrix.of_apply, a, b, c,
          hsym_eq (.inl u) (.inr q), hsym_eq (.inl w) (.inr q), schur2Delta,
          (hcls_vec p).1, (hcls_vec p).2, (hcls_vec q).1, (hcls_vec q).2]
      have hLpq : L.edge (.inr p) (.inr q) ↔
          if M (.inr p) (.inr q) = 1 then P.edge q p else P.edge p q := Iff.rfl
      have hLqp : L.edge (.inr q) (.inr p) ↔
          if M (.inr p) (.inr q) = 1 then P.edge p q else P.edge q p := by
        simp only [L, invertByMatrix, join, hsym_eq (.inr q) (.inr p)]
      have hB'_same : schur2Delta a b c (cls p) (cls q) = 0 →
          ((invertByMatrix P B' hB'sym).edge p q ↔ L.edge (.inr p) (.inr q)) := by
        intro h0
        have hEq : B' p q = M (.inr p) (.inr q) := by rw [hB'pq, h0, add_zero]
        simp only [invertByMatrix, hEq, hLpq]
      have hB'_flip : schur2Delta a b c (cls p) (cls q) = 1 →
          ((invertByMatrix P B' hB'sym).edge p q ↔ L.edge (.inr q) (.inr p)) := by
        intro h1
        have hEq : B' p q = M (.inr p) (.inr q) + 1 := by rw [hB'pq, h1]
        simp only [invertByMatrix, hEq, hLqp]
        rcases zmod2_cases (M (.inr p) (.inr q)) with hm | hm <;> simp [hm]
      rcases lt_trichotomy (cls p) (cls q) with hlt | heq | hgt
      · -- cls p < cls q: L.edge (inr p) (inr q) holds!
        have hL1 : L.edge (.inr p) (.inr q) := hcls_L p q hlt
        have hL0 : ¬ L.edge (.inr q) (.inr p) := L.asymm _ _ hL1
        have hkne : key p ≠ key q := fun hk => (ne_of_lt hlt) (schur2Key_inj a b c _ _ hk)
        have hiff := schur2Delta_lt a b c (cls p) (cls q) habc_det hlt
        rcases zmod2_cases (schur2Delta a b c (cls p) (cls q)) with h0 | h1
        · rw [hB'_same h0]
          have hklt : key p < key q := hiff.1 h0
          simp [hL1, hklt]
        · rw [hB'_flip h1]
          have hnotlt : ¬ key p < key q := fun hk => by
            have h0 := hiff.2 hk; rw [h1] at h0; exact absurd h0 (by decide)
          simp [hL0, hnotlt, hkne]
      · -- cls p = cls q: key p = key q
        have hkeq : key p = key q := by simp [key, heq]
        have hdiag := schur2Delta_diag a b c (cls p) habc_det
        cases hrv : rev p
        · have h0 : schur2Delta a b c (cls p) (cls p) = 0 := by simpa [rev, hrv] using hdiag
          rw [hB'_same (by rw [← heq]; exact h0)]
          simp [hkeq]
        · have h1 : schur2Delta a b c (cls p) (cls p) = 1 := by simpa [rev, hrv] using hdiag
          rw [hB'_flip (by rw [← heq]; exact h1)]
          simp [hkeq]
      · -- cls q < cls p: L.edge (inr q) (inr p) holds!
        have hL1 : L.edge (.inr q) (.inr p) := hcls_L q p hgt
        have hL0 : ¬ L.edge (.inr p) (.inr q) := L.asymm _ _ hL1
        have hkne : key p ≠ key q := fun hk => (ne_of_gt hgt) (schur2Key_inj a b c _ _ hk)
        have hiff := schur2Delta_gt a b c (cls p) (cls q) habc_det hgt
        rcases zmod2_cases (schur2Delta a b c (cls p) (cls q)) with h0 | h1
        · rw [hB'_same h0]
          have hnotlt : ¬ key p < key q := fun hk => by
            have h1 := hiff.2 hk; rw [h0] at h1; exact absurd h1 (by decide)
          simp [hL0, hnotlt, hkne]
        · rw [hB'_flip h1]
          have hklt : key p < key q := hiff.1 h1
          simp [hL1, hklt]
    have hkey_rev : ∀ p q : V₂, key p = key q → rev p = rev q := by
      intro p q hk
      have hcls_eq : cls p = cls q := schur2Key_inj a b c (cls p) (cls q) hk
      simp [rev, hcls_eq]
    refine ⟨hB'sym, ?_⟩
    intro p q r hpq hqr
    rw [hB'_lex] at hpq hqr ⊢
    rcases hpq with h1 | ⟨hk1, h1⟩
    · rcases hqr with h2 | ⟨hk2, _⟩
      · exact Or.inl (lt_trans h1 h2)
      · exact Or.inl (hk2 ▸ h1)
    · rcases hqr with h2 | ⟨hk2, h2⟩
      · exact Or.inl (hk1.symm ▸ h2)
      · refine Or.inr ⟨hk1.trans hk2, ?_⟩
        rw [← hkey_rev p q hk1] at h2
        cases hrev : rev p
        · simp only [hrev, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
          exact htr _ _ _ h1 h2
        · simp only [hrev, ↓reduceIte] at h1 h2 ⊢
          exact htr _ _ _ h2 h1
  -- Symmetrize between L.edge (inl u) (inl w) and L.edge (inl w) (inl u)
  have hdec : IsDecyclingMatrix P ((schur2 M (.inl u) (.inl w)).submatrix Sum.inr Sum.inr) := by
    have hne_sum : (Sum.inl u : V₁ ⊕ V₂) ≠ .inl w := fun h => hne (Sum.inl.inj h)
    rcases (invertByMatrix (join O P) M hM.1).total (.inl u) (.inl w) hne_sum with hLuw | hLwu
    · exact hordered u w hdet hLuw
    · have hdet_wu : M (.inl w) (.inl w) * M (.inl u) (.inl u) +
          M (.inl w) (.inl u) * M (.inl u) (.inl w) = 1 := by
        simpa [mul_comm] using hdet
      have hcomm : schur2 M (.inl u) (.inl w) = schur2 M (.inl w) (.inl u) := by
        ext x y
        have hwu : M (.inl w) (.inl u) = M (.inl u) (.inl w) := hM.apply_symm _ _
        simp only [schur2, Matrix.of_apply, hwu]
        ring
      rw [hcomm]
      exact hordered w u hdet_wu hLwu
  refine ⟨hdec, ?_⟩
  have hne_sum : (Sum.inl u : V₁ ⊕ V₂) ≠ .inl w := fun h => hne (Sum.inl.inj h)
  have h1 := rank_eq_rank_schur2_add_two hM.1 hne_sum hdet
  have h2 : ((schur2 M (.inl u) (.inl w)).submatrix Sum.inr Sum.inr).rank ≤
      (schur2 M (.inl u) (.inl w)).rank := Matrix.rank_submatrix_le _ _ _
  omega

/-- If `1 ≤ tmr O`, then `tmr P + 1 ≤ tmr (join O P)` (using `1×1` or `2×2` Schur complement). -/
theorem tmr_add_one_le_tmr_join_left {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    {O : Tournament V₁} {P : Tournament V₂} (hO : 1 ≤ tmr O) :
    tmr P + 1 ≤ tmr (join O P) := by
  classical
  obtain ⟨M, hM, hMr⟩ := tmr_spec (join O P)
  let A := M.submatrix Sum.inl Sum.inl
  have hAdec : IsDecyclingMatrix O A := hM.comap Sum.inl Sum.inl_injective
  have hAr : 1 ≤ A.rank := hO.trans (tmr_le_of_decyclingMatrix hAdec)
  by_cases hnz : ∃ u : V₁, M (.inl u) (.inl u) = 1
  · obtain ⟨u, hu⟩ := hnz
    obtain ⟨hB'dec, hB'r⟩ := decyclingMatrix_schur1_join hM hu
    have hP : tmr P ≤ ((schur1 M (.inl u)).submatrix Sum.inr Sum.inr).rank :=
      tmr_le_of_decyclingMatrix hB'dec
    omega
  · push Not at hnz
    have hAdiag : ∀ u : V₁, A u u = 0 := fun u => by
      rcases zmod2_cases (M (.inl u) (.inl u)) with h0 | h1
      · exact h0
      · exact absurd h1 (hnz u)
    have hA_ne0 : A ≠ 0 := by
      intro h0
      rw [h0, Matrix.rank_zero] at hAr
      omega
    have hex : ∃ u w : V₁, A u w ≠ 0 := by
      by_contra hall; push Not at hall
      exact hA_ne0 (by ext u w; exact hall u w)
    obtain ⟨u, w, huw⟩ := hex
    have hne : u ≠ w := fun h => by subst h; exact huw (hAdiag u)
    have h1 : A u w = 1 := by
      rcases zmod2_cases (A u w) with h0 | h1
      · exact absurd h0 huw
      · exact h1
    have hwu : A w u = 1 := by rw [← hAdec.apply_symm u w]; exact h1
    have hdet : M (.inl u) (.inl u) * M (.inl w) (.inl w) +
        M (.inl u) (.inl w) * M (.inl w) (.inl u) = 1 := by
      change A u u * A w w + A u w * A w u = 1
      rw [hAdiag u, hAdiag w, h1, hwu]; decide
    obtain ⟨hB'dec, hB'r⟩ := decyclingMatrix_schur2_join hM hne hdet
    have hP : tmr P ≤ ((schur2 M (.inl u) (.inl w)).submatrix Sum.inr Sum.inr).rank :=
      tmr_le_of_decyclingMatrix hB'dec
    omega

/-- Right-sided `1×1` / `2×2` Schur lower bound via converse: `1 ≤ tmr P → tmr O + 1 ≤ tmr (join O P)`. -/
theorem tmr_add_one_le_tmr_join_right {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    {O : Tournament V₁} {P : Tournament V₂} (hP : 1 ≤ tmr P) :
    tmr O + 1 ≤ tmr (join O P) := by
  have h1 : tmr O.converse + 1 ≤ tmr (join P.converse O.converse) :=
    tmr_add_one_le_tmr_join_left (by rwa [tmr_converse])
  rw [tmr_converse, ← tmr_iso (joinConverseIso O P), tmr_converse] at h1
  exact h1

/-- **Behague–Gaudart-Wifling Corollary 3.3 (left):** If `2 ≤ tmr O`, then `tmr P + 2 ≤ tmr (join O P)`. -/
theorem tmr_add_two_le_tmr_join_left {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    {O : Tournament V₁} {P : Tournament V₂} (hO : 2 ≤ tmr O) :
    tmr P + 2 ≤ tmr (join O P) := by
  classical
  obtain ⟨M, hM, hMr⟩ := tmr_spec (join O P)
  let A := M.submatrix Sum.inl Sum.inl
  have hAdec : IsDecyclingMatrix O A := hM.comap Sum.inl Sum.inl_injective
  have hAr : 2 ≤ A.rank := hO.trans (tmr_le_of_decyclingMatrix hAdec)
  obtain ⟨u, w, hne, hdet⟩ := exists_nonsingular_two_by_two_of_two_le_rank hAdec.isSymm hAr
  obtain ⟨hB'dec, hB'r⟩ := decyclingMatrix_schur2_join hM hne hdet
  have hP : tmr P ≤ ((schur2 M (.inl u) (.inl w)).submatrix Sum.inr Sum.inr).rank :=
    tmr_le_of_decyclingMatrix hB'dec
  omega

/-- **Behague–Gaudart-Wifling Corollary 3.3 (right):** If `2 ≤ tmr P`, then `tmr O + 2 ≤ tmr (join O P)`. -/
theorem tmr_add_two_le_tmr_join_right {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    {O : Tournament V₁} {P : Tournament V₂} (hP : 2 ≤ tmr P) :
    tmr O + 2 ≤ tmr (join O P) := by
  have h1 : tmr O.converse + 2 ≤ tmr (join P.converse O.converse) :=
    tmr_add_two_le_tmr_join_left (by rwa [tmr_converse])
  rw [tmr_converse, ← tmr_iso (joinConverseIso O P), tmr_converse] at h1
  exact h1

/-- **Symmetric Rank-Extension Zero-Diagonal Lemma:** If `S` is a symmetric `ZMod 2` matrix on
`V₁ ⊕ V₂` whose principal submatrix `S[V₂, V₂]` has the same rank as `S` and zero diagonal,
then the entire matrix `S` has zero diagonal. -/
theorem zero_diag_of_submatrix_rank_eq {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    {S : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) (ZMod 2)} (hsym : S.IsSymm)
    (hrank : (S.submatrix Sum.inr Sum.inr).rank = S.rank)
    (hdiag : ∀ p : V₂, S (.inr p) (.inr p) = 0) :
    ∀ x : V₁ ⊕ V₂, S x x = 0 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsym_eq : ∀ a b, S a b = S b a := fun a b => by
    have h1 := congrFun (congrFun hsym b) a; simpa [Matrix.transpose_apply] using h1
  -- Let C := S.submatrix id Sum.inr : Matrix (V₁ ⊕ V₂) V₂ (ZMod 2) (columns indexed by V₂).
  -- Then rank(S[V₂, V₂]) ≤ rank(C) ≤ rank(S) = rank(S[V₂, V₂]), so range(C.mulVecLin) = range(S.mulVecLin)!
  let C : Matrix (V₁ ⊕ V₂) V₂ (ZMod 2) := S.submatrix id Sum.inr
  have hle1 : (S.submatrix Sum.inr Sum.inr).rank ≤ C.rank := by
    have hsub : S.submatrix Sum.inr Sum.inr = C.submatrix Sum.inr id := rfl
    rw [hsub]
    exact Matrix.rank_submatrix_le C Sum.inr id
  have hle2 : C.rank ≤ S.rank := Matrix.rank_submatrix_le S id Sum.inr
  have hCr : C.rank = S.rank := le_antisymm hle2 (hrank ▸ hle1)
  have hrange_le : LinearMap.range C.mulVecLin ≤ LinearMap.range S.mulVecLin := by
    rintro y ⟨v, rfl⟩
    refine ⟨Sum.elim 0 v, ?_⟩
    ext a
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, C, Matrix.submatrix_apply, id_eq]
    rw [Fintype.sum_sum_type]
    simp
  have hrange_eq : LinearMap.range C.mulVecLin = LinearMap.range S.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hrange_le hCr
  -- Hence every column x of S is C *ᵥ lam for some lam : V₂ → ZMod 2!
  intro x
  have hcol_mem : S.col x ∈ LinearMap.range C.mulVecLin := by
    rw [hrange_eq]
    refine ⟨Pi.single x 1, ?_⟩
    ext a
    simp [Matrix.mulVec_single, Matrix.col_apply]
  obtain ⟨lam, hlam⟩ := hcol_mem
  have hS_col : ∀ y, S y x = ∑ p : V₂, S y (.inr p) * lam p := by
    intro y
    have hy := congrFun hlam y
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, C, Matrix.submatrix_apply,
      Matrix.col_apply] using hy.symm
  -- Compute S x x = ∑ p, ∑ q, lam p * lam q * S (inr p) (inr q) = 0 in ZMod 2!
  have hSxx : S x x = ∑ p : V₂, ∑ q : V₂, lam p * lam q * S (.inr p) (.inr q) := by
    calc S x x = ∑ p : V₂, S x (.inr p) * lam p := hS_col x
      _ = ∑ p : V₂, lam p * S (.inr p) x := by
          refine Finset.sum_congr rfl fun p _ => by rw [hsym_eq x (.inr p), mul_comm]
      _ = ∑ p : V₂, lam p * ∑ q : V₂, S (.inr p) (.inr q) * lam q := by
          refine Finset.sum_congr rfl fun p _ => by rw [hS_col (.inr p)]
      _ = ∑ p : V₂, ∑ q : V₂, lam p * lam q * S (.inr p) (.inr q) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
  rw [hSxx]
  -- Pair (p, q) with (q, p) in ZMod 2; diagonal terms vanish since hdiag p : S (inr p) (inr p) = 0!
  let f : V₂ → V₂ → ZMod 2 := fun p q => lam p * lam q * S (.inr p) (.inr q)
  have hf_sym : ∀ p q, f p q = f q p := fun p q => by
    simp only [f, hsym_eq (.inr p) (.inr q)]; ring
  have hf_diag : ∀ p, f p p = 0 := fun p => by simp [f, hdiag p]
  -- Standard ZMod 2 sum of symmetric zero-diagonal matrix vanishes:
  -- Induct on a Finset s : Finset V₂: ∑ p ∈ s, ∑ q ∈ s, f p q = 0!
  suffices hsum : ∀ s : Finset V₂, ∑ p ∈ s, ∑ q ∈ s, f p q = 0 from hsum Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, hf_diag a, zero_add]
    have h1 : ∑ p ∈ s, (f p a + ∑ q ∈ s, f p q) =
        (∑ p ∈ s, f p a) + ∑ p ∈ s, ∑ q ∈ s, f p q := Finset.sum_add_distrib
    rw [h1, ih, add_zero]
    have h2 : ∑ p ∈ s, f p a = ∑ q ∈ s, f a q :=
      Finset.sum_congr rfl fun p _ => hf_sym p a
    rw [h2, zmod2_add_self']

/-- **`R22-2` Lemma 2 (`lemma2_join`):**
If `tmr O = 2`, `StarProp O` (certificate `(*)`), and `PropertyZ P`, then:
1. `tmr (join O P) = tmr P + 2`,
2. `PropertyZ (join O P)`, and
3. `tmr P + 3 ≤ invNum (join O P)`. -/
theorem lemma2_join {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    {O : Tournament V₁} {P : Tournament V₂}
    (hO_tmr : tmr O = 2) (hO_star : StarProp O) (hP_Z : PropertyZ P) :
    tmr (join O P) = tmr P + 2 ∧
    PropertyZ (join O P) ∧
    tmr P + 3 ≤ invNum (join O P) := by
  classical
  have htmr_eq : tmr (join O P) = tmr P + 2 := by
    apply le_antisymm
    · have hle := tmr_join_le O P
      omega
    · exact tmr_add_two_le_tmr_join_left (by omega)
  have hZ_join : PropertyZ (join O P) := by
    intro M hM hMr
    have hMr_eq : M.rank = tmr P + 2 := hMr.trans htmr_eq
    let A := M.submatrix Sum.inl Sum.inl
    have hAdec : IsDecyclingMatrix O A := hM.comap Sum.inl Sum.inl_injective
    have hAr : 2 ≤ A.rank := by
      have h1 : tmr O ≤ A.rank := tmr_le_of_decyclingMatrix hAdec
      omega
    -- Step A: For EVERY nonsingular 2×2 pair (u, w) of A, the full Schur complement S = schur2 M (inl u) (inl w)
    -- satisfies S x x = 0 for EVERY x ∈ V₁ ⊕ V₂!
    have hS_diag0 : ∀ u w : V₁, u ≠ w →
        A u u * A w w + A u w * A w u = 1 →
        ∀ x : V₁ ⊕ V₂, M x x = A w w * M x (.inl u) + A u u * M x (.inl w) := by
      intro u w hne hdet x
      obtain ⟨hB'dec, hB'r⟩ := decyclingMatrix_schur2_join hM hne hdet
      let S := schur2 M (.inl u) (.inl w)
      have hne_sum : (Sum.inl u : V₁ ⊕ V₂) ≠ .inl w := fun h => hne (Sum.inl.inj h)
      have hSr_eq : S.rank = tmr P := by
        have h1 := rank_eq_rank_schur2_add_two hM.isSymm hne_sum hdet
        change M.rank = S.rank + 2 at h1
        omega
      let B' := S.submatrix Sum.inr Sum.inr
      have hB'r_le : B'.rank ≤ tmr P := by
        change ((schur2 M (.inl u) (.inl w)).submatrix Sum.inr Sum.inr).rank ≤ tmr P
        omega
      have hB'r_eq : B'.rank = tmr P :=
        le_antisymm hB'r_le (tmr_le_of_decyclingMatrix hB'dec)
      have hB'diag0 : ∀ p : V₂, S (.inr p) (.inr p) = 0 := fun p =>
        hP_Z B' hB'dec hB'r_eq p
      have hSxx : S x x = 0 :=
        zero_diag_of_submatrix_rank_eq (schur2_isSymm hM.isSymm (.inl u) (.inl w))
          (hB'r_eq.trans hSr_eq.symm) hB'diag0 x
      -- Unpack S x x = 0 in ZMod 2:
      -- M x x + (A w w * M x u * M u x + A u w * M x u * M w x + A u w * M x w * M u x + A u u * M x w * M w x) = 0
      -- Since M u x = M x u, M w x = M x w, a * a = a, and z + z = 0 in ZMod 2:
      -- M x x = A w w * M x u + A u u * M x w!
      have hsym_eq : ∀ p q, M p q = M q p := hM.apply_symm
      simp only [S, schur2, Matrix.of_apply, hsym_eq (.inl u) x, hsym_eq (.inl w) x] at hSxx
      change M x x + (A w w * M x (.inl u) * M x (.inl u) +
        A u w * M x (.inl u) * M x (.inl w) +
        A u w * M x (.inl w) * M x (.inl u) +
        A u u * M x (.inl w) * M x (.inl w)) = 0 at hSxx
      have hsimp : A w w * M x (.inl u) * M x (.inl u) +
          A u w * M x (.inl u) * M x (.inl w) +
          A u w * M x (.inl w) * M x (.inl u) +
          A u u * M x (.inl w) * M x (.inl w) =
          A w w * M x (.inl u) + A u u * M x (.inl w) := by
        rw [mul_assoc (A w w), zmod2_mul_self, mul_assoc (A u u), zmod2_mul_self]
        have hmid : A u w * M x (.inl u) * M x (.inl w) + A u w * M x (.inl w) * M x (.inl u) = 0 := by
          have heq : A u w * M x (.inl w) * M x (.inl u) = A u w * M x (.inl u) * M x (.inl w) := by ring
          rw [heq, zmod2_add_self']
        calc A w w * M x (.inl u) + A u w * M x (.inl u) * M x (.inl w) +
              A u w * M x (.inl w) * M x (.inl u) + A u u * M x (.inl w)
            = A w w * M x (.inl u) +
                (A u w * M x (.inl u) * M x (.inl w) + A u w * M x (.inl w) * M x (.inl u)) +
                A u u * M x (.inl w) := by ring
          _ = A w w * M x (.inl u) + A u u * M x (.inl w) := by rw [hmid, add_zero]
      rw [hsimp] at hSxx
      rcases zmod2_cases (M x x) with h1 | h1 <;>
        rcases zmod2_cases (A w w * M x (.inl u) + A u u * M x (.inl w)) with h2 | h2 <;>
        simp [h1, h2] at hSxx ⊢
    -- Step B: By StarProp O, A cannot have a nonzero diagonal!
    have hAdiag0 : ∀ v : V₁, A v v = 0 := by
      by_contra hex
      push Not at hex
      obtain ⟨v₀, hv₀⟩ := hex
      have hv₀1 : A v₀ v₀ = 1 := by
        rcases zmod2_cases (A v₀ v₀) with h0 | h1
        · exact absurd h0 hv₀
        · exact h1
      have hbad : IsBadDecyclingMatrix O A := by
        refine ⟨hAdec, ⟨v₀, hv₀1⟩, ?_⟩
        intro u w hne hdet
        exact ⟨A w w, A u u, fun v => hS_diag0 u w hne hdet (.inl v)⟩
      exact hO_star A hbad
    -- Step C: Pick ANY nonsingular pair (u, w) of A (exists since A.rank ≥ 2), plug A u u = A w w = 0!
    obtain ⟨u, w, hne, hdet⟩ := exists_nonsingular_two_by_two_of_two_le_rank hAdec.isSymm hAr
    intro x
    have hx := hS_diag0 u w hne hdet x
    rw [hAdiag0 w, hAdiag0 u] at hx
    simpa using hx
  refine ⟨htmr_eq, hZ_join, ?_⟩
  have hinv := propertyZ_imp_tmr_add_one_le_invNum hZ_join (by omega)
  omega

/-- **Unconditional Join Theorem for ANY `tmr = 2, inv ≥ 3` Left Factor:**
Combines `starProp_of_not_hasInvLe_two` and `lemma2_join` — no finite `(*)` search required! -/
theorem lemma2_join_of_not_hasInvLe_two {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    {O : Tournament V₁} {P : Tournament V₂}
    (hO_tmr : tmr O = 2) (hO_not2 : ¬ HasInvLe O 2) (hP_Z : PropertyZ P) :
    tmr (join O P) = tmr P + 2 ∧
    PropertyZ (join O P) ∧
    tmr P + 3 ≤ invNum (join O P) :=
  lemma2_join hO_tmr (starProp_of_not_hasInvLe_two hO_not2) hP_Z

end InversionCriticalM3

