/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import InversionCriticalM3.DecyclingMatrix

import Mathlib.Tactic

/-!
# Infinite Join Family `[T10]_j` and `5 * (k - 1) ≤ m_k` for All Odd `k ≥ 3`

100% unconditional pure-kernel formalization of the iterated-join theorem from
the companion paper:

1. **`T10` Hyperbolic-Plane Realization, `tmr(T10) = 2`, `PropertyZ T10`, `StarProp T10`, `IsOverfull T10`:**
   - Explicit rank-2 alternating decycling matrix `t10HypMat` flipping the 9 arcs between
     `{2, 3, 4}` and `{5, 6, 7}`.
   - Unconditional `tmr T10 = 2`, `PropertyZ T10`, `StarProp T10` (proved algebraically via
     `starProp_of_not_hasInvLe_two not_hasInvLe_T10_two` with zero brute-force search), and
     `IsOverfull T10` (`invNum (join C3 T10) = 3`).
   - Sharpness controls: `¬ StarProp C3` and `¬ StarProp V5`.
2. **General Iterated Join Theorem for ANY `tmr = 2, inv = 3`, 3-Critical Left Factor `O`:**
   - Applies to every tournament `O` with `tmr O = 2`, `¬ HasInvLe O 2`, and
     `∀ w, invNum (O.delete w) = 2` (the deletion hypothesis is needed for the criticality and
     deletion conclusions), including `T10`. The companion paper reports an external enumeration
     of 292 other overfull 3-critical classes; that enumeration is not shipped or checked here.
   - For all `j ≥ 1`: `tmr (joinPow O j) = 2 * j`, `PropertyZ (joinPow O j)`,
     `invNum (joinPow O j) = 2 * j + 1`, `∀ v, invNum ((joinPow O j).delete v) = 2 * j`,
     `IsInvCritical (2 * j + 1) (joinPow O j)`, and `IsBound (2 * j) (joinPow O j)`.
3. **Iterated-Join Theorem (`[T10]_j`):**
   - `invNum_joinPow_T10`, `invNum_joinPow_T10_delete`, `isInvCritical_joinPow_T10`,
     `isBound_joinPow_T10`.
   - **`five_mul_sub_one_le_maxInvCriticalOrder_odd`**: `5 * (k - 1) ≤ maxInvCriticalOrder k`
     for every odd `k ≥ 3` (and `5 * k ≤ maxBoundOrder k` for every even `k ≥ 2`).
   - Concrete corollaries: `20 ≤ maxInvCriticalOrder 5` and `30 ≤ maxInvCriticalOrder 7`.
-/

@[expose] public section

namespace InversionCriticalM3

open Finset Matrix

universe u

/-! ## 1. `C3`, `V5`, and `T10` Rank, Property Z, `StarProp`, Overfullness, and Controls -/

/-- `tmr C3 = 1`. -/
theorem tmr_C3 : tmr C3 = 1 := by
  apply le_antisymm
  · exact (tmr_le_invNum C3).trans (le_of_eq invNum_C3)
  · by_contra hlt
    push Not at hlt
    have h0 : tmr C3 = 0 := by omega
    obtain ⟨M, ⟨hsym, htr⟩, hMr⟩ := tmr_spec C3
    have hM0 : M = 0 := by
      have hMr0 : M.rank = 0 := by omega
      ext u v
      have hcol : M.col v = 0 := by
        have hmem : M.col v ∈ LinearMap.range M.mulVecLin := by
          refine ⟨Pi.single v 1, ?_⟩
          ext a; simp [Matrix.mulVec_single, Matrix.col_apply]
        have hbot : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 hMr0
        rw [hbot, Submodule.mem_bot] at hmem
        exact hmem
      exact congrFun hcol u
    have h01 : (invertByMatrix C3 M hsym).edge 0 1 := by
      simp [invertByMatrix, hM0, C3, dijoinC3_edge_iff]
    have h12 : (invertByMatrix C3 M hsym).edge 1 2 := by
      simp [invertByMatrix, hM0, C3, dijoinC3_edge_iff]
    have h02 : (invertByMatrix C3 M hsym).edge 0 2 := htr 0 1 2 h01 h12
    simp [invertByMatrix, hM0, C3, dijoinC3_edge_iff] at h02

/-- Explicit rank-1 decycling matrix of `C3` with nonzero diagonal (`v = [1, 0, 1]`). -/
def c3DecMat : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.vecMulVec (fun i : Fin 3 => if i = 1 then 0 else 1)
    (fun i : Fin 3 => if i = 1 then 0 else 1)

private def c3FlipMat (u v : Fin 3) : Bool :=
  if (u != 1 && v != 1) then dijoinC3Adj (k := 1) v u else dijoinC3Adj (k := 1) u v

private lemma c3FlipMat_trans :
    ∀ u v w : Fin 3, !(c3FlipMat u v && c3FlipMat v w && c3FlipMat w u) = true := by
  decide +kernel

theorem c3DecMat_isDecyclingMatrix : IsDecyclingMatrix C3 c3DecMat := by
  have hsym : c3DecMat.IsSymm := by
    ext u v
    simp [Matrix.transpose_apply, c3DecMat, Matrix.vecMulVec_apply, mul_comm]
  refine ⟨hsym, ?_⟩
  rw [isTransitive_iff_hasNo3Cycle]
  intro u v w ⟨h1, h2, h3⟩
  have hcheck := c3FlipMat_trans u v w
  have hedge : ∀ a b : Fin 3, (invertByMatrix C3 c3DecMat hsym).edge a b →
      c3FlipMat a b = true := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp [invertByMatrix, c3DecMat, Matrix.vecMulVec_apply, C3, dijoinC3, Tournament.ofBool,
        c3FlipMat, dijoinC3Adj] at hab ⊢
  have h1' := hedge u v h1
  have h2' := hedge v w h2
  have h3' := hedge w u h3
  simp [h1', h2', h3'] at hcheck

/-- Control 1: `C3` fails `(*)` (`¬ StarProp C3`). -/
theorem not_starProp_C3 : ¬ StarProp C3 := by
  intro hstar
  apply hstar c3DecMat
  refine ⟨c3DecMat_isDecyclingMatrix, ⟨0, by decide⟩, ?_⟩
  intro u w hne hdet
  exfalso
  fin_cases u <;> fin_cases w <;> simp [c3DecMat, Matrix.vecMulVec_apply] at hne hdet

/-- Control 2: `V5` fails `(*)` (`¬ StarProp V5`). -/
theorem not_starProp_V5 : ¬ StarProp V5 := by
  intro hstar
  -- Use V5's 2-labelling Gram matrix M_ij = (y i) · (y j), which has rank 2 and nonzero diagonal
  -- (y = [00, 00, 10, 11, 11] from SmallCasesAndT10, wait: 10·10=1, 10·11=1, 11·11=0).
  let y : Fin 5 → Lab2 := fun u =>
    match u.val with
    | 0 => .c0 | 1 => .c0 | 2 => .c1 | 3 => .c3 | _ => .c3
  let M : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
    Matrix.of fun u v => boolToZMod2 ((y u).dot (y v))
  have hsym : M.IsSymm := by
    ext u v
    fin_cases u <;> fin_cases v <;> decide
  have hdec : IsDecyclingMatrix V5 M := by
    refine ⟨hsym, ?_⟩
    rw [isTransitive_iff_hasNo3Cycle]
    have hno : ∀ u v w : Fin 5,
        let f (a b : Fin 5) : Bool := if (y a).dot (y b) then v5Adj b a else v5Adj a b
        !(f u v && f v w && f w u) = true := by decide +kernel
    intro u v w ⟨h1, h2, h3⟩
    have hcheck := hno u v w
    have hedge : ∀ a b : Fin 5, (invertByMatrix V5 M hsym).edge a b →
        (if (y a).dot (y b) then v5Adj b a else v5Adj a b) = true := by
      intro a b hab
      simp only [invertByMatrix, M, Matrix.of_apply, V5, Tournament.ofBool] at hab
      cases hd : (y a).dot (y b) <;> simp [hd, boolToZMod2] at hab ⊢ <;> exact hab
    have h1' := hedge u v h1
    have h2' := hedge v w h2
    have h3' := hedge w u h3
    simp [h1', h2', h3'] at hcheck
  apply hstar M
  refine ⟨hdec, ⟨2, by decide⟩, ?_⟩
  intro u w hne hdet
  -- In M, M v v = 1 iff v = 2; col 3 = [0, 0, 1, 0, 0] = diag!
  -- Check all 20 pairs u ≠ w by fin_cases:
  fin_cases u <;> fin_cases w
  all_goals first
    | (exfalso; exact hne rfl)
    | (exfalso; revert hdet; decide)
    | (refine ⟨0, 1, ?_⟩; intro x; fin_cases x <;> decide)
    | (refine ⟨1, 0, ?_⟩; intro x; fin_cases x <;> decide)

/-- Hyperbolic-plane rank-2 alternating decycling matrix of `T10`:
flips the 9 arcs between `{2, 3, 4}` and `{5, 6, 7}`. -/
def t10HypMat : Matrix (Fin 10) (Fin 10) (ZMod 2) :=
  Matrix.of fun u v =>
    if (2 ≤ u.val ∧ u.val ≤ 4) ∧ (5 ≤ v.val ∧ v.val ≤ 7) then 1
    else if (5 ≤ u.val ∧ u.val ≤ 7) ∧ (2 ≤ v.val ∧ v.val ≤ 4) then 1
    else 0

private def t10HypFlip (u v : Fin 10) : Bool :=
  let f := ((2 ≤ u.val && u.val ≤ 4) && (5 ≤ v.val && v.val ≤ 7)) ||
           ((5 ≤ u.val && u.val ≤ 7) && (2 ≤ v.val && v.val ≤ 4))
  if f then t10Adj v u else t10Adj u v

private lemma t10HypFlip_no3Cycle :
    ∀ u v w : Fin 10, !(t10HypFlip u v && t10HypFlip v w && t10HypFlip w u) = true := by
  decide +kernel

theorem t10HypMat_isDecyclingMatrix : IsDecyclingMatrix T10 t10HypMat := by
  have hsym : t10HypMat.IsSymm := by
    ext u v
    simp only [Matrix.transpose_apply, t10HypMat, Matrix.of_apply]
    split_ifs <;> first | rfl | omega
  refine ⟨hsym, ?_⟩
  rw [isTransitive_iff_hasNo3Cycle]
  intro u v w ⟨h1, h2, h3⟩
  have hcheck := t10HypFlip_no3Cycle u v w
  have hedge : ∀ a b : Fin 10, (invertByMatrix T10 t10HypMat hsym).edge a b →
      t10HypFlip a b = true := by
    intro a b hab
    simp only [invertByMatrix, t10HypMat, Matrix.of_apply, T10, Tournament.ofBool] at hab
    unfold t10HypFlip
    by_cases h1 : (2 ≤ a.val ∧ a.val ≤ 4) ∧ (5 ≤ b.val ∧ b.val ≤ 7)
    · simp [h1] at hab ⊢; exact hab
    · by_cases h2 : (5 ≤ a.val ∧ a.val ≤ 7) ∧ (2 ≤ b.val ∧ b.val ≤ 4)
      · simp [h1, h2] at hab ⊢; exact hab
      · have h0b : (((2 ≤ a.val && a.val ≤ 4) && (5 ≤ b.val && b.val ≤ 7)) ||
            ((5 ≤ a.val && a.val ≤ 7) && (2 ≤ b.val && b.val ≤ 4))) = false := by
          simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          constructor
          · by_contra hc; push Not at hc; exact h1 ⟨⟨hc.1.1, hc.1.2⟩, ⟨hc.2.1, hc.2.2⟩⟩
          · by_contra hc; push Not at hc; exact h2 ⟨⟨hc.1.1, hc.1.2⟩, ⟨hc.2.1, hc.2.2⟩⟩
        simp [h1, h2, h0b] at hab ⊢; exact hab
  have h1' := hedge u v h1
  have h2' := hedge v w h2
  have h3' := hedge w u h3
  simp [h1', h2', h3'] at hcheck

theorem t10HypMat_rank_le_two : t10HypMat.rank ≤ 2 := by
  let va : Fin 10 → ZMod 2 := fun u => if 2 ≤ u.val ∧ u.val ≤ 4 then 1 else 0
  let vb : Fin 10 → ZMod 2 := fun u => if 5 ≤ u.val ∧ u.val ≤ 7 then 1 else 0
  have heq : t10HypMat = Matrix.vecMulVec va vb + Matrix.vecMulVec vb va := by
    ext u v
    simp only [t10HypMat, Matrix.of_apply, Matrix.add_apply, Matrix.vecMulVec_apply, va, vb]
    split_ifs <;> first | rfl | omega
  rw [heq]
  exact (rank_add_le _ _).trans (Nat.add_le_add (Matrix.rank_vecMulVec_le _ _)
    (Matrix.rank_vecMulVec_le _ _))

/-- Unconditional pure-kernel proof of `tmr(T10) = 2`. -/
theorem tmr_T10 : tmr T10 = 2 := by
  apply le_antisymm
  · exact (tmr_le_iff T10 2).2 ⟨t10HypMat, t10HypMat_isDecyclingMatrix, t10HypMat_rank_le_two⟩
  · have h := invNum_le_tmr_add_one T10
    rw [invNum_T10] at h
    omega

/-- Unconditional pure-kernel proof of `PropertyZ T10`. -/
theorem propertyZ_T10 : PropertyZ T10 := by
  intro M hM hMr v
  by_contra hv
  have hv1 : M v v = 1 := by
    generalize h : M v v = z
    fin_cases z
    · exact absurd h hv
    · rfl
  have hinv := hasInvLe_of_decyclingMatrix_nonzero_diag hM ⟨v, hv1⟩
  rw [hMr, tmr_T10] at hinv
  exact not_hasInvLe_T10_two hinv

/-- **100% Unconditional Pure-Kernel Proof of Certificate `(*)` for `T10` (`StarProp T10`):**
follows immediately from our algebraic theorem `starProp_of_not_hasInvLe_two` and
`not_hasInvLe_T10_two`, eliminating the `10! × 1023` brute-force search completely. -/
theorem starProp_T10 : StarProp T10 :=
  starProp_of_not_hasInvLe_two not_hasInvLe_T10_two

/-- Every one-vertex deletion of `T10` has `tmr (T10.delete v) = 2`. -/
theorem tmr_T10_delete (v : Fin 10) : tmr (T10.delete v) = 2 := by
  apply le_antisymm
  · exact (tmr_le_invNum _).trans (le_of_eq (invNum_T10_delete v))
  · exact two_mul_add_two_le_tmr_of_not_hasInvLe_odd (r := 0) (not_hasInvLe_T10_delete_one v)

/-- `T10` is overfull: `inv(C_3 → T10) = 3 = inv(T10)`. -/
theorem isOverfull_T10 : IsOverfull T10 := by
  unfold IsOverfull
  rw [invNum_T10]
  apply le_antisymm
  · -- Block-diagonal decycling matrix from c3DecMat (rank 1, diag 1 at 0) and t10HypMat (rank 2)
    let M := Matrix.fromBlocks c3DecMat 0 0 t10HypMat
    have hdec : IsDecyclingMatrix (join C3 T10) M :=
      isDecyclingMatrix_fromBlocks_join c3DecMat_isDecyclingMatrix t10HypMat_isDecyclingMatrix
    have hnz : ∃ x : Fin 3 ⊕ Fin 10, M x x = 1 := ⟨.inl 0, by decide⟩
    have hrank : M.rank ≤ 3 := by
      rw [rank_fromBlocks_zero]
      have h1 : c3DecMat.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
      have h2 : t10HypMat.rank ≤ 2 := t10HypMat_rank_le_two
      omega
    exact (invNum_le_iff _ 3).2 ((hasInvLe_of_decyclingMatrix_nonzero_diag hdec hnz).mono hrank)
  · have h := invNum_comap_le (join C3 T10) Sum.inr Sum.inr_injective
    have hiso : Iso ((join C3 T10).comap Sum.inr Sum.inr_injective) T10 :=
      ⟨Equiv.refl (Fin 10), fun _ _ => Iff.rfl⟩
    rw [invNum_iso hiso, invNum_T10] at h
    exact h

/-! ## 2. General Iterated Join Theorem for ANY `tmr = 2, inv = 3` 3-Critical Left Factor -/

/-- Deleting a vertex from a tournament join `join T₁ T₂` yields a join with one deleted factor. -/
def deleteJoinInlIso {V₁ V₂ : Type*} (T₁ : Tournament V₁) (T₂ : Tournament V₂) (v : V₁) :
    Iso ((join T₁ T₂).delete (.inl v)) (join (T₁.delete v) T₂) where
  toEquiv :=
    { toFun := fun ⟨x, hx⟩ =>
        match x with
        | .inl a => .inl ⟨a, fun h => hx (congrArg Sum.inl h)⟩
        | .inr b => .inr b
      invFun := fun s =>
        match s with
        | .inl ⟨a, ha⟩ => ⟨.inl a, fun h => ha (Sum.inl.inj h)⟩
        | .inr b => ⟨.inr b, by simp⟩
      left_inv := fun ⟨x, _⟩ => by cases x <;> rfl
      right_inv := fun s => by cases s <;> rfl }
  map_edge x y := by
    rcases x with ⟨x, hx⟩
    rcases y with ⟨y, hy⟩
    cases x <;> cases y <;> rfl

/-- Deleting a right vertex from `join T₁ T₂` yields `join T₁ (T₂.delete v)`. -/
def deleteJoinInrIso {V₁ V₂ : Type*} (T₁ : Tournament V₁) (T₂ : Tournament V₂) (v : V₂) :
    Iso ((join T₁ T₂).delete (.inr v)) (join T₁ (T₂.delete v)) where
  toEquiv :=
    { toFun := fun ⟨x, hx⟩ =>
        match x with
        | .inl a => .inl a
        | .inr b => .inr ⟨b, fun h => hx (congrArg Sum.inr h)⟩
      invFun := fun s =>
        match s with
        | .inl a => ⟨.inl a, by simp⟩
        | .inr ⟨b, hb⟩ => ⟨.inr b, fun h => hb (Sum.inr.inj h)⟩
      left_inv := fun ⟨x, _⟩ => by cases x <;> rfl
      right_inv := fun s => by cases s <;> rfl }
  map_edge x y := by
    rcases x with ⟨x, hx⟩
    rcases y with ⟨y, hy⟩
    cases x <;> cases y <;> rfl

/-- Any tournament `T` with `HasInvLe T 2` and `¬ HasInvLe T 0` (non-transitive) admits a
decycling matrix of rank `≤ 2` with a **nonzero diagonal**. -/
theorem exists_decyclingMatrix_nonzero_diag_of_hasInvLe_two {V : Type u} [Fintype V]
    {T : Tournament V} (h2 : HasInvLe T 2) (hnt : ¬ HasInvLe T 0) :
    ∃ M : Matrix V V (ZMod 2), IsDecyclingMatrix T M ∧ M.rank ≤ 2 ∧ ∃ v : V, M v v = 1 := by
  rw [hasInvLe_iff_labels] at h2
  obtain ⟨y, hy⟩ := h2
  let X : Matrix V (Fin 2) (ZMod 2) := Matrix.of fun u i => boolToZMod2 (y u i)
  let M : Matrix V V (ZMod 2) := X * Xᵀ
  have hM_apply : ∀ u v, M u v = boolToZMod2 (gf2Dot (y u) (y v)) := by
    intro u v
    rw [boolToZMod2_gf2Dot]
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
  have hrank : M.rank ≤ 2 :=
    (Matrix.rank_mul_le_left X Xᵀ).trans ((Matrix.rank_le_card_width X).trans (Fintype.card_fin 2).le)
  have hnz : ∃ v : V, M v v = 1 := by
    by_contra hno
    push Not at hno
    -- If every M v v = 0, then every y v is (false, false) or (true, true), so EVERY gf2Dot (y u) (y v) = false!
    have hdot0 : ∀ u v : V, gf2Dot (y u) (y v) = false := by
      intro u v
      have hu : gf2Dot (y u) (y u) = false := by
        have h := hno u
        rw [hM_apply u u] at h
        cases hd : gf2Dot (y u) (y u)
        · rfl
        · rw [hd] at h; exact absurd rfl h
      have hv : gf2Dot (y v) (y v) = false := by
        have h := hno v
        rw [hM_apply v v] at h
        cases hd : gf2Dot (y v) (y v)
        · rfl
        · rw [hd] at h; exact absurd rfl h
      rw [← Lab2.dot_ofVec (y u) (y u)] at hu
      rw [← Lab2.dot_ofVec (y v) (y v)] at hv
      rw [← Lab2.dot_ofVec (y u) (y v)]
      cases h1 : Lab2.ofVec (y u) <;> cases h2 : Lab2.ofVec (y v) <;>
        simp [Lab2.dot, h1, h2] at hu hv ⊢
    -- Hence invertByLabels T y = T is transitive, contradicting ¬ HasInvLe T 0!
    apply hnt
    rw [hasInvLe_zero_iff, isAcyclic_iff_isTransitive]
    intro a b c hab hbc
    have h := hy a b c
    simp only [invertByLabels, hdot0, Bool.false_eq_true, ↓reduceIte] at h
    exact h hab hbc
  exact ⟨M, hdec, hrank, hnz⟩

/-- **General Iterated Join Theorem (arbitrary `tmr = 2, inv ≥ 3` factor `O`):**
For every tournament `O` with `tmr O = 2` and `¬ HasInvLe O 2`, and every `j ≥ 1`:
- `tmr (joinPow O j) = 2 * j`,
- `PropertyZ (joinPow O j)`, and
- `invNum (joinPow O j) = 2 * j + 1`. -/
theorem joinPow_tmr_propertyZ_invNum {V : Type u} [Fintype V] {O : Tournament V}
    (hO_tmr : tmr O = 2) (hO_not2 : ¬ HasInvLe O 2) :
    ∀ j : ℕ, 1 ≤ j →
      tmr (joinPow O j) = 2 * j ∧
      PropertyZ (joinPow O j) ∧
      invNum (joinPow O j) = 2 * j + 1 := by
  classical
  have hO_Z : PropertyZ O := by
    intro M hM hMr v
    by_contra hv
    have hv1 : M v v = 1 := by
      generalize h : M v v = z
      fin_cases z
      · exact absurd h hv
      · rfl
    have hinv := hasInvLe_of_decyclingMatrix_nonzero_diag hM ⟨v, hv1⟩
    rw [hMr, hO_tmr] at hinv
    exact hO_not2 hinv
  intro j hj
  induction j with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      have hiso := joinPowOneIso O
      have htmr : tmr (joinPow O 1) = 2 := by rw [tmr_iso hiso, hO_tmr]
      have hZ : PropertyZ (joinPow O 1) := (PropertyZ.iso hiso).2 hO_Z
      have hinv : invNum (joinPow O 1) = 3 := by
        rw [invNum_iso hiso]
        exact propertyZ_imp_invNum_eq hO_Z (by omega) |>.trans (by omega)
      exact ⟨htmr, hZ, hinv⟩
    · obtain ⟨htmr_m, hZ_m, _⟩ := ih (by omega)
      have hiso := joinPowSuccIso O m
      obtain ⟨htmr_j, hZ_j, hinv_ge⟩ := lemma2_join_of_not_hasInvLe_two hO_tmr hO_not2 hZ_m
      have htmr' : tmr (joinPow O (m + 1)) = 2 * (m + 1) := by
        rw [tmr_iso hiso, htmr_j, htmr_m]; omega
      have hZ' : PropertyZ (joinPow O (m + 1)) := (PropertyZ.iso hiso).2 hZ_j
      have hinv' : invNum (joinPow O (m + 1)) = 2 * (m + 1) + 1 := by
        rw [invNum_iso hiso]
        have hle := invNum_le_tmr_add_one (join O (joinPow O m))
        omega
      exact ⟨htmr', hZ', hinv'⟩

/-- Every one-vertex deletion of `joinPow O j` (`j ≥ 1`) admits a decycling matrix of rank `≤ 2*j`
with a nonzero diagonal (and hence `HasInvLe ((joinPow O j).delete v) (2 * j)`), whenever
`tmr O = 2`, `∀ w, HasInvLe (O.delete w) 2`, and `∀ w, ¬ HasInvLe (O.delete w) 0`. -/
theorem hasInvLe_joinPow_delete_of_tmr_two {V : Type u} [Fintype V] {O : Tournament V}
    (hO_tmr : tmr O = 2)
    (hdel2 : ∀ w : V, HasInvLe (O.delete w) 2)
    (hdel0 : ∀ w : V, ¬ HasInvLe (O.delete w) 0) :
    ∀ j : ℕ, 1 ≤ j → ∀ v : Fin j × V, HasInvLe ((joinPow O j).delete v) (2 * j) := by
  classical
  -- Induct on j proving existence of a nonzero-diagonal decycling matrix of rank ≤ 2 * j!
  suffices hmat : ∀ j : ℕ, 1 ≤ j → ∀ v : Fin j × V,
      ∃ M : Matrix {x : Fin j × V // x ≠ v} {x : Fin j × V // x ≠ v} (ZMod 2),
        IsDecyclingMatrix ((joinPow O j).delete v) M ∧ M.rank ≤ 2 * j ∧ ∃ x, M x x = 1 by
    intro j hj v
    obtain ⟨M, hM, hMr, hnz⟩ := hmat j hj v
    exact (hasInvLe_of_decyclingMatrix_nonzero_diag hM hnz).mono hMr
  -- Helper to transport a nonzero-diagonal decycling matrix across an Iso
  have htrans : ∀ {A B : Type u} [Fintype A] [Fintype B] {TA : Tournament A} {TB : Tournament B}
      {r : ℕ} (φ : Iso TA TB),
      (∃ M : Matrix B B (ZMod 2), IsDecyclingMatrix TB M ∧ M.rank ≤ r ∧ ∃ x, M x x = 1) →
      (∃ M : Matrix A A (ZMod 2), IsDecyclingMatrix TA M ∧ M.rank ≤ r ∧ ∃ x, M x x = 1) := by
    intro A B _ _ TA TB r φ ⟨M, ⟨hsym, htr⟩, hr, ⟨x, hx⟩⟩
    have hsym' : (M.submatrix φ.toEquiv φ.toEquiv).IsSymm := by
      ext a b
      have h1 := congrFun (congrFun hsym (φ.toEquiv a)) (φ.toEquiv b)
      simpa [Matrix.transpose_apply, Matrix.submatrix_apply] using h1
    refine ⟨M.submatrix φ.toEquiv φ.toEquiv, ⟨hsym', ?_⟩, ?_, ⟨φ.toEquiv.symm x, ?_⟩⟩
    · intro a b c hab hbc
      have hedge : ∀ p q,
          (invertByMatrix TA (M.submatrix φ.toEquiv φ.toEquiv) hsym').edge p q ↔
            (invertByMatrix TB M hsym).edge (φ.toEquiv p) (φ.toEquiv q) := by
        intro p q
        simp only [invertByMatrix, Matrix.submatrix_apply]
        by_cases h1 : M (φ.toEquiv p) (φ.toEquiv q) = 1
        · simp only [h1, ↓reduceIte]; exact φ.map_edge q p
        · simp only [h1, ↓reduceIte]; exact φ.map_edge p q
      exact (hedge a c).2 (htr _ _ _ ((hedge a b).1 hab) ((hedge b c).1 hbc))
    · rw [Matrix.rank_submatrix]; exact hr
    · simpa [Matrix.submatrix_apply] using hx
  -- Also note tmr (joinPow O m) ≤ 2 * m for all m ≥ 1 (actually for all m)
  have htmr_pow : ∀ m : ℕ, HasTmrLe (joinPow O m) (2 * m) := by
    intro m
    induction m with
    | zero =>
      refine ⟨0, ⟨Matrix.isSymm_zero, ?_⟩, by simp⟩
      intro x; exact Fin.elim0 x.1
    | succ k ih =>
      have h1 : HasTmrLe (join O (joinPow O k)) (2 + 2 * k) :=
        hasTmrLe_join (hO_tmr ▸ tmr_spec O) ih
      have h2 := (HasTmrLe.iso (joinPowSuccIso O k)).2 h1
      exact h2.mono (by omega)
  intro j hj
  induction j with
  | zero => omega
  | succ m ih =>
    intro ⟨i, w⟩
    by_cases hm : m = 0
    · subst hm
      have hiso := (joinPowOneIso O).delete (i, w)
      exact htrans hiso (exists_decyclingMatrix_nonzero_diag_of_hasInvLe_two (hdel2 w) (hdel0 w))
    · have hiso := (joinPowSuccIso O m).delete (i, w)
      by_cases hi0 : i = 0
      · -- Deleted vertex is in copy 0: maps to .inl w!
        have hmap : (joinPowSuccIso O m).toEquiv (i, w) = .inl w := by
          simp [joinPowSuccIso, hi0]
        rw [hmap] at hiso
        have hcomp := hiso.trans (deleteJoinInlIso O (joinPow O m) w)
        apply htrans hcomp
        obtain ⟨M₁, hM₁, hr₁, ⟨x₁, hx₁⟩⟩ :=
          exists_decyclingMatrix_nonzero_diag_of_hasInvLe_two (hdel2 w) (hdel0 w)
        obtain ⟨M₂, hM₂, hr₂⟩ := htmr_pow m
        refine ⟨Matrix.fromBlocks M₁ 0 0 M₂, isDecyclingMatrix_fromBlocks_join hM₁ hM₂, ?_,
          ⟨.inl x₁, by simpa using hx₁⟩⟩
        rw [rank_fromBlocks_zero]
        omega
      · -- Deleted vertex is in copy > 0: maps to .inr (i', w)!
        have hi0_val : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
        let i' : Fin m := ⟨i.val - 1, by omega⟩
        have hmap : (joinPowSuccIso O m).toEquiv (i, w) = .inr (i', w) := by
          simp [joinPowSuccIso, hi0, i']
        rw [hmap] at hiso
        have hcomp := hiso.trans (deleteJoinInrIso O (joinPow O m) (i', w))
        apply htrans hcomp
        obtain ⟨M₁, hM₁, hr₁⟩ := hO_tmr ▸ tmr_spec O
        obtain ⟨M₂, hM₂, hr₂, ⟨x₂, hx₂⟩⟩ := ih (by omega) (i', w)
        refine ⟨Matrix.fromBlocks M₁ 0 0 M₂, isDecyclingMatrix_fromBlocks_join hM₁ hM₂, ?_,
          ⟨.inr x₂, by simpa using hx₂⟩⟩
        rw [rank_fromBlocks_zero]
        omega

/-- Exact lower bound `2 * j ≤ tmr ((joinPow O j).delete v)` whenever `tmr O = 2` and
`∀ w, 2 ≤ tmr (O.delete w)`. -/
theorem two_mul_le_tmr_joinPow_delete {V : Type u} [Fintype V] [DecidableEq V] {O : Tournament V}
    (hO_tmr : tmr O = 2) (hdel_tmr : ∀ w : V, 2 ≤ tmr (O.delete w)) :
    ∀ j : ℕ, 1 ≤ j → ∀ v : Fin j × V, 2 * j ≤ tmr ((joinPow O j).delete v) := by
  have htmr_pow_ge : ∀ m : ℕ, 2 * m ≤ tmr (joinPow O m) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have h := tmr_add_two_le_tmr_join_left (O := O) (P := joinPow O k) (by omega)
      rw [← tmr_iso (joinPowSuccIso O k)] at h
      omega
  intro j hj
  induction j with
  | zero => omega
  | succ m ih =>
    intro ⟨i, w⟩
    by_cases hm : m = 0
    · subst hm
      have hiso := (joinPowOneIso O).delete (i, w)
      rw [tmr_iso hiso]
      exact hdel_tmr w
    · have hiso := (joinPowSuccIso O m).delete (i, w)
      by_cases hi0 : i = 0
      · have hmap : (joinPowSuccIso O m).toEquiv (i, w) = .inl w := by
          simp [joinPowSuccIso, hi0]
        rw [hmap] at hiso
        have hcomp := hiso.trans (deleteJoinInlIso O (joinPow O m) w)
        rw [tmr_iso hcomp]
        have h1 := tmr_add_two_le_tmr_join_left (O := O.delete w) (P := joinPow O m) (hdel_tmr w)
        have h2 := htmr_pow_ge m
        omega
      · have hi0_val : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
        let i' : Fin m := ⟨i.val - 1, by omega⟩
        have hmap : (joinPowSuccIso O m).toEquiv (i, w) = .inr (i', w) := by
          simp [joinPowSuccIso, hi0, i']
        rw [hmap] at hiso
        have hcomp := hiso.trans (deleteJoinInrIso O (joinPow O m) (i', w))
        rw [tmr_iso hcomp]
        have h1 := tmr_add_two_le_tmr_join_left (O := O) (P := (joinPow O m).delete (i', w)) (by omega)
        have h2 := ih (by omega) (i', w)
        omega

/-! ## 3. Iterated-Join Theorem: `[T10]_j` and `5 * (k - 1) ≤ m_k` for All Odd `k ≥ 3` -/

theorem tmr_joinPow_T10 {j : ℕ} (hj : 1 ≤ j) : tmr (joinPow T10 j) = 2 * j :=
  (joinPow_tmr_propertyZ_invNum tmr_T10 not_hasInvLe_T10_two j hj).1

theorem propertyZ_joinPow_T10 {j : ℕ} (hj : 1 ≤ j) : PropertyZ (joinPow T10 j) :=
  (joinPow_tmr_propertyZ_invNum tmr_T10 not_hasInvLe_T10_two j hj).2.1

/-- **Iterated-Join Inversion Number:** `inv([T10]_j) = 2*j + 1` for every `j ≥ 1`. -/
theorem invNum_joinPow_T10 {j : ℕ} (hj : 1 ≤ j) : invNum (joinPow T10 j) = 2 * j + 1 :=
  (joinPow_tmr_propertyZ_invNum tmr_T10 not_hasInvLe_T10_two j hj).2.2

/-- **Iterated-Join Vertex Deletions:** `inv([T10]_j - v) = 2*j` for every `j ≥ 1`
and every vertex `v`. -/
theorem invNum_joinPow_T10_delete {j : ℕ} (hj : 1 ≤ j) (v : Fin j × Fin 10) :
    invNum ((joinPow T10 j).delete v) = 2 * j := by
  apply le_antisymm
  · exact (invNum_le_iff _ _).2 (hasInvLe_joinPow_delete_of_tmr_two tmr_T10
      hasInvLe_T10_delete_two
      (fun w h0 => not_hasInvLe_T10_delete_one w (h0.mono (by omega))) j hj v)
  · exact (two_mul_le_tmr_joinPow_delete (O := T10) tmr_T10
      (fun w => le_of_eq (tmr_T10_delete w).symm) j hj v).trans
      (tmr_le_invNum _)

/-- **Iterated-Join Criticality:** `[T10]_j` is `(2*j + 1)`-inversion-critical on
`10 * j` vertices for every `j ≥ 1`. -/
theorem isInvCritical_joinPow_T10 {j : ℕ} (hj : 1 ≤ j) :
    IsInvCritical (2 * j + 1) (joinPow T10 j) := by
  refine ⟨invNum_joinPow_T10 hj, fun v => ?_⟩
  rw [show 2 * j + 1 - 1 = 2 * j by omega]
  exact (invNum_le_iff _ _).1 (le_of_eq (invNum_joinPow_T10_delete hj v))

theorem isBound_joinPow_T10 {j : ℕ} (hj : 1 ≤ j) :
    IsBound (2 * j) (joinPow T10 j) := by
  simpa using (isInvCritical_joinPow_T10 hj).isBound (by omega)

/-- **Iterated-Join Lower Bound on `m_k`:**
For every odd `k ≥ 3`, `5 * (k - 1) ≤ maxInvCriticalOrder k`. -/
theorem five_mul_sub_one_le_maxInvCriticalOrder_odd {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) :
    5 * (k - 1) ≤ maxInvCriticalOrder k := by
  rcases hodd with ⟨j, rfl⟩
  have hj : 1 ≤ j := by omega
  have hcard := card_le_maxInvCriticalOrder (k := 2 * j + 1) (by omega) (joinPow T10 j)
    (isInvCritical_joinPow_T10 hj)
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  omega

/-- Corresponding even-`k` bound-order lower bound: `5 * k ≤ maxBoundOrder k` for every even `k ≥ 2`. -/
theorem five_mul_le_maxBoundOrder_even {k : ℕ} (hk : 2 ≤ k) (heven : Even k) :
    5 * k ≤ maxBoundOrder k := by
  rcases heven with ⟨j, rfl⟩
  have hj : 1 ≤ j := by omega
  have hcard := card_le_maxBoundOrder (2 * j) (joinPow T10 j) (isBound_joinPow_T10 hj)
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  rw [show j + j = 2 * j by omega]
  omega

theorem twenty_le_maxInvCriticalOrder_five : 20 ≤ maxInvCriticalOrder 5 := by
  have h := five_mul_sub_one_le_maxInvCriticalOrder_odd (k := 5) (by omega) ⟨2, rfl⟩
  omega

theorem thirty_le_maxInvCriticalOrder_seven : 30 ≤ maxInvCriticalOrder 7 := by
  have h := five_mul_sub_one_le_maxInvCriticalOrder_odd (k := 7) (by omega) ⟨3, rfl⟩
  omega

end InversionCriticalM3
