/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import InversionCriticalM3.UpperBound
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.ZMod.Defs

import Mathlib.Tactic

/-!
# Dijoin Lower Bound `3 * k ≤ m_k` via Pouzet–Si Kaddour–Thatte Theorem 3.7

Formalizes the unconditional all-`k` lower bound `3 * k ≤ m_k` and the full all-`k` sandwich
theorem `3 * k ≤ m_k ≤ 2 ^ (k - 1 + 3 * 4 ^ (k - 1)) + 1` for every `k ≥ 1`:

1. **`dijoinC3 (k : ℕ) : Tournament (Fin (3 * k))`:**
   - The `k`-fold dijoin `[C_3]_k` (`C_3 · k` in Pouzet–Si Kaddour–Thatte DMTCS 23:2 (2022) #5,
     arXiv:2105.00206 §3.3): `k` disjoint 3-cycles `(3b → 3b+1 → 3b+2 → 3b)` with all cross-block
     arcs pointing forward (`b₁ < b₂ → u → v`).
2. **Pouzet–Si Kaddour–Thatte Theorem 3.7 (`invNum_dijoinC3`):**
   - Upper bound `hasInvLe_dijoinC3`: inverting `{3b, 3b + 2}` in each block `b` yields the
     natural linear order.
   - Lower bound `le_of_hasInvLe_dijoinC3` (Claims 3.9–3.11 of arXiv:2105.00206 lines 842–862):
     given `y : Fin (3 * k) → Vec r` decyclizing `[C_3]_k` into a transitive tournament `L`,
     selecting the `L`-minimum vertex `x_b` in each block `b` produces `k` linearly independent
     vectors `f(x_b) ∈ GF(2)^r`, proving injectivity of subset sums `Finset (Fin k) → (Fin r → ZMod 2)`
     and hence `2 ^ k ≤ 2 ^ r`, i.e., `k ≤ r`.
3. **`k`-Inversion-Criticality of `[C_3]_k` (`isInvCritical_dijoinC3`):**
   - For every `k ≥ 1` and every `v : Fin (3 * k)`, `invNum ((dijoinC3 k).delete v) = k - 1`,
     so `IsInvCritical k (dijoinC3 k)` and `IsBound (k - 1) (dijoinC3 k)`.
4. **Canonical `maxInvCriticalOrder k` (`m_k`), `maxBoundOrder k`, and Unconditional Sandwich:**
   - Well-defined unconditionally via `invCritical_order_le` and `isInvCritical_dijoinC3`.
   - `maxInvCriticalOrder_sandwich`: `3 * k ≤ maxInvCriticalOrder k ∧ maxInvCriticalOrder k ≤ 2 ^ (k - 1 + 3 * 4 ^ (k - 1)) + 1`.
   - Concrete corollaries including `12 ≤ maxInvCriticalOrder 4 ∧ maxInvCriticalOrder 4 ≤ 2 ^ 195 + 1`
     and `3 * (k + 1) ≤ maxBoundOrder k ≤ 2 ^ (k + 3 * 4 ^ k) + 1`
     (Pouzet–Si Kaddour–Thatte Question 3.4).
-/

@[expose] public section

namespace InversionCriticalM3

open Finset

/-! ## 1. The `k`-Fold Dijoin `[C_3]_k` -/

/-- Boolean adjacency predicate of the `k`-fold dijoin `[C_3]_k` on `Fin (3 * k)`:
between distinct blocks `b₁ < b₂`, all arcs point forward; inside block `b`,
`3b → 3b+1 → 3b+2 → 3b`. -/
def dijoinC3Adj {k : ℕ} (u v : Fin (3 * k)) : Bool :=
  (u.val / 3 < v.val / 3) || ((u.val / 3 == v.val / 3) && ((u.val % 3 + 1) % 3 == v.val % 3))

/-- The `k`-fold dijoin `[C_3]_k` as a tournament on `Fin (3 * k)`. -/
def dijoinC3 (k : ℕ) : Tournament (Fin (3 * k)) :=
  Tournament.ofBool dijoinC3Adj
    (by
      intro x
      simp only [dijoinC3Adj, Bool.or_eq_false_iff, decide_eq_false_iff_not, lt_irrefl,
        not_false_eq_true, Bool.and_eq_false_iff, beq_eq_false_iff_ne, true_and]
      right
      omega)
    (by
      intro x y hxy
      simp only [dijoinC3Adj, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
        beq_iff_eq] at hxy
      simp only [dijoinC3Adj, Bool.or_eq_false_iff, decide_eq_false_iff_not,
        Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      rcases hxy with hlt | ⟨hblk, hcyc⟩
      · exact ⟨by omega, Or.inl (by omega)⟩
      · exact ⟨by omega, Or.inr (by omega)⟩)
    (by
      intro x y hne
      simp only [dijoinC3Adj, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
      have hne_val : x.val ≠ y.val := fun h => hne (Fin.ext h)
      by_cases hlt : x.val / 3 < y.val / 3
      · exact Or.inl (Or.inl hlt)
      · by_cases hgt : y.val / 3 < x.val / 3
        · exact Or.inr (Or.inl hgt)
        · have hblk : x.val / 3 = y.val / 3 := by omega
          have hmod_ne : x.val % 3 ≠ y.val % 3 := by omega
          by_cases h1 : (x.val % 3 + 1) % 3 = y.val % 3
          · exact Or.inl (Or.inr ⟨hblk, h1⟩)
          · exact Or.inr (Or.inr ⟨hblk.symm, by omega⟩))

theorem dijoinC3_edge_iff {k : ℕ} (u v : Fin (3 * k)) :
    (dijoinC3 k).edge u v ↔
      u.val / 3 < v.val / 3 ∨ (u.val / 3 = v.val / 3 ∧ (u.val % 3 + 1) % 3 = v.val % 3) := by
  simp [dijoinC3, Tournament.ofBool, dijoinC3Adj]

/-- The `r`-th vertex (`r ∈ {0, 1, 2}`) of block `b : Fin k` in `dijoinC3 k`. -/
def blockVert {k : ℕ} (b : Fin k) (r : Fin 3) : Fin (3 * k) :=
  ⟨3 * b.val + r.val, by omega⟩

theorem blockVert_div {k : ℕ} (b : Fin k) (r : Fin 3) :
    (blockVert b r).val / 3 = b.val := by
  simp only [blockVert]
  omega

theorem blockVert_mod {k : ℕ} (b : Fin k) (r : Fin 3) :
    (blockVert b r).val % 3 = r.val := by
  simp only [blockVert]
  omega

/-! ## 2. Upper Bound: `HasInvLe (dijoinC3 k) k` -/

private lemma gf2Dot_single_coord {k : ℕ} (a b : Fin k → Bool) (i₀ : Fin k)
    (ha : ∀ i, i ≠ i₀ → a i = false) :
    gf2Dot a b = (a i₀ && b i₀) := by
  unfold gf2Dot
  have haux : ∀ (l : List (Fin k)) (init : Bool), l.Nodup →
      l.foldl (fun acc i => xor acc (a i && b i)) init =
        if i₀ ∈ l then xor init (a i₀ && b i₀) else init := by
    intro l
    induction l with
    | nil =>
      intro init _
      simp
    | cons x xs ih =>
      intro init hnd
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih _ hnd.2]
      by_cases hx : x = i₀
      · subst hx
        simp [hnd.1]
      · have hax : a x = false := ha x hx
        simp [Ne.symm hx, hax]
  have hmem : i₀ ∈ List.finRange k := List.mem_finRange i₀
  rw [haux (List.finRange k) false (List.nodup_finRange k)]
  simp [hmem]

/-- Inverting `{3b, 3b + 2}` in each block `b` makes `dijoinC3 k` transitive. -/
theorem hasInvLe_dijoinC3 (k : ℕ) : HasInvLe (dijoinC3 k) k := by
  rw [hasInvLe_iff_labels]
  let y : Fin (3 * k) → Vec k := fun u i =>
    (i.val == u.val / 3) && (u.val % 3 == 0 || u.val % 3 == 2)
  refine ⟨y, ?_⟩
  have hedge : ∀ u v : Fin (3 * k), (invertByLabels (dijoinC3 k) y).edge u v ↔ u.val < v.val := by
    intro u v
    have hbu : u.val / 3 < k := by omega
    let bi : Fin k := ⟨u.val / 3, hbu⟩
    have hdot : gf2Dot (y u) (y v) = (y u bi && y v bi) := by
      apply gf2Dot_single_coord (y u) (y v) bi
      intro i hi
      have hne : i.val ≠ u.val / 3 := fun h => hi (Fin.ext h)
      simp [y, hne]
    simp only [invertByLabels, hdot, dijoinC3_edge_iff, y, bi, beq_self_eq_true, Bool.true_and]
    by_cases hblk : u.val / 3 = v.val / 3
    · have hbeq : (u.val / 3 == v.val / 3) = true := by simp [hblk]
      simp only [hbeq, Bool.true_and]
      have hu3 : u.val % 3 = 0 ∨ u.val % 3 = 1 ∨ u.val % 3 = 2 := by omega
      have hv3 : v.val % 3 = 0 ∨ v.val % 3 = 1 ∨ v.val % 3 = 2 := by omega
      rcases hu3 with hu | hu | hu <;> rcases hv3 with hv | hv | hv <;>
        simp [hu, hv, hblk] <;> omega
    · have hbeq : (u.val / 3 == v.val / 3) = false := beq_false_of_ne hblk
      simp only [hbeq, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hblk,
        false_and, or_false]
      omega
  intro u v w huv hvw
  rw [hedge] at huv hvw ⊢
  exact lt_trans huv hvw

/-! ## 3. Lower Bound: Pouzet–Si Kaddour–Thatte Theorem 3.7 (`k ≤ r`) -/

private lemma zmodDot_sum_left {α : Type*} {r : ℕ} (s : Finset α) (g : α → Fin r → ZMod 2)
    (w : Fin r → ZMod 2) :
    zmodDot (∑ a ∈ s, g a) w = ∑ a ∈ s, zmodDot (g a) w := by
  unfold zmodDot
  simp only [Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma sum_symmDiff_zmod2 {α : Type*} [DecidableEq α] {r : ℕ}
    (g : α → Fin r → ZMod 2) (A B : Finset α) :
    ∑ a ∈ symmDiff A B, g a = (∑ a ∈ A, g a) + (∑ a ∈ B, g a) := by
  funext j
  simp only [Pi.add_apply, Finset.sum_apply]
  have hdisjA : Disjoint (A \ B) (A ∩ B) :=
    Finset.disjoint_left.2 (by intro x h1 h2; simp_all)
  have hdisjB : Disjoint (B \ A) (A ∩ B) :=
    Finset.disjoint_left.2 (by intro x h1 h2; simp_all)
  have hdisjAB : Disjoint (A \ B) (B \ A) :=
    Finset.disjoint_left.2 (by intro x h1 h2; simp_all)
  have hA : ∑ a ∈ A, g a j = (∑ a ∈ A \ B, g a j) + (∑ a ∈ A ∩ B, g a j) := by
    rw [← Finset.sum_union hdisjA, Finset.sdiff_union_inter]
  have hB : ∑ a ∈ B, g a j = (∑ a ∈ B \ A, g a j) + (∑ a ∈ A ∩ B, g a j) := by
    rw [← Finset.sum_union hdisjB, Finset.inter_comm, Finset.sdiff_union_inter]
  have hSD : symmDiff A B = (A \ B) ∪ (B \ A) := Finset.symmDiff_def A B
  rw [hSD, Finset.sum_union hdisjAB, hA, hB]
  have hdouble : (∑ a ∈ A ∩ B, g a j) + (∑ a ∈ A ∩ B, g a j) = 0 := zmod2_add_self _
  calc
    (∑ a ∈ A \ B, g a j) + (∑ a ∈ B \ A, g a j)
        = (∑ a ∈ A \ B, g a j) + (∑ a ∈ B \ A, g a j) +
            ((∑ a ∈ A ∩ B, g a j) + (∑ a ∈ A ∩ B, g a j)) := by rw [hdouble, add_zero]
    _ = ((∑ a ∈ A \ B, g a j) + (∑ a ∈ A ∩ B, g a j)) +
          ((∑ a ∈ B \ A, g a j) + (∑ a ∈ A ∩ B, g a j)) := by ring

/-- **Pouzet–Si Kaddour–Thatte Theorem 3.7 (Lower Bound):**
Every decyclizing family for `[C_3]_k` uses at least `k` subsets (`HasInvLe (dijoinC3 k) r → k ≤ r`). -/
theorem le_of_hasInvLe_dijoinC3 {k r : ℕ} (h : HasInvLe (dijoinC3 k) r) : k ≤ r := by
  classical
  rw [hasInvLe_iff_labels] at h
  obtain ⟨lab, hL⟩ := h
  set L : Tournament (Fin (3 * k)) := invertByLabels (dijoinC3 k) lab
  let f : Fin (3 * k) → (Fin r → ZMod 2) := fun u i => boolToZMod2 (lab u i)
  have hf_dot : ∀ u v, zmodDot (f u) (f v) = boolToZMod2 (gf2Dot (lab u) (lab v)) := by
    intro u v
    exact (boolToZMod2_gf2Dot (lab u) (lab v)).symm
  -- Claim 3.9: in each block b, choose the L-minimum vertex x_b and its cycle successors y_b, z_b
  have hclaim39 : ∀ b : Fin k, ∃ x y z : Fin (3 * k),
      x.val / 3 = b.val ∧ y.val / 3 = b.val ∧ z.val / 3 = b.val ∧
      L.edge x y ∧ L.edge x z ∧
      zmodDot (f x) (f y) = 0 ∧ zmodDot (f x) (f z) = 1 := by
    intro b
    let v0 := blockVert b 0
    let v1 := blockVert b 1
    let v2 := blockVert b 2
    have h01 : (dijoinC3 k).edge v0 v1 := by
      rw [dijoinC3_edge_iff]; right; simp [v0, v1, blockVert_div, blockVert_mod]
    have h12 : (dijoinC3 k).edge v1 v2 := by
      rw [dijoinC3_edge_iff]; right; simp [v1, v2, blockVert_div, blockVert_mod]
    have h20 : (dijoinC3 k).edge v2 v0 := by
      rw [dijoinC3_edge_iff]; right; simp [v2, v0, blockVert_div, blockVert_mod]
    have hne01 : v0 ≠ v1 := (dijoinC3 k).ne_of_edge h01
    have hne12 : v1 ≠ v2 := (dijoinC3 k).ne_of_edge h12
    have hne20 : v2 ≠ v0 := (dijoinC3 k).ne_of_edge h20
    have hdot_of_same : ∀ u w, (dijoinC3 k).edge u w → L.edge u w → zmodDot (f u) (f w) = 0 := by
      intro u w hT hLw
      rw [hf_dot]
      cases hgd : gf2Dot (lab u) (lab w)
      · rfl
      · exfalso
        simp only [L, invertByLabels, hgd, ↓reduceIte] at hLw
        exact (dijoinC3 k).asymm u w hT hLw
    have hdot_of_flip : ∀ u w, (dijoinC3 k).edge w u → L.edge u w → zmodDot (f u) (f w) = 1 := by
      intro u w hT hLw
      rw [hf_dot]
      cases hgd : gf2Dot (lab u) (lab w)
      · exfalso
        simp only [L, invertByLabels, hgd, Bool.false_eq_true, ↓reduceIte] at hLw
        exact (dijoinC3 k).asymm w u hT hLw
      · rfl
    rcases L.total v0 v1 hne01 with hL01 | hL10
    · rcases L.total v0 v2 hne20.symm with hL02 | hL20
      · exact ⟨v0, v1, v2, blockVert_div b 0, blockVert_div b 1, blockVert_div b 2,
          hL01, hL02, hdot_of_same v0 v1 h01 hL01, hdot_of_flip v0 v2 h20 hL02⟩
      · have hL21 : L.edge v2 v1 := hL v2 v0 v1 hL20 hL01
        exact ⟨v2, v0, v1, blockVert_div b 2, blockVert_div b 0, blockVert_div b 1,
          hL20, hL21, hdot_of_same v2 v0 h20 hL20, hdot_of_flip v2 v1 h12 hL21⟩
    · rcases L.total v1 v2 hne12 with hL12 | hL21
      · exact ⟨v1, v2, v0, blockVert_div b 1, blockVert_div b 2, blockVert_div b 0,
          hL12, hL10, hdot_of_same v1 v2 h12 hL12, hdot_of_flip v1 v0 h01 hL10⟩
      · have hL20 : L.edge v2 v0 := hL v2 v1 v0 hL21 hL10
        exact ⟨v2, v0, v1, blockVert_div b 2, blockVert_div b 0, blockVert_div b 1,
          hL20, hL21, hdot_of_same v2 v0 h20 hL20, hdot_of_flip v2 v1 h12 hL21⟩
  choose x y z hxb hyb hzb hLxy hLxz hdotxy hdotxz using hclaim39
  -- Claim 3.10 + Subclaim 3.11: for every nonempty I ⊆ Fin k, ∑ i ∈ I, f (x i) ≠ 0
  have hclaim310 : ∀ I : Finset (Fin k), I.Nonempty → ∑ i ∈ I, f (x i) ≠ 0 := by
    intro I hI
    have hx_inj : Function.Injective x := by
      intro a b hab
      have hdiv := congrArg (fun u : Fin (3 * k) => u.val / 3) hab
      rw [hxb a, hxb b] at hdiv
      exact Fin.ext hdiv
    obtain ⟨mVert, hmVert, hmax⟩ :=
      exists_max_of_isTransitive L hL (I.image x) (hI.image x)
    obtain ⟨m, hmI, rfl⟩ := Finset.mem_image.1 hmVert
    have hsub311 : ∀ i ∈ I, i ≠ m → zmodDot (f (x i)) (f (y m)) = zmodDot (f (x i)) (f (z m)) := by
      intro i hi him
      have hne_vert : x i ≠ x m := fun h => him (hx_inj h)
      have hL_im : L.edge (x i) (x m) := hmax (x i) (Finset.mem_image_of_mem x hi) hne_vert
      have hL_iy : L.edge (x i) (y m) := hL (x i) (x m) (y m) hL_im (hLxy m)
      have hL_iz : L.edge (x i) (z m) := hL (x i) (x m) (z m) hL_im (hLxz m)
      have hdot_same : ∀ u w, (dijoinC3 k).edge u w → L.edge u w → zmodDot (f u) (f w) = 0 := by
        intro u w hT hLw
        rw [hf_dot]
        cases hgd : gf2Dot (lab u) (lab w)
        · rfl
        · exfalso
          simp only [L, invertByLabels, hgd, ↓reduceIte] at hLw
          exact (dijoinC3 k).asymm u w hT hLw
      have hdot_flip : ∀ u w, (dijoinC3 k).edge w u → L.edge u w → zmodDot (f u) (f w) = 1 := by
        intro u w hT hLw
        rw [hf_dot]
        cases hgd : gf2Dot (lab u) (lab w)
        · exfalso
          simp only [L, invertByLabels, hgd, Bool.false_eq_true, ↓reduceIte] at hLw
          exact (dijoinC3 k).asymm w u hT hLw
        · rfl
      rcases lt_or_gt_of_ne him with hlt | hgt
      · have hTy : (dijoinC3 k).edge (x i) (y m) := by
          rw [dijoinC3_edge_iff]; left; rw [hxb i, hyb m]; exact hlt
        have hTz : (dijoinC3 k).edge (x i) (z m) := by
          rw [dijoinC3_edge_iff]; left; rw [hxb i, hzb m]; exact hlt
        rw [hdot_same _ _ hTy hL_iy, hdot_same _ _ hTz hL_iz]
      · have hTy : (dijoinC3 k).edge (y m) (x i) := by
          rw [dijoinC3_edge_iff]; left; rw [hyb m, hxb i]; exact hgt
        have hTz : (dijoinC3 k).edge (z m) (x i) := by
          rw [dijoinC3_edge_iff]; left; rw [hzb m, hxb i]; exact hgt
        rw [hdot_flip _ _ hTy hL_iy, hdot_flip _ _ hTz hL_iz]
    intro hsum0
    have h1 : zmodDot (∑ i ∈ I, f (x i)) (f (y m)) = zmodDot (∑ i ∈ I, f (x i)) (f (z m)) := by
      rw [hsum0]
      simp [zmodDot]
    rw [zmodDot_sum_left, zmodDot_sum_left] at h1
    rw [← Finset.add_sum_erase I _ hmI, ← Finset.add_sum_erase I _ hmI] at h1
    have hrest : ∑ i ∈ I.erase m, zmodDot (f (x i)) (f (y m)) =
        ∑ i ∈ I.erase m, zmodDot (f (x i)) (f (z m)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hsub311 i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
    rw [hrest, hdotxy m, hdotxz m] at h1
    have h01 : (0 : ZMod 2) = 1 := add_right_cancel h1
    exact absurd h01 (by decide)
  -- Subset-sum map Φ : Finset (Fin k) → (Fin r → ZMod 2) is injective
  let Φ : Finset (Fin k) → (Fin r → ZMod 2) := fun I => ∑ i ∈ I, f (x i)
  have hΦ_inj : Function.Injective Φ := by
    intro A B hAB
    by_contra hne
    have hsd_ne : (symmDiff A B).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hne (symmDiff_eq_bot.1 hemp)
    have hsd_zero : Φ (symmDiff A B) = 0 := by
      dsimp only [Φ] at hAB ⊢
      rw [sum_symmDiff_zmod2, hAB]
      funext j
      exact zmod2_add_self _
    exact hclaim310 (symmDiff A B) hsd_ne hsd_zero
  have hcard := Fintype.card_le_of_injective Φ hΦ_inj
  simp only [Fintype.card_finset, Fintype.card_fin, Fintype.card_pi, ZMod.card,
    Finset.prod_const, Finset.card_univ] at hcard
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 hcard

/-- Exact inversion number of the `k`-fold dijoin: `invNum (dijoinC3 k) = k`. -/
theorem invNum_dijoinC3 (k : ℕ) : invNum (dijoinC3 k) = k := by
  apply le_antisymm
  · exact (invNum_le_iff _ _).2 (hasInvLe_dijoinC3 k)
  · exact le_of_hasInvLe_dijoinC3 (invNum_spec (dijoinC3 k))

/-! ## 4. Deletion of Any Vertex from `[C_3]_k` and `k`-Inversion-Criticality -/

theorem hasInvLe_dijoinC3_delete {k : ℕ} (hk : 1 ≤ k) (v : Fin (3 * k)) :
    HasInvLe ((dijoinC3 k).delete v) (k - 1) := by
  rw [hasInvLe_iff_labels_no3Cycle]
  let b0 : ℕ := v.val / 3
  let y : {u : Fin (3 * k) // u ≠ v} → Vec (k - 1) := fun u i =>
    let b := u.1.val / 3
    let target := if i.val < b0 then i.val else i.val + 1
    (target == b) && (u.1.val % 3 == 0 || u.1.val % 3 == 2)
  refine ⟨y, ?_⟩
  have hdot_diff : ∀ (u w : {u : Fin (3 * k) // u ≠ v}),
      u.1.val / 3 ≠ w.1.val / 3 → gf2Dot (y u) (y w) = false := by
    intro u w hne
    unfold gf2Dot
    suffices haux : ∀ (l : List (Fin (k - 1))),
        l.foldl (fun acc i => xor acc (y u i && y w i)) false = false from
      haux (List.finRange (k - 1))
    intro l
    induction l with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.foldl_cons, Bool.false_xor]
      have hzero : (y u i && y w i) = false := by
        by_cases h1 : (if i.val < b0 then i.val else i.val + 1) = u.1.val / 3
        · have h2 : (if i.val < b0 then i.val else i.val + 1) ≠ w.1.val / 3 := by omega
          simp [y, beq_false_of_ne h2]
        · simp [y, beq_false_of_ne h1]
      rw [hzero]
      exact ih
  have hdot_same_ne : ∀ (u w : {u : Fin (3 * k) // u ≠ v}),
      u.1.val / 3 = w.1.val / 3 → u.1.val / 3 ≠ b0 →
      gf2Dot (y u) (y w) =
        ((u.1.val % 3 == 0 || u.1.val % 3 == 2) && (w.1.val % 3 == 0 || w.1.val % 3 == 2)) := by
    intro u w hblk hneb0
    have hb_lt : u.1.val / 3 < k := by omega
    let i0 : Fin (k - 1) :=
      if hlt : u.1.val / 3 < b0 then ⟨u.1.val / 3, by omega⟩
      else ⟨u.1.val / 3 - 1, by omega⟩
    have hi0_target : (if i0.val < b0 then i0.val else i0.val + 1) = u.1.val / 3 := by
      by_cases hlt : u.1.val / 3 < b0
      · have hi0v : i0.val = u.1.val / 3 := by simp [i0, hlt]
        rw [hi0v]
        simp [hlt]
      · have hi0v : i0.val = u.1.val / 3 - 1 := by simp [i0, hlt]
        rw [hi0v]
        have hnot : ¬ u.1.val / 3 - 1 < b0 := by omega
        simp [hnot]
        omega
    have hsingle := gf2Dot_single_coord (y u) (y w) i0 (by
      intro i hi
      have hne : (if i.val < b0 then i.val else i.val + 1) ≠ u.1.val / 3 := by
        intro heq
        apply hi
        apply Fin.ext
        by_cases hlt : u.1.val / 3 < b0
        · have hi0v : i0.val = u.1.val / 3 := by simp [i0, hlt]
          rw [hi0v]
          split_ifs at heq <;> omega
        · have hi0v : i0.val = u.1.val / 3 - 1 := by simp [i0, hlt]
          rw [hi0v]
          split_ifs at heq <;> omega
      simp [y, beq_false_of_ne hne])
    rw [hsingle]
    simp [y, hi0_target, hblk]
  have hedge_diff : ∀ (u w : {u : Fin (3 * k) // u ≠ v}),
      u.1.val / 3 < w.1.val / 3 →
      (invertByLabels ((dijoinC3 k).delete v) y).edge u w := by
    intro u w hlt
    have hdot := hdot_diff u w (ne_of_lt hlt)
    simp only [invertByLabels, hdot, Bool.false_eq_true, ↓reduceIte, Tournament.delete,
      Tournament.induce, Tournament.comap, dijoinC3_edge_iff]
    exact Or.inl hlt
  have hedge_same_ne : ∀ (u w : {u : Fin (3 * k) // u ≠ v}),
      u.1.val / 3 = w.1.val / 3 → u.1.val / 3 ≠ b0 →
      ((invertByLabels ((dijoinC3 k).delete v) y).edge u w ↔ u.1.val < w.1.val) := by
    intro u w hblk hneb0
    have hdot := hdot_same_ne u w hblk hneb0
    simp only [invertByLabels, hdot, Tournament.delete, Tournament.induce, Tournament.comap,
      dijoinC3_edge_iff]
    have hu3 : u.1.val % 3 = 0 ∨ u.1.val % 3 = 1 ∨ u.1.val % 3 = 2 := by omega
    have hw3 : w.1.val % 3 = 0 ∨ w.1.val % 3 = 1 ∨ w.1.val % 3 = 2 := by omega
    have hu_eq : u.1.val = 3 * (w.1.val / 3) + u.1.val % 3 := by omega
    have hw_eq : w.1.val = 3 * (w.1.val / 3) + w.1.val % 3 := by omega
    conv_rhs => rw [hu_eq, hw_eq]
    rcases hu3 with hu | hu | hu <;> rcases hw3 with hw | hw | hw <;>
      simp [hu, hw, hblk] <;> omega
  -- Now prove no 3-cycle exists!
  set T' := invertByLabels ((dijoinC3 k).delete v) y
  have hblk_le : ∀ a b, T'.edge a b → a.1.val / 3 ≤ b.1.val / 3 := by
    intro a b hab
    by_contra hgt
    have hlt : b.1.val / 3 < a.1.val / 3 := by omega
    exact T'.asymm a b hab (hedge_diff b a hlt)
  intro a b c ⟨hab, hbc, hca⟩
  have h1 := hblk_le a b hab
  have h2 := hblk_le b c hbc
  have h3 := hblk_le c a hca
  have hba : a.1.val / 3 = b.1.val / 3 := by omega
  have hcb : b.1.val / 3 = c.1.val / 3 := by omega
  by_cases hb0 : a.1.val / 3 = b0
  · -- All three vertices lie in block b0, which has at most 2 vertices after deleting v!
    have hne_ab : a.1.val ≠ b.1.val := fun h => T'.irrefl a (by
      have : a = b := Subtype.ext (Fin.ext h); rwa [← this] at hab)
    have hne_bc : b.1.val ≠ c.1.val := fun h => T'.irrefl b (by
      have : b = c := Subtype.ext (Fin.ext h); rwa [← this] at hbc)
    have hne_ca : c.1.val ≠ a.1.val := fun h => T'.irrefl c (by
      have : c = a := Subtype.ext (Fin.ext h); rwa [← this] at hca)
    have hav : a.1.val ≠ v.val := fun h => a.2 (Fin.ext h)
    have hbv : b.1.val ≠ v.val := fun h => b.2 (Fin.ext h)
    have hcv : c.1.val ≠ v.val := fun h => c.2 (Fin.ext h)
    omega
  · have hlt1 : a.1.val < b.1.val := (hedge_same_ne a b hba hb0).1 hab
    have hlt2 : b.1.val < c.1.val := (hedge_same_ne b c hcb (hba ▸ hb0)).1 hbc
    have hlt3 : c.1.val < a.1.val := (hedge_same_ne c a (hcb ▸ hba).symm (hcb ▸ hba ▸ hb0)).1 hca
    omega

theorem invNum_dijoinC3_delete {k : ℕ} (hk : 1 ≤ k) (v : Fin (3 * k)) :
    invNum ((dijoinC3 k).delete v) = k - 1 := by
  apply le_antisymm
  · exact (invNum_le_iff _ _).2 (hasInvLe_dijoinC3_delete hk v)
  · -- Embed dijoinC3 (k - 1) into (dijoinC3 k).delete v by skipping v's block
    let b0 : ℕ := v.val / 3
    let emb : Fin (3 * (k - 1)) → {u : Fin (3 * k) // u ≠ v} := fun u =>
      let b := u.val / 3
      let r := u.val % 3
      let b' := if b < b0 then b else b + 1
      ⟨⟨3 * b' + r, by dsimp only [b', b, r]; split_ifs <;> omega⟩, by
        intro heq
        have hdiv : (3 * b' + r) / 3 = v.val / 3 := congrArg (fun x : Fin (3 * k) => x.val / 3) heq
        have : b' = b0 := by omega
        dsimp only [b'] at this
        split_ifs at this <;> omega⟩
    have hemb_inj : Function.Injective emb := by
      intro x y hxy
      have hv := congrArg (fun t : {u : Fin (3 * k) // u ≠ v} => t.1.val) hxy
      dsimp only [emb] at hv
      apply Fin.ext
      split_ifs at hv <;> omega
    have hcomap_eq : ((dijoinC3 k).delete v).comap emb hemb_inj = dijoinC3 (k - 1) := by
      cases hT : ((dijoinC3 k).delete v).comap emb hemb_inj
      cases hD : dijoinC3 (k - 1)
      congr
      funext x y
      apply propext
      have h1 : (((dijoinC3 k).delete v).comap emb hemb_inj).edge x y ↔
          (dijoinC3 (k - 1)).edge x y := by
        simp only [Tournament.comap, Tournament.delete, Tournament.induce, dijoinC3_edge_iff, emb]
        have hxdiv : (3 * (if x.val / 3 < b0 then x.val / 3 else x.val / 3 + 1) + x.val % 3) / 3 =
            if x.val / 3 < b0 then x.val / 3 else x.val / 3 + 1 := by omega
        have hydiv : (3 * (if y.val / 3 < b0 then y.val / 3 else y.val / 3 + 1) + y.val % 3) / 3 =
            if y.val / 3 < b0 then y.val / 3 else y.val / 3 + 1 := by omega
        have hxmod : (3 * (if x.val / 3 < b0 then x.val / 3 else x.val / 3 + 1) + x.val % 3) % 3 =
            x.val % 3 := by omega
        have hymod : (3 * (if y.val / 3 < b0 then y.val / 3 else y.val / 3 + 1) + y.val % 3) % 3 =
            y.val % 3 := by omega
        rw [hxdiv, hydiv, hxmod, hymod]
        split_ifs <;> constructor <;> intro h <;> rcases h with hlt | ⟨heq, hm⟩
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, hm⟩
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, hm⟩
        · exact Or.inl (by omega)
        · omega
        · exact Or.inl (by omega)
        · omega
        · omega
        · omega
        · omega
        · omega
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, hm⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, hm⟩
      simpa [hT, hD] using h1
    have hle := invNum_comap_le ((dijoinC3 k).delete v) emb hemb_inj
    rw [hcomap_eq, invNum_dijoinC3] at hle
    exact hle

/-- For every `k ≥ 1`, `[C_3]_k` is `k`-inversion-critical (`[C_3]_k ∈ IC_k`). -/
theorem isInvCritical_dijoinC3 {k : ℕ} (hk : 1 ≤ k) :
    IsInvCritical k (dijoinC3 k) :=
  ⟨invNum_dijoinC3 k, fun v => hasInvLe_dijoinC3_delete hk v⟩

/-- For every `k : ℕ`, `[C_3]_{k + 1}` is a bound of `I_k`. -/
theorem isBound_dijoinC3_succ (k : ℕ) : IsBound k (dijoinC3 (k + 1)) := by
  simpa using (isInvCritical_dijoinC3 (k := k + 1) (by omega)).isBound (by omega)

/-! ## 5. Canonical `maxInvCriticalOrder` (`m_k`), `maxBoundOrder`, and Unconditional Sandwich -/

/-- Existence of a `k`-inversion-critical tournament on `n` vertices. -/
def ExistsInvCriticalOfOrder (k n : ℕ) : Prop :=
  ∃ T : Tournament (Fin n), IsInvCritical k T

/-- Existence of a bound of `I_k` on `n` vertices. -/
def ExistsBoundOfOrder (k n : ℕ) : Prop :=
  ∃ T : Tournament (Fin n), IsBound k T

theorem existsInvCriticalOfOrder_bdd {k n : ℕ} (hk : 1 ≤ k)
    (h : ExistsInvCriticalOfOrder k n) :
    n < 2 ^ (k - 1 + 3 * 4 ^ (k - 1)) + 2 := by
  obtain ⟨T, hC⟩ := h
  have hle := invCritical_order_le hk T hC
  rw [Fintype.card_fin] at hle
  omega

theorem existsBoundOfOrder_bdd {k n : ℕ} (h : ExistsBoundOfOrder k n) :
    n < 2 ^ (k + 3 * 4 ^ k) + 2 := by
  obtain ⟨T, hB⟩ := h
  have hle := bound_order_le k T hB
  rw [Fintype.card_fin] at hle
  omega

/-- `maxInvCriticalOrder k` (`m_k`): for `k ≥ 1`, the maximum number of vertices of a
`k`-inversion-critical tournament (well-defined via `invCritical_order_le` and
`[C_3]_k ∈ IC_k`). Set to `0` by convention at `k = 0` (matching the conventional empty
`IC_0` on nonempty tournaments; note that the internal helper `Basic.IsInvCritical 0` uses
truncated `ℕ` subtraction `0 - 1 = 0`, so the maximum-order theorems apply only for `1 ≤ k`). -/
noncomputable def maxInvCriticalOrder (k : ℕ) : ℕ := by
  classical
  exact if hk : 1 ≤ k then
    ((Finset.range (2 ^ (k - 1 + 3 * 4 ^ (k - 1)) + 2)).filter
      (ExistsInvCriticalOfOrder k)).max'
      ⟨3 * k, Finset.mem_filter.2
        ⟨Finset.mem_range.2 (existsInvCriticalOfOrder_bdd hk ⟨dijoinC3 k, isInvCritical_dijoinC3 hk⟩),
         ⟨dijoinC3 k, isInvCritical_dijoinC3 hk⟩⟩⟩
  else 0

/-- `maxBoundOrder k`: the maximum number of vertices of a bound of `I_k`
(Pouzet–Si Kaddour–Thatte DMTCS 2022 Question 3.4). -/
noncomputable def maxBoundOrder (k : ℕ) : ℕ := by
  classical
  exact ((Finset.range (2 ^ (k + 3 * 4 ^ k) + 2)).filter
    (ExistsBoundOfOrder k)).max'
    ⟨3 * (k + 1), Finset.mem_filter.2
      ⟨Finset.mem_range.2 (existsBoundOfOrder_bdd ⟨dijoinC3 (k + 1), isBound_dijoinC3_succ k⟩),
       ⟨dijoinC3 (k + 1), isBound_dijoinC3_succ k⟩⟩⟩

theorem exists_invCritical_of_maxInvCriticalOrder {k : ℕ} (hk : 1 ≤ k) :
    ExistsInvCriticalOfOrder k (maxInvCriticalOrder k) := by
  classical
  unfold maxInvCriticalOrder
  simp only [hk, ↓reduceDIte]
  exact (Finset.mem_filter.1 (Finset.max'_mem _ _)).2

theorem card_le_maxInvCriticalOrder {V : Type*} [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    (T : Tournament V) (hC : IsInvCritical k T) :
    Fintype.card V ≤ maxInvCriticalOrder k := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hC' : IsInvCritical k (T.reindex e) := (IsInvCritical.iso (T.reindexIso e)).1 hC
  have hex : ExistsInvCriticalOfOrder k (Fintype.card V) := ⟨T.reindex e, hC'⟩
  unfold maxInvCriticalOrder
  simp only [hk, ↓reduceDIte]
  exact Finset.le_max' _ (Fintype.card V)
    (Finset.mem_filter.2 ⟨Finset.mem_range.2 (existsInvCriticalOfOrder_bdd hk hex), hex⟩)

theorem maxInvCriticalOrder_le_iff {k M : ℕ} (hk : 1 ≤ k) :
    maxInvCriticalOrder k ≤ M ↔
      ∀ n, ∀ T : Tournament (Fin n), IsInvCritical k T → n ≤ M := by
  constructor
  · intro hle n T hC
    have h := card_le_maxInvCriticalOrder hk T hC
    rw [Fintype.card_fin] at h
    exact le_trans h hle
  · intro hall
    obtain ⟨T, hC⟩ := exists_invCritical_of_maxInvCriticalOrder hk
    exact hall (maxInvCriticalOrder k) T hC

theorem maxInvCriticalOrder_eq_iff {k M : ℕ} (hk : 1 ≤ k) :
    maxInvCriticalOrder k = M ↔
      (∃ T : Tournament (Fin M), IsInvCritical k T) ∧
      (∀ n, ∀ T : Tournament (Fin n), IsInvCritical k T → n ≤ M) := by
  constructor
  · intro heq
    subst heq
    exact ⟨exists_invCritical_of_maxInvCriticalOrder hk, (maxInvCriticalOrder_le_iff hk).1 le_rfl⟩
  · rintro ⟨⟨T, hC⟩, hupper⟩
    apply le_antisymm
    · exact (maxInvCriticalOrder_le_iff hk).2 hupper
    · have h := card_le_maxInvCriticalOrder hk T hC
      simpa using h

theorem exists_bound_of_maxBoundOrder (k : ℕ) :
    ExistsBoundOfOrder k (maxBoundOrder k) := by
  classical
  unfold maxBoundOrder
  exact (Finset.mem_filter.1 (Finset.max'_mem _ _)).2

theorem card_le_maxBoundOrder {V : Type*} [Fintype V] (k : ℕ)
    (T : Tournament V) (hB : IsBound k T) :
    Fintype.card V ≤ maxBoundOrder k := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hB' : IsBound k (T.reindex e) := (IsBound.iso (T.reindexIso e)).1 hB
  have hex : ExistsBoundOfOrder k (Fintype.card V) := ⟨T.reindex e, hB'⟩
  unfold maxBoundOrder
  exact Finset.le_max' _ (Fintype.card V)
    (Finset.mem_filter.2 ⟨Finset.mem_range.2 (existsBoundOfOrder_bdd hex), hex⟩)

theorem maxBoundOrder_le_iff (k M : ℕ) :
    maxBoundOrder k ≤ M ↔ ∀ n, ∀ T : Tournament (Fin n), IsBound k T → n ≤ M := by
  constructor
  · intro hle n T hB
    have h := card_le_maxBoundOrder k T hB
    rw [Fintype.card_fin] at h
    exact le_trans h hle
  · intro hall
    obtain ⟨T, hB⟩ := exists_bound_of_maxBoundOrder k
    exact hall (maxBoundOrder k) T hB

theorem maxInvCriticalOrder_le_maxBoundOrder (k : ℕ) :
    maxInvCriticalOrder (k + 1) ≤ maxBoundOrder k := by
  obtain ⟨T, hC⟩ := exists_invCritical_of_maxInvCriticalOrder (k := k + 1) (by omega)
  have h := card_le_maxBoundOrder k T (by simpa using hC.isBound (by omega))
  simpa using h

/-- **Unconditional All-`k` Sandwich Theorem:**
For every `k ≥ 1`, `3 * k ≤ m_k ≤ 2 ^ (k - 1 + 3 * 4 ^ (k - 1)) + 1`. -/
theorem maxInvCriticalOrder_sandwich {k : ℕ} (hk : 1 ≤ k) :
    3 * k ≤ maxInvCriticalOrder k ∧
    maxInvCriticalOrder k ≤ 2 ^ (k - 1 + 3 * 4 ^ (k - 1)) + 1 := by
  constructor
  · have h := card_le_maxInvCriticalOrder hk (dijoinC3 k) (isInvCritical_dijoinC3 hk)
    simpa using h
  · rw [maxInvCriticalOrder_le_iff hk]
    intro n T hC
    have h := invCritical_order_le hk T hC
    simpa using h

/-- Unconditional sandwich for Pouzet–Si Kaddour–Thatte Question 3.4 (`maxBoundOrder k`). -/
theorem maxBoundOrder_sandwich (k : ℕ) :
    3 * (k + 1) ≤ maxBoundOrder k ∧ maxBoundOrder k ≤ 2 ^ (k + 3 * 4 ^ k) + 1 := by
  constructor
  · have h := card_le_maxBoundOrder k (dijoinC3 (k + 1)) (isBound_dijoinC3_succ k)
    simpa using h
  · rw [maxBoundOrder_le_iff]
    intro n T hB
    have h := bound_order_le k T hB
    simpa using h

/-- Concrete unconditional sandwich at `k = 3`: `9 ≤ m_3 ≤ 2 ^ 50 + 1`. -/
theorem maxInvCriticalOrder_three_sandwich :
    9 ≤ maxInvCriticalOrder 3 ∧ maxInvCriticalOrder 3 ≤ 2 ^ 50 + 1 := by
  simpa using maxInvCriticalOrder_sandwich (k := 3) (by omega)

/-- Concrete unconditional sandwich at `k = 4`: `12 ≤ m_4 ≤ 2 ^ 195 + 1`. -/
theorem maxInvCriticalOrder_four_sandwich :
    12 ≤ maxInvCriticalOrder 4 ∧ maxInvCriticalOrder 4 ≤ 2 ^ 195 + 1 := by
  simpa using maxInvCriticalOrder_sandwich (k := 4) (by omega)

end InversionCriticalM3
