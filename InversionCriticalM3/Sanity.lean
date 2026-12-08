/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import InversionCriticalM3

import Mathlib.Tactic

set_option autoImplicit false

@[expose] public section

/-!
# Sanity tests for the frozen statements

Positive and negative tests for every definition of `Challenge.lean`, and a
non-vacuity witness (`∃ binders, True`) for every compared theorem with hypotheses: each
witness exhibits concrete values satisfying all of the theorem's hypotheses at once.
-/

namespace InversionCriticalM3.Statement.SanityTests

/-! ## Basic facts reused below -/

theorem t10_isTournament : IsTournament T10 :=
  isTournament_ofBackArcs 10 _

theorem c3_isTournament : IsTournament C3 :=
  isTournament_ofBackArcs 3 _

theorem v5_isTournament : IsTournament V5 :=
  isTournament_ofBackArcs 5 _

theorem t10_isBound : IsBound 2 T10 :=
  isBound_of_isCritical 2 T10 t10_isTournament isCritical_T10

theorem t10_not_isBound_three : ¬ IsBound 3 T10 :=
  fun h => h.1 isCritical_T10.1.1

theorem c3_isBound : IsBound 0 C3 :=
  isBound_of_isCritical 0 C3 c3_isTournament isCritical_C3

theorem v5_isBound : IsBound 1 V5 :=
  isBound_of_isCritical 1 V5 v5_isTournament isCritical_V5

/-! ## Definition tests -/

theorem isTournament_neg : ¬ IsTournament (fun _ _ : Fin 1 => True) :=
  fun h => h.1 0 trivial

theorem reverseIn_pos : reverseIn C3 (fun _ => true) 1 0 :=
  show C3 0 1 by decide

theorem reverseIn_neg : ¬ reverseIn C3 (fun _ => true) 0 1 :=
  show ¬ C3 1 0 by decide

theorem reverseAll_pos : reverseAll C3 (fun i : Fin 0 => Fin.elim0 i) = C3 := by
  simp [reverseAll]

theorem noCycle_pos : NoCycle (fun _ _ : Fin 2 => False) :=
  fun _ h => by cases h <;> assumption

theorem noCycle_neg : ¬ NoCycle C3 := fun h =>
  h 0 (Relation.TransGen.tail (Relation.TransGen.tail
    (Relation.TransGen.single (by decide : C3 0 1)) (by decide : C3 1 2)) (by decide : C3 2 0))

theorem reverseAll_neg : ¬ NoCycle (reverseAll C3 (fun i : Fin 0 => Fin.elim0 i)) := by
  rw [reverseAll_pos]
  exact noCycle_neg

theorem invLe_pos : InvLe C3 1 :=
  isCritical_C3.1.1

theorem invLe_neg : ¬ InvLe T10 2 :=
  T10_not_induced_nine.1

theorem invEq_pos : InvEq T10 3 :=
  isCritical_T10.1

theorem invEq_neg : ¬ InvEq C3 0 :=
  fun h => isCritical_C3.1.2 0 Nat.zero_lt_one h.1

theorem deleteVertex_pos : deleteVertex C3 0 ⟨1, by decide⟩ ⟨2, by decide⟩ :=
  show C3 1 2 by decide

theorem deleteVertex_neg : ¬ deleteVertex C3 0 ⟨2, by decide⟩ ⟨1, by decide⟩ :=
  show ¬ C3 2 1 by decide

theorem induced_pos : induced C3 Finset.univ ⟨1, Finset.mem_univ 1⟩ ⟨2, Finset.mem_univ 2⟩ :=
  show C3 1 2 by decide

theorem induced_neg : ¬ induced C3 Finset.univ ⟨2, Finset.mem_univ 2⟩ ⟨1, Finset.mem_univ 1⟩ :=
  show ¬ C3 2 1 by decide

theorem isCritical_pos : IsCritical 3 T10 :=
  isCritical_T10

theorem isCritical_neg : ¬ IsCritical 2 T10 :=
  fun h => T10_not_induced_nine.1 h.1.1

theorem isBound_pos : IsBound 2 T10 :=
  t10_isBound

theorem isBound_neg : ¬ IsBound 3 T10 :=
  t10_not_isBound_three

theorem backArcAdj_pos : backArcAdj 3 [(2, 0)] 2 0 = true := by
  decide

theorem backArcAdj_neg : backArcAdj 3 [(2, 0)] 0 2 ≠ true := by
  decide

theorem ofBackArcs_pos : ofBackArcs 3 [(2, 0)] 2 0 := by
  decide

theorem ofBackArcs_neg : ¬ ofBackArcs 3 [] 2 0 := by
  decide

theorem c3_pos : C3 2 0 := by
  decide

theorem c3_neg : ¬ C3 0 2 := by
  decide

theorem v5_pos : V5 3 0 := by
  decide

theorem v5_neg : ¬ V5 0 3 := by
  decide

theorem t10_pos : T10 5 0 := by
  decide

theorem t10_neg : ¬ T10 0 5 := by
  decide

theorem t13_pos : T13 12 8 := by
  decide

theorem t13_neg : ¬ T13 8 12 := by
  decide

theorem dijoin_pos : dijoin C3 T10 (.inl 0) (.inr 0) :=
  show True from trivial

theorem dijoin_neg : ¬ dijoin C3 T10 (.inr 0) (.inl 0) :=
  show ¬ False from id

theorem dijoinPow_pos : dijoinPow C3 2 (0, 2) (1, 0) := by
  unfold dijoinPow
  decide

theorem dijoinPow_neg : ¬ dijoinPow C3 2 (1, 0) (0, 2) := by
  unfold dijoinPow
  decide

theorem parityDot_pos : parityDot (fun _ : Fin 2 => true) (fun _ => true) = false := by
  decide

theorem parityDot_neg : parityDot (fun _ : Fin 1 => true) (fun _ => true) ≠ false := by
  decide

theorem wordTournament_pos :
    wordTournament [((fun _ : Fin 1 => true), true)] none (some 0) := by
  simp [wordTournament]

theorem wordTournament_neg :
    ¬ wordTournament [((fun _ : Fin 1 => true), true)] (some 0) none := by
  simp [wordTournament]

theorem isMinNonWord_pos : ∃ W : List ((Fin 1 → Bool) × Bool), IsMinNonWord W :=
  Bridge.exists_minNonWord_one

theorem isMinNonWord_neg : ¬ IsMinNonWord ([] : List ((Fin 1 → Bool) × Bool)) :=
  fun h => h.1 (Bridge.wordTournament_nil_invLe 1)

theorem censusBound_pos : CensusBound 1 5 :=
  censusBound_one

theorem censusBound_neg : ¬ CensusBound 1 4 := fun h => by
  obtain ⟨T, hT, hB⟩ := maxBound_one.1
  have := census_card_le 1 4 h T hT hB
  simp at this

theorem isDecycling_pos : ∃ A : Matrix (Fin 3) (Fin 3) (ZMod 2), IsDecycling C3 A := by
  obtain ⟨A, hA⟩ := exists_isBadDecycling_C3
  exact ⟨A, hA.1⟩

theorem isDecycling_neg : ¬ IsDecycling C3 0 := by
  rintro ⟨-, h⟩
  have e : ∀ x y : Fin 3, C3 x y →
      ((0 : Matrix (Fin 3) (Fin 3) (ZMod 2)) x y = 1 ∧ C3 y x) ∨
        ((0 : Matrix (Fin 3) (Fin 3) (ZMod 2)) x y ≠ 1 ∧ C3 x y) :=
    fun x y hxy => Or.inr ⟨by simp, hxy⟩
  exact h 0 (Relation.TransGen.tail (Relation.TransGen.tail
    (Relation.TransGen.single (e 0 1 (by decide))) (e 1 2 (by decide))) (e 2 0 (by decide)))

theorem tmrLe_pos : TmrLe T10 2 :=
  T10_tmrEq.1

theorem tmrLe_neg : ¬ TmrLe T10 1 :=
  T10_tmrEq.2 1 (by decide)

theorem tmrEq_pos : TmrEq T10 2 :=
  T10_tmrEq

theorem tmrEq_neg : ¬ TmrEq T10 3 :=
  fun h => h.2 2 (by decide) T10_tmrEq.1

theorem propertyZ_pos : PropertyZ T10 :=
  T10_propertyZ

theorem propertyZ_neg : ¬ PropertyZ C3 :=
  Bridge.not_propertyZ_C3

theorem isBadDecycling_pos : ∃ A : Matrix (Fin 3) (Fin 3) (ZMod 2), IsBadDecycling C3 A :=
  exists_isBadDecycling_C3

theorem isBadDecycling_neg : ¬ IsBadDecycling T10 0 :=
  T10_no_bad_decycling 0

/-! ## Non-vacuity witnesses: all hypotheses of each compared theorem hold together -/

theorem isTournament_ofBackArcs_nonvacuous : ∃ (n : ℕ) (B : List (ℕ × ℕ)), True :=
  ⟨0, [], trivial⟩

theorem isTournament_dijoin_nonvacuous :
    ∃ (V₁ V₂ : Type) (T₁ : V₁ → V₁ → Prop) (T₂ : V₂ → V₂ → Prop)
      (_ : IsTournament T₁) (_ : IsTournament T₂), True :=
  ⟨Fin 3, Fin 10, C3, T10, c3_isTournament, t10_isTournament, trivial⟩

theorem isTournament_dijoinPow_nonvacuous :
    ∃ (V : Type) (T : V → V → Prop) (_ : IsTournament T) (j : ℕ), True :=
  ⟨Fin 3, C3, c3_isTournament, 2, trivial⟩

theorem invLe_add_two_of_isBound_nonvacuous :
    ∃ (V : Type) (k : ℕ) (T : V → V → Prop) (_ : IsTournament T) (_ : IsBound k T), True :=
  ⟨Fin 10, 2, T10, t10_isTournament, t10_isBound, trivial⟩

theorem card_le_of_isBound_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (k : ℕ) (T : V → V → Prop) (_ : IsTournament T)
      (_ : IsBound k T), True :=
  ⟨Fin 10, inferInstance, 2, T10, t10_isTournament, t10_isBound, trivial⟩

theorem isBound_of_isCritical_nonvacuous :
    ∃ (V : Type) (k : ℕ) (T : V → V → Prop) (_ : IsTournament T)
      (_ : IsCritical (k + 1) T), True :=
  ⟨Fin 10, 2, T10, t10_isTournament, isCritical_T10, trivial⟩

theorem card_le_of_isCritical_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (k : ℕ) (T : V → V → Prop) (_ : IsTournament T)
      (_ : IsCritical (k + 1) T), True :=
  ⟨Fin 10, inferInstance, 2, T10, t10_isTournament, isCritical_T10, trivial⟩

theorem invLe_iff_induced_small_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (k : ℕ) (T : V → V → Prop) (_ : IsTournament T), True :=
  ⟨Fin 3, inferInstance, 0, C3, c3_isTournament, trivial⟩

theorem isCritical_dijoinPow_C3_nonvacuous : ∃ (k : ℕ) (_ : 1 ≤ k), True :=
  ⟨1, le_rfl, trivial⟩

theorem exists_critical_three_mul_nonvacuous : ∃ (k : ℕ) (_ : 1 ≤ k), True :=
  ⟨1, le_rfl, trivial⟩

theorem exists_bound_three_mul_add_three_nonvacuous : ∃ (k : ℕ), True :=
  ⟨0, trivial⟩

theorem iso_C3_of_isBound_zero_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (T : V → V → Prop) (_ : IsTournament T) (_ : IsBound 0 T),
      True :=
  ⟨Fin 3, inferInstance, C3, c3_isTournament, c3_isBound, trivial⟩

theorem card_le_six_of_isBound_one_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (T : V → V → Prop) (_ : IsTournament T) (_ : IsBound 1 T),
      True :=
  ⟨Fin 5, inferInstance, V5, v5_isTournament, v5_isBound, trivial⟩

theorem invLe_zero_iff_induced_le_three_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (T : V → V → Prop) (_ : IsTournament T), True :=
  ⟨Fin 3, inferInstance, C3, c3_isTournament, trivial⟩

theorem invLe_one_iff_induced_le_six_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (T : V → V → Prop) (_ : IsTournament T), True :=
  ⟨Fin 5, inferInstance, V5, v5_isTournament, trivial⟩

theorem censusBound_one_nonvacuous :
    ∃ (W : List ((Fin 1 → Bool) × Bool)) (_ : IsMinNonWord W), True := by
  obtain ⟨W, hW⟩ := Bridge.exists_minNonWord_one
  exact ⟨W, hW, trivial⟩

theorem conj11_invLe_three_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (T : V → V → Prop) (_ : IsTournament T)
      (_ : InvLe T 3), True :=
  ⟨Fin 10, inferInstance, inferInstance, T10, t10_isTournament, isCritical_T10.1.1, trivial⟩

theorem invEq_T10_delete_nonvacuous : ∃ (v : Fin 10), True :=
  ⟨0, trivial⟩

theorem T10_automorphism_trivial_nonvacuous :
    ∃ (e : Fin 10 ≃ Fin 10) (_ : ∀ x y, T10 x y ↔ T10 (e x) (e y)), True :=
  ⟨Equiv.refl _, fun _ _ => Iff.rfl, trivial⟩

theorem T10_indecomposable_nonvacuous :
    ∃ (S : Finset (Fin 10)) (_ : ∀ x, x ∉ S → (∀ s ∈ S, T10 x s) ∨ (∀ s ∈ S, T10 s x)), True :=
  ⟨∅, fun _ _ => Or.inl (by simp), trivial⟩

theorem census_card_le_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (k b : ℕ) (_ : CensusBound k b) (T : V → V → Prop)
      (_ : IsTournament T) (_ : IsBound k T), True :=
  ⟨Fin 5, inferInstance, 1, 5, censusBound_one, V5, v5_isTournament, v5_isBound, trivial⟩

theorem census_isCritical_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (k b : ℕ) (_ : CensusBound k b) (T : V → V → Prop)
      (_ : IsTournament T) (_ : IsBound k T), True :=
  ⟨Fin 5, inferInstance, 1, 5, censusBound_one, V5, v5_isTournament, v5_isBound, trivial⟩

theorem census_maxCritical_nonvacuous :
    ∃ (k b : ℕ) (_ : CensusBound k b) (T : Fin (b + 1) → Fin (b + 1) → Prop)
      (_ : IsTournament T) (_ : IsCritical (k + 1) T), True := by
  obtain ⟨T, hT, hc⟩ := maxCritical_two.1
  exact ⟨1, 5, censusBound_one, T, hT, hc, trivial⟩

theorem census_maxBound_nonvacuous :
    ∃ (k b : ℕ) (_ : CensusBound k b) (T : Fin (b + 1) → Fin (b + 1) → Prop)
      (_ : IsTournament T) (_ : IsBound k T), True := by
  obtain ⟨T, hT, hB⟩ := maxBound_one.1
  exact ⟨1, 5, censusBound_one, T, hT, hB, trivial⟩

theorem census_invLe_iff_induced_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (k b : ℕ) (_ : CensusBound k b) (T : V → V → Prop)
      (_ : IsTournament T), True :=
  ⟨Fin 3, inferInstance, 1, 5, censusBound_one, C3, c3_isTournament, trivial⟩

theorem census_invLe_iff_no_critical_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (k b : ℕ) (_ : CensusBound k b) (T : V → V → Prop)
      (_ : IsTournament T), True :=
  ⟨Fin 3, inferInstance, 1, 5, censusBound_one, C3, c3_isTournament, trivial⟩

theorem conj11_iff_boundsExact_nonvacuous : ∃ (k : ℕ), True :=
  ⟨0, trivial⟩

theorem boundsExact_iff_noCritical_nonvacuous : ∃ (k : ℕ), True :=
  ⟨0, trivial⟩

theorem boundsExact_one_nonvacuous :
    ∃ (j : ℕ) (_ : j ≤ 1) (n : ℕ) (T : Fin n → Fin n → Prop) (_ : IsTournament T)
      (_ : IsBound j T), True :=
  ⟨0, Nat.zero_le 1, 3, C3, c3_isTournament, c3_isBound, trivial⟩

theorem card_le_of_isCritical_or_succ_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (k : ℕ) (T : V → V → Prop) (_ : IsTournament T)
      (_ : IsCritical k T ∨ IsCritical (k + 1) T), True :=
  ⟨Fin 10, inferInstance, 3, T10, t10_isTournament, Or.inl isCritical_T10, trivial⟩

theorem T10_propertyZ_nonvacuous :
    ∃ (M : Matrix (Fin 10) (Fin 10) (ZMod 2)) (_ : IsDecycling T10 M)
      (_ : ∀ s, s < M.rank → ¬ TmrLe T10 s) (v : Fin 10), True := by
  obtain ⟨M, hM, hr⟩ := T10_tmrEq.1
  exact ⟨M, hM, fun s hs => T10_tmrEq.2 s (by omega), 0, trivial⟩

theorem T10_no_bad_decycling_nonvacuous : ∃ (A : Matrix (Fin 10) (Fin 10) (ZMod 2)), True :=
  ⟨0, trivial⟩

theorem invLe_two_of_isBadDecycling_nonvacuous :
    ∃ (V : Type) (O : V → V → Prop) (_ : IsTournament O) (A : Matrix V V (ZMod 2))
      (_ : IsBadDecycling O A), True := by
  obtain ⟨A, hA⟩ := exists_isBadDecycling_C3
  exact ⟨Fin 3, C3, c3_isTournament, A, hA, trivial⟩

theorem dijoin_tmr_propertyZ_nonvacuous :
    ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (O : V → V → Prop) (P : W → W → Prop)
      (_ : IsTournament O) (_ : IsTournament P) (r : ℕ) (_ : TmrEq O 2) (_ : ¬ InvLe O 2)
      (_ : TmrEq P r) (_ : PropertyZ P), True :=
  ⟨Fin 10, Fin 10, inferInstance, inferInstance, T10, T10, t10_isTournament, t10_isTournament,
    2, T10_tmrEq, T10_not_induced_nine.1, T10_tmrEq, T10_propertyZ, trivial⟩

theorem tmrEq_dijoinPow_T10_nonvacuous : ∃ (j : ℕ) (_ : 1 ≤ j), True :=
  ⟨1, le_rfl, trivial⟩

theorem propertyZ_dijoinPow_T10_nonvacuous :
    ∃ (j : ℕ) (_ : 1 ≤ j) (M : Matrix (Fin j × Fin 10) (Fin j × Fin 10) (ZMod 2))
      (_ : IsDecycling (dijoinPow T10 j) M)
      (_ : ∀ s, s < M.rank → ¬ TmrLe (dijoinPow T10 j) s) (v : Fin j × Fin 10), True := by
  obtain ⟨M, hM, hr⟩ := (tmrEq_dijoinPow_T10 1 le_rfl).1
  exact ⟨1, le_rfl, M, hM, fun s hs => (tmrEq_dijoinPow_T10 1 le_rfl).2 s (by omega),
    (0, 0), trivial⟩

theorem isCritical_dijoinPow_T10_nonvacuous : ∃ (j : ℕ) (_ : 1 ≤ j), True :=
  ⟨1, le_rfl, trivial⟩

theorem invEq_dijoinPow_T10_delete_nonvacuous :
    ∃ (j : ℕ) (_ : 1 ≤ j) (v : Fin j × Fin 10), True :=
  ⟨1, le_rfl, (0, 0), trivial⟩

theorem exists_critical_ten_mul_nonvacuous : ∃ (j : ℕ) (_ : 1 ≤ j), True :=
  ⟨1, le_rfl, trivial⟩

theorem exists_bound_ten_mul_nonvacuous : ∃ (j : ℕ) (_ : 1 ≤ j), True :=
  ⟨1, le_rfl, trivial⟩

theorem T13_restrict_T10_nonvacuous : ∃ (x y : Fin 10), True :=
  ⟨0, 0, trivial⟩

theorem isCritical_dijoin_T13_nonvacuous : ∃ (m : ℕ), True :=
  ⟨0, trivial⟩

theorem exists_critical_three_mul_add_one_nonvacuous : ∃ (k : ℕ) (_ : 4 ≤ k), True :=
  ⟨4, le_rfl, trivial⟩

theorem exists_bound_three_mul_add_four_nonvacuous : ∃ (k : ℕ) (_ : 3 ≤ k), True :=
  ⟨3, le_rfl, trivial⟩

/-! ## Headline instances -/

/-- `m_3 ≥ 10`, unconditionally: `T₁₀` is a 3-inversion-critical tournament. -/
theorem ten_le_m3 :
    10 ∈ {n | ∃ T : Fin n → Fin n → Prop, IsTournament T ∧ IsCritical 3 T} :=
  ⟨T10, t10_isTournament, isCritical_T10⟩

theorem T10_delete_tmrEq_nonvacuous : ∃ (v : Fin 10), True :=
  ⟨0, trivial⟩

theorem census_maxCritical_or_pred_nonvacuous :
    ∃ (k b : ℕ) (_ : CensusBound k b)
      (_ : ∀ n (T : Fin n → Fin n → Prop), IsTournament T → IsCritical k T → n ≤ b + 1)
      (T : Fin (b + 1) → Fin (b + 1) → Prop) (_ : IsTournament T) (_ : IsCritical (k + 1) T),
      True := by
  obtain ⟨T, hT, hc⟩ := maxCritical_two.1
  exact ⟨1, 5, censusBound_one,
    fun n R hR hR1 => le_trans (maxCritical_one.2 ⟨R, hR, hR1⟩) (by decide),
    T, hT, hc, trivial⟩

theorem census_conj11_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (k b : ℕ)
      (_ : ∀ j, j < k → ∀ n (T : Fin n → Fin n → Prop), IsTournament T → IsBound j T →
        InvEq T (j + 1))
      (_ : CensusBound k b) (T : V → V → Prop) (_ : IsTournament T) (_ : InvLe T (k + 2)),
      True :=
  ⟨Fin 10, inferInstance, inferInstance, 1, 5, fun j hj => boundsExact_one j (by omega),
    censusBound_one, T10, t10_isTournament, isCritical_T10.1.1, trivial⟩

theorem isCritical_dijoinPow_of_tmr_two_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (O : V → V → Prop) (_ : IsTournament O)
      (_ : TmrEq O 2) (_ : IsCritical 3 O) (_ : ∀ w, InvEq (deleteVertex O w) 2)
      (j : ℕ) (_ : 1 ≤ j), True :=
  ⟨Fin 10, inferInstance, T10, t10_isTournament, T10_tmrEq, isCritical_T10, invEq_T10_delete,
    1, le_rfl, trivial⟩

theorem invEq_T13_delete_nonvacuous : ∃ (v : Fin 13), True :=
  ⟨0, trivial⟩

/-- `m_3 = 10` from the `L_2` census at length 9. -/
theorem m3_eq_ten_of_census (hC : CensusBound 2 9) :
    IsGreatest {n | ∃ T : Fin n → Fin n → Prop, IsTournament T ∧ IsCritical 3 T} 10 :=
  census_maxCritical 2 9 hC T10 t10_isTournament isCritical_T10

/-- `p(2) = max(m_2, m_3) = 10` from the `L_2` census at length 9. -/
theorem aubianP_two_eq_ten_of_census (hC : CensusBound 2 9) :
    IsGreatest {n | ∃ T : Fin n → Fin n → Prop, IsTournament T ∧
      (IsCritical 2 T ∨ IsCritical 3 T)} 10 :=
  census_maxCritical_or_pred 2 9 hC
    (fun n R hR hR2 => le_trans (maxCritical_two.2 ⟨R, hR, hR2⟩) (by decide))
    T10 t10_isTournament isCritical_T10

/-- Conjecture 8.10 (arXiv Conjecture 11) for `inv(T) ≤ 4` from the `L_2` census at length 9. -/
theorem conj11_invLe_four_of_census {V : Type} [Fintype V] [Nonempty V]
    (hC : CensusBound 2 9) (T : V → V → Prop) (hT : IsTournament T) (h4 : InvLe T 4) :
    ∃ v, ∀ j, InvLe (deleteVertex T v) j → InvLe T (j + 1) :=
  census_conj11 2 9 (fun j hj => boundsExact_one j (by omega)) hC T hT h4

end InversionCriticalM3.Statement.SanityTests
