/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import InversionCriticalM3.Statements
public import InversionCriticalM3.Basic
public import InversionCriticalM3.WordEncoding
public import InversionCriticalM3.UpperBound
public import InversionCriticalM3.DijoinLowerBound
public import InversionCriticalM3.SmallCasesAndT10
public import InversionCriticalM3.K1Automaton
public import InversionCriticalM3.ExactM3Bridge
public import InversionCriticalM3.DecyclingMatrix
public import InversionCriticalM3.R22JoinLowerBound
public import InversionCriticalM3.T13Critical

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Main theorems in the statement layer

The bridge lemmas translate between the library's `Tournament` structure and the
relation-based statement layer of `InversionCriticalM3.Statements`; the second part
proves every compared theorem of `Challenge.lean` under the same name and type.
-/

@[expose] public section

namespace InversionCriticalM3.Bridge

/-! ## Library tournaments and statement-layer relations -/

/-- A relation satisfying `Statement.IsTournament`, as a library tournament. -/
def toTour {V : Type} (R : V → V → Prop) (h : Statement.IsTournament R) : Tournament V :=
  ⟨R, h.1, h.2.1, h.2.2⟩

theorem isTournament_edge {V : Type} (T : Tournament V) : Statement.IsTournament T.edge :=
  ⟨T.irrefl, T.asymm, T.total⟩

theorem foldl_edge {V : Type} (L : List (V → Bool)) (T : Tournament V) :
    (L.foldl invertSet T).edge = L.foldl Statement.reverseIn T.edge := by
  induction L generalizing T with
  | nil => rfl
  | cons X L ih => exact ih (invertSet T X)

theorem invertMany_edge {V : Type} {k : ℕ} (T : Tournament V) (X : Fin k → V → Bool) :
    (invertMany T X).edge = Statement.reverseAll T.edge X :=
  foldl_edge (List.ofFn X) T

theorem invLe_iff {V : Type} (T : Tournament V) (k : ℕ) :
    Statement.InvLe T.edge k ↔ HasInvLe T k := by
  unfold Statement.InvLe HasInvLe IsAcyclic Statement.NoCycle
  simp only [invertMany_edge]

theorem invLe_iff' {V : Type} (R : V → V → Prop) (h : Statement.IsTournament R) (k : ℕ) :
    Statement.InvLe R k ↔ HasInvLe (toTour R h) k :=
  invLe_iff (toTour R h) k

theorem invLe_delete_iff {V : Type} (T : Tournament V) (v : V) (k : ℕ) :
    Statement.InvLe (Statement.deleteVertex T.edge v) k ↔ HasInvLe (T.delete v) k :=
  invLe_iff (T.delete v) k

theorem invLe_induced_iff {V : Type} (T : Tournament V) (S : Finset V) (k : ℕ) :
    Statement.InvLe (Statement.induced T.edge S) k ↔ HasInvLe (T.induceFinset S) k :=
  invLe_iff (T.induceFinset S) k

theorem isBound_iff {V : Type} (T : Tournament V) (k : ℕ) :
    Statement.IsBound k T.edge ↔ IsBound k T :=
  and_congr (not_congr (invLe_iff T k)) (forall_congr' fun v => invLe_delete_iff T v k)

theorem isBound_iff' {V : Type} (R : V → V → Prop) (h : Statement.IsTournament R) (k : ℕ) :
    Statement.IsBound k R ↔ IsBound k (toTour R h) :=
  isBound_iff (toTour R h) k

theorem invEq_iff {V : Type} [Fintype V] (T : Tournament V) (k : ℕ) :
    Statement.InvEq T.edge k ↔ invNum T = k := by
  unfold Statement.InvEq
  simp only [invLe_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact le_antisymm ((invNum_le_iff T k).2 h1)
      (not_lt.1 fun hlt => h2 _ hlt (invNum_spec T))
  · rintro rfl
    exact ⟨invNum_spec T, fun j hj hJ => absurd ((invNum_le_iff T j).2 hJ) (by omega)⟩

theorem invEq_iff' {V : Type} [Fintype V] (R : V → V → Prop) (h : Statement.IsTournament R)
    (k : ℕ) : Statement.InvEq R k ↔ invNum (toTour R h) = k :=
  invEq_iff (toTour R h) k

theorem isCritical_iff {V : Type} [Fintype V] {k : ℕ} (hk : 1 ≤ k) (T : Tournament V) :
    Statement.IsCritical k T.edge ↔ IsInvCritical k T := by
  unfold Statement.IsCritical IsInvCritical
  rw [invEq_iff]
  refine and_congr Iff.rfl (forall_congr' fun v => ?_)
  constructor
  · rintro ⟨j, hj, h⟩
    exact ((invLe_delete_iff T v j).1 h).mono (by omega)
  · intro h
    exact ⟨k - 1, by omega, (invLe_delete_iff T v (k - 1)).2 h⟩

theorem isCritical_iff' {V : Type} [Fintype V] {k : ℕ} (hk : 1 ≤ k) (R : V → V → Prop)
    (h : Statement.IsTournament R) :
    Statement.IsCritical k R ↔ IsInvCritical k (toTour R h) :=
  isCritical_iff hk (toTour R h)

/-! ## Transport along vertex bijections -/

theorem isCritical_of_iso {V W : Type} [Fintype V] [Fintype W] {k : ℕ} (hk : 1 ≤ k)
    {R : V → V → Prop} (e : V ≃ W) (T : Tournament W)
    (he : ∀ x y, R x y ↔ T.edge (e x) (e y)) (hT : IsInvCritical k T) :
    Statement.IsCritical k R := by
  have hR : R = (T.comap e e.injective).edge :=
    funext fun x => funext fun y => propext (he x y)
  rw [hR, isCritical_iff hk]
  exact (IsInvCritical.iso (⟨e, fun _ _ => Iff.rfl⟩ : Iso (T.comap e e.injective) T)).2 hT

theorem exists_critical_fin {V : Type} [Fintype V] {k n : ℕ} (hk : 1 ≤ k) (T : Tournament V)
    (e : V ≃ Fin n) (hT : IsInvCritical k T) :
    ∃ R : Fin n → Fin n → Prop, Statement.IsTournament R ∧ Statement.IsCritical k R :=
  ⟨(T.reindex e).edge, isTournament_edge _,
    (isCritical_iff hk (T.reindex e)).2 ((IsInvCritical.iso (T.reindexIso e)).1 hT)⟩

theorem exists_bound_fin {V : Type} {k n : ℕ} (T : Tournament V) (e : V ≃ Fin n)
    (hT : IsBound k T) :
    ∃ R : Fin n → Fin n → Prop, Statement.IsTournament R ∧ Statement.IsBound k R :=
  ⟨(T.reindex e).edge, isTournament_edge _,
    (isBound_iff (T.reindex e) k).2 ((IsBound.iso (T.reindexIso e)).1 hT)⟩

theorem isGreatest_critical_of_eq {k M : ℕ} (hk : 1 ≤ k) (h : maxInvCriticalOrder k = M) :
    IsGreatest {n | ∃ T : Fin n → Fin n → Prop, Statement.IsTournament T ∧
      Statement.IsCritical k T} M := by
  subst h
  obtain ⟨T, hT⟩ := exists_invCritical_of_maxInvCriticalOrder hk
  refine ⟨⟨T.edge, isTournament_edge T, (isCritical_iff hk T).2 hT⟩, ?_⟩
  rintro n ⟨R, hR, hRc⟩
  simpa using card_le_maxInvCriticalOrder hk (toTour R hR) ((isCritical_iff' hk R hR).1 hRc)

theorem isGreatest_bound_of_eq {k M : ℕ} (h : maxBoundOrder k = M) :
    IsGreatest {n | ∃ T : Fin n → Fin n → Prop, Statement.IsTournament T ∧
      Statement.IsBound k T} M := by
  subst h
  obtain ⟨T, hT⟩ := exists_bound_of_maxBoundOrder k
  refine ⟨⟨T.edge, isTournament_edge T, (isBound_iff T k).2 hT⟩, ?_⟩
  rintro n ⟨R, hR, hRB⟩
  simpa using card_le_maxBoundOrder k (toTour R hR) ((isBound_iff' R hR k).1 hRB)

/-! ## The explicit tournaments -/

theorem c3_edge (a b : Fin 3) : C3.edge a b ↔ Statement.C3 a b := by
  refine (dijoinC3_edge_iff (k := 1) a b).trans ?_
  revert a b
  decide +kernel

theorem c3_eq : C3.edge = Statement.C3 :=
  funext fun a => funext fun b => propext (c3_edge a b)

theorem v5_edge (a b : Fin 5) : V5.edge a b ↔ Statement.V5 a b := by
  revert a b
  decide +kernel

theorem v5_eq : V5.edge = Statement.V5 :=
  funext fun a => funext fun b => propext (v5_edge a b)

theorem t10_edge (a b : Fin 10) : T10.edge a b ↔ Statement.T10 a b := by
  revert a b
  decide +kernel

theorem t10_eq : T10.edge = Statement.T10 :=
  funext fun a => funext fun b => propext (t10_edge a b)

theorem t13_edge (a b : Fin 13) : T13.edge a b ↔ Statement.T13 a b := by
  revert a b
  decide +kernel

theorem t13_eq : T13.edge = Statement.T13 :=
  funext fun a => funext fun b => propext (t13_edge a b)

theorem backArc_card_eq (π : Fin 10 ≃ Fin 10) :
    (Finset.univ.filter
      (fun p : Fin 10 × Fin 10 => π p.2 < π p.1 ∧ Statement.T10 p.1 p.2)).card =
      backArcCount T10 π := by
  unfold backArcCount
  exact congrArg Finset.card (by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr Iff.rfl (t10_edge p.1 p.2).symm)

/-! ## Dijoins -/

theorem dijoin_eq {V₁ V₂ : Type} (T₁ : Tournament V₁) (T₂ : Tournament V₂) :
    (join T₁ T₂).edge = Statement.dijoin T₁.edge T₂.edge := by
  funext x y
  cases x <;> cases y <;> rfl

theorem dijoin_eq' {V₁ V₂ : Type} (R₁ : V₁ → V₁ → Prop) (R₂ : V₂ → V₂ → Prop)
    (h₁ : Statement.IsTournament R₁) (h₂ : Statement.IsTournament R₂) :
    (join (toTour R₁ h₁) (toTour R₂ h₂)).edge = Statement.dijoin R₁ R₂ :=
  dijoin_eq (toTour R₁ h₁) (toTour R₂ h₂)

/-- Block `b`, position `r` of `dijoinPow C3 k` is vertex `3b + r` of `dijoinC3 k`. -/
def c3Equiv (k : ℕ) : Fin k × Fin 3 ≃ Fin (3 * k) where
  toFun x := blockVert x.1 x.2
  invFun u := (⟨u.val / 3, by have := u.isLt; omega⟩, ⟨u.val % 3, by omega⟩)
  left_inv x := Prod.ext (Fin.ext (blockVert_div x.1 x.2)) (Fin.ext (blockVert_mod x.1 x.2))
  right_inv u := Fin.ext (by show 3 * (u.val / 3) + u.val % 3 = u.val; omega)

theorem c3_rel (r s : Fin 3) : Statement.C3 r s ↔ (r.val + 1) % 3 = s.val := by
  revert r s
  decide +kernel

theorem dijoinPow_C3_edge {k : ℕ} (x y : Fin k × Fin 3) :
    Statement.dijoinPow Statement.C3 k x y ↔ (dijoinC3 k).edge (c3Equiv k x) (c3Equiv k y) := by
  rw [dijoinC3_edge_iff]
  show (x.1 < y.1 ∨ (x.1 = y.1 ∧ Statement.C3 x.2 y.2)) ↔
    (blockVert x.1 x.2).val / 3 < (blockVert y.1 y.2).val / 3 ∨
      ((blockVert x.1 x.2).val / 3 = (blockVert y.1 y.2).val / 3 ∧
        ((blockVert x.1 x.2).val % 3 + 1) % 3 = (blockVert y.1 y.2).val % 3)
  rw [blockVert_div, blockVert_div, blockVert_mod, blockVert_mod, c3_rel, Fin.lt_def,
    Fin.ext_iff]

theorem dijoin_T13_edge (m : ℕ) (x y : Fin 13 ⊕ (Fin m × Fin 3)) :
    Statement.dijoin Statement.T13 (Statement.dijoinPow Statement.C3 m) x y ↔
      (join T13 (dijoinC3 m)).edge (Equiv.sumCongr (Equiv.refl _) (c3Equiv m) x)
        (Equiv.sumCongr (Equiv.refl _) (c3Equiv m) y) := by
  rcases x with a | a <;> rcases y with b | b
  · exact (t13_edge a b).symm
  · exact Iff.rfl
  · exact Iff.rfl
  · exact dijoinPow_C3_edge a b

/-! ## Words and the census -/

theorem parityDot_eq {k : ℕ} (a b : Fin k → Bool) : Statement.parityDot a b = gf2Dot a b :=
  rfl

theorem wordTournament_edge {k : ℕ} (W : List (Letter k)) (x y : Option (Fin W.length)) :
    (wordTournament W).edge x y ↔ Statement.wordTournament W x y := by
  rcases x with _ | i <;> rcases y with _ | j
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · by_cases h1 : i < j
    · have h2 : ¬ j < i := lt_asymm h1
      simp [wordTournament, Statement.wordTournament, parityDot_eq, h1, h2]
    · by_cases h2 : j < i
      · simp [wordTournament, Statement.wordTournament, parityDot_eq, h1, h2]
      · simp [wordTournament, Statement.wordTournament, h1, h2]

theorem wordTournament_eq {k : ℕ} (W : List (Letter k)) :
    (wordTournament W).edge = Statement.wordTournament W :=
  funext fun x => funext fun y => propext (wordTournament_edge W x y)

theorem invLe_word_iff {k : ℕ} (W : List (Letter k)) (j : ℕ) :
    Statement.InvLe (Statement.wordTournament W) j ↔ HasInvLe (wordTournament W) j := by
  rw [← wordTournament_eq W]
  exact invLe_iff (wordTournament W) j

theorem isMinNonWord_iff {k : ℕ} (W : List (Letter k)) :
    Statement.IsMinNonWord W ↔ IsMinNonWord (wordLang k) W := by
  unfold Statement.IsMinNonWord IsMinNonWord wordLang
  simp only [Set.mem_ofPred_eq, invLe_word_iff]

theorem exists_minNonWord_one :
    ∃ W : List ((Fin 1 → Bool) × Bool), Statement.IsMinNonWord W := by
  obtain ⟨W, -, hmin, -⟩ := (isBound_iff_exists_minNonWord 1 V5).1 isBound_one_V5
  exact ⟨W, (isMinNonWord_iff W).2 hmin⟩

theorem wordTournament_nil_invLe (j : ℕ) :
    Statement.InvLe (Statement.wordTournament ([] : List ((Fin 1 → Bool) × Bool))) j := by
  rw [invLe_word_iff]
  refine ((hasInvLe_zero_iff _).2 ((isAcyclic_iff_isTransitive _).2 ?_)).mono (Nat.zero_le j)
  intro u v w huv
  rcases u with _ | ⟨u⟩
  · rcases v with _ | ⟨v⟩
    · exact False.elim huv
    · exact v.elim0
  · exact u.elim0

/-! ## Conjecture 11 -/

theorem conj11_vertex_iff {V : Type} [Fintype V] [DecidableEq V] (T : Tournament V) (v : V) :
    invNum T ≤ invNum (T.delete v) + 1 ↔
      ∀ j, Statement.InvLe (Statement.deleteVertex T.edge v) j →
        Statement.InvLe T.edge (j + 1) := by
  constructor
  · intro h j hj
    rw [invLe_delete_iff, ← invNum_le_iff] at hj
    rw [invLe_iff, ← invNum_le_iff]
    omega
  · intro h
    have h' := h (invNum (T.delete v)) ((invLe_delete_iff T v _).2 (invNum_spec _))
    rw [invLe_iff, ← invNum_le_iff] at h'
    exact h'

theorem conj11_iff (K : ℕ) :
    Conj11UpTo K ↔ ∀ n (T : Fin n → Fin n → Prop), Statement.IsTournament T → 0 < n →
      Statement.InvLe T K →
        ∃ v, ∀ j, Statement.InvLe (Statement.deleteVertex T v) j →
          Statement.InvLe T (j + 1) := by
  constructor
  · intro h n T hT hn hK
    obtain ⟨v, hv⟩ := h n (toTour T hT) hn ((invNum_le_iff _ K).2 ((invLe_iff' T hT K).1 hK))
    exact ⟨v, (conj11_vertex_iff (toTour T hT) v).1 hv⟩
  · intro h n T hn hK
    obtain ⟨v, hv⟩ :=
      h n T.edge (isTournament_edge T) hn ((invLe_iff T K).2 ((invNum_le_iff T K).1 hK))
    exact ⟨v, (conj11_vertex_iff T v).2 hv⟩

theorem boundsExact_iff (k : ℕ) :
    AllBoundsExactUpTo k ↔ ∀ j, j ≤ k → ∀ n (T : Fin n → Fin n → Prop),
      Statement.IsTournament T → Statement.IsBound j T → Statement.InvEq T (j + 1) := by
  constructor
  · intro h j hj n T hT hB
    exact (invEq_iff' T hT (j + 1)).2 (h j hj n (toTour T hT) ((isBound_iff' T hT j).1 hB))
  · intro h j hj n T hB
    exact (invEq_iff T (j + 1)).1 (h j hj n T.edge (isTournament_edge T) ((isBound_iff T j).2 hB))

theorem noCritical_iff (k : ℕ) :
    NoIC2NeededUpTo k ↔ ∀ j, j ≤ k → ∀ n (T : Fin n → Fin n → Prop),
      Statement.IsTournament T →
        (Statement.InvLe T j ↔
          ∀ S : Finset (Fin n), ¬ Statement.IsCritical (j + 1) (Statement.induced T S)) := by
  constructor
  · intro h j hj n T hT
    rw [invLe_iff' T hT j, h j hj n (toTour T hT)]
    exact forall_congr' fun S =>
      not_congr (isCritical_iff (by omega) ((toTour T hT).induceFinset S)).symm
  · intro h j hj n T
    rw [← invLe_iff T j, h j hj n T.edge (isTournament_edge T)]
    exact forall_congr' fun S => not_congr (isCritical_iff (by omega) (T.induceFinset S))

/-! ## Decycling matrices -/

theorem reverse_eq {V : Type} (T : Tournament V) (M : Matrix V V (ZMod 2)) (hsym : M.IsSymm) :
    (invertByMatrix T M hsym).edge =
      fun x y => (M x y = 1 ∧ T.edge y x) ∨ (M x y ≠ 1 ∧ T.edge x y) := by
  funext x y
  apply propext
  by_cases h : M x y = 1 <;> simp [invertByMatrix, h]

theorem isDecycling_iff {V : Type} (T : Tournament V) (M : Matrix V V (ZMod 2)) :
    Statement.IsDecycling T.edge M ↔ IsDecyclingMatrix T M := by
  constructor
  · rintro ⟨hsym, hnc⟩
    refine ⟨hsym, (isAcyclic_iff_isTransitive _).1 ?_⟩
    unfold IsAcyclic
    rw [reverse_eq T M hsym]
    exact hnc
  · rintro ⟨hsym, htr⟩
    refine ⟨hsym, ?_⟩
    have hac := (isAcyclic_iff_isTransitive _).2 htr
    unfold IsAcyclic at hac
    rw [reverse_eq T M hsym] at hac
    exact hac

theorem tmrLe_iff {V : Type} [Fintype V] (T : Tournament V) (r : ℕ) :
    Statement.TmrLe T.edge r ↔ HasTmrLe T r :=
  exists_congr fun M => and_congr (isDecycling_iff T M) Iff.rfl

theorem tmrEq_iff {V : Type} [Fintype V] (T : Tournament V) (r : ℕ) :
    Statement.TmrEq T.edge r ↔ tmr T = r := by
  unfold Statement.TmrEq
  simp only [tmrLe_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact le_antisymm ((tmr_le_iff T r).2 h1) (not_lt.1 fun hlt => h2 _ hlt (tmr_spec T))
  · rintro rfl
    exact ⟨tmr_spec T, fun s hs h => absurd ((tmr_le_iff T s).2 h) (by omega)⟩

theorem minRank_iff {V : Type} [Fintype V] (T : Tournament V) (M : Matrix V V (ZMod 2))
    (hM : IsDecyclingMatrix T M) :
    (∀ s, s < M.rank → ¬ Statement.TmrLe T.edge s) ↔ M.rank = tmr T := by
  simp only [tmrLe_iff]
  constructor
  · intro h
    exact le_antisymm (not_lt.1 fun hlt => h _ hlt (tmr_spec T)) (tmr_le_of_decyclingMatrix hM)
  · intro h s hs
    exact (lt_tmr_iff T s).1 (lt_of_lt_of_eq hs h)

theorem propertyZ_iff {V : Type} [Fintype V] (T : Tournament V) :
    Statement.PropertyZ T.edge ↔ PropertyZ T := by
  constructor
  · intro h M hM hr
    exact h M ((isDecycling_iff T M).2 hM) ((minRank_iff T M hM).2 hr)
  · intro h M hM hr
    exact h M ((isDecycling_iff T M).1 hM) ((minRank_iff T M ((isDecycling_iff T M).1 hM)).1 hr)

theorem isBadDecycling_iff {V : Type} (O : Tournament V) (A : Matrix V V (ZMod 2)) :
    Statement.IsBadDecycling O.edge A ↔ IsBadDecyclingMatrix O A :=
  and_congr (isDecycling_iff O A) Iff.rfl

theorem not_propertyZ_C3 : ¬ Statement.PropertyZ Statement.C3 := by
  rw [← c3_eq, propertyZ_iff]
  intro hZ
  obtain ⟨M, hM, hr⟩ := tmr_spec C3
  have h1 := tmr_le_of_decyclingMatrix hM
  rw [tmr_C3] at hr h1
  have hrank : M.rank = 1 := le_antisymm hr h1
  have hdiag := hZ M hM (hrank.trans tmr_C3.symm)
  have hev := even_rank_of_isSymm_zero_diag M hM.isSymm hdiag
  rw [hrank] at hev
  obtain ⟨r, hr'⟩ := hev
  omega

end InversionCriticalM3.Bridge

namespace InversionCriticalM3.Statement

/-! ## Structure -/

/-- Every back-arc list defines a tournament. -/
theorem isTournament_ofBackArcs (n : ℕ) (B : List (ℕ × ℕ)) :
    IsTournament (ofBackArcs n B) := by
  refine ⟨fun x h => ?_, fun x y h1 h2 => ?_, fun x y hxy => ?_⟩
  · simp only [ofBackArcs, backArcAdj] at h
    simp at h
  · simp only [ofBackArcs, backArcAdj] at h1 h2
    rcases lt_trichotomy x y with h | h | h
    · have h' : ¬ y < x := lt_asymm h
      simp [h, h'] at h1 h2
      tauto
    · subst h
      simp at h1
    · have h' : ¬ x < y := lt_asymm h
      simp [h, h'] at h1 h2
      tauto
  · simp only [ofBackArcs, backArcAdj]
    rcases lt_trichotomy x y with h | h | h
    · have h' : ¬ y < x := lt_asymm h
      cases B.contains (y.val, x.val) <;> simp [h, h']
    · exact absurd h hxy
    · have h' : ¬ x < y := lt_asymm h
      cases B.contains (x.val, y.val) <;> simp [h, h']

/-- The dijoin of two tournaments is a tournament. -/
theorem isTournament_dijoin {V₁ V₂ : Type} (T₁ : V₁ → V₁ → Prop) (T₂ : V₂ → V₂ → Prop)
    (h₁ : IsTournament T₁) (h₂ : IsTournament T₂) : IsTournament (dijoin T₁ T₂) := by
  rw [← Bridge.dijoin_eq' T₁ T₂ h₁ h₂]
  exact Bridge.isTournament_edge _

/-- The `j`-fold dijoin of a tournament is a tournament. -/
theorem isTournament_dijoinPow {V : Type} (T : V → V → Prop) (hT : IsTournament T) (j : ℕ) :
    IsTournament (dijoinPow T j) :=
  Bridge.isTournament_edge (joinPow (Bridge.toTour T hT) j)

/-- Every bound of `I_k` has inversion number at most `k + 2`. -/
theorem invLe_add_two_of_isBound {V : Type} (k : ℕ) (T : V → V → Prop) (hT : IsTournament T)
    (hB : IsBound k T) : InvLe T (k + 2) := by
  have hB' := (Bridge.isBound_iff' T hT k).1 hB
  obtain ⟨v⟩ := hB'.nonempty
  exact (Bridge.invLe_iff' T hT (k + 2)).2 (hasInvLe_delete_add_two _ v (hB'.2 v))

/-! ## Theorem 1(A): bounds for every k -/

/-- Theorem 1(A): every bound of `I_k` has at most `2 ^ (k + 3 * 4 ^ k) + 1` vertices. -/
theorem card_le_of_isBound {V : Type} [Fintype V] (k : ℕ) (T : V → V → Prop)
    (hT : IsTournament T) (hB : IsBound k T) : Fintype.card V ≤ 2 ^ (k + 3 * 4 ^ k) + 1 :=
  bound_order_le k (Bridge.toTour T hT) ((Bridge.isBound_iff' T hT k).1 hB)

/-- Every `(k + 1)`-inversion-critical tournament is a bound of `I_k`. -/
theorem isBound_of_isCritical {V : Type} (k : ℕ) (T : V → V → Prop) (hT : IsTournament T)
    (hC : IsCritical (k + 1) T) : IsBound k T := by
  refine ⟨hC.1.2 k (Nat.lt_succ_self k), fun v => ?_⟩
  obtain ⟨j, hj, h⟩ := hC.2 v
  have h' := (Bridge.invLe_delete_iff (Bridge.toTour T hT) v j).1 h
  exact (Bridge.invLe_delete_iff (Bridge.toTour T hT) v k).2 (h'.mono (by omega))

/-- Theorem 1(A): every `(k + 1)`-inversion-critical tournament has at most
`2 ^ (k + 3 * 4 ^ k) + 1` vertices. -/
theorem card_le_of_isCritical {V : Type} [Fintype V] (k : ℕ) (T : V → V → Prop)
    (hT : IsTournament T) (hC : IsCritical (k + 1) T) :
    Fintype.card V ≤ 2 ^ (k + 3 * 4 ^ k) + 1 :=
  card_le_of_isBound k T hT (isBound_of_isCritical k T hT hC)

/-- Theorem 1(A): `inv(T) ≤ k` is decided by the subtournaments on at most
`2 ^ (k + 3 * 4 ^ k) + 1` vertices. -/
theorem invLe_iff_induced_small {V : Type} [Fintype V] (k : ℕ) (T : V → V → Prop)
    (hT : IsTournament T) :
    InvLe T k ↔ ∀ S : Finset V, S.card ≤ 2 ^ (k + 3 * 4 ^ k) + 1 → InvLe (induced T S) k := by
  rw [Bridge.invLe_iff' T hT k, hasInvLe_iff_subtournaments_le k]
  exact forall_congr' fun S => imp_congr_right fun _ =>
    (Bridge.invLe_induced_iff (Bridge.toTour T hT) S k).symm

/-- The `k`-fold dijoin of `C₃` is `k`-inversion-critical. -/
theorem isCritical_dijoinPow_C3 (k : ℕ) (hk : 1 ≤ k) : IsCritical k (dijoinPow C3 k) :=
  Bridge.isCritical_of_iso hk (Bridge.c3Equiv k) (dijoinC3 k) Bridge.dijoinPow_C3_edge
    (isInvCritical_dijoinC3 hk)

/-- Lower bound `m_k ≥ 3k`: a `k`-inversion-critical tournament on `3k` vertices. -/
theorem exists_critical_three_mul (k : ℕ) (hk : 1 ≤ k) :
    ∃ T : Fin (3 * k) → Fin (3 * k) → Prop, IsTournament T ∧ IsCritical k T :=
  ⟨(dijoinC3 k).edge, Bridge.isTournament_edge _,
    (Bridge.isCritical_iff hk (dijoinC3 k)).2 (isInvCritical_dijoinC3 hk)⟩

/-- A bound of `I_k` on `3 (k + 1)` vertices. -/
theorem exists_bound_three_mul_add_three (k : ℕ) :
    ∃ T : Fin (3 * (k + 1)) → Fin (3 * (k + 1)) → Prop, IsTournament T ∧ IsBound k T :=
  ⟨(dijoinC3 (k + 1)).edge, Bridge.isTournament_edge _,
    (Bridge.isBound_iff (dijoinC3 (k + 1)) k).2 (isBound_dijoinC3_succ k)⟩

/-! ## Theorem 1(B): the small cases -/

/-- Theorem 1(B), `k = 0`: every bound of `I_0` is isomorphic to `C₃`. -/
theorem iso_C3_of_isBound_zero {V : Type} [Fintype V] (T : V → V → Prop) (hT : IsTournament T)
    (hB : IsBound 0 T) : ∃ e : V ≃ Fin 3, ∀ x y, T x y ↔ C3 (e x) (e y) := by
  obtain ⟨-, -, ⟨φ⟩⟩ :=
    bound_zero_card_and_iso (Bridge.toTour T hT) ((Bridge.isBound_iff' T hT 0).1 hB)
  exact ⟨φ.toEquiv, fun x y => (φ.map_edge x y).trans (Bridge.c3_edge _ _)⟩

/-- `C₃` is 1-inversion-critical. -/
theorem isCritical_C3 : IsCritical 1 C3 := by
  rw [← Bridge.c3_eq]
  exact (Bridge.isCritical_iff le_rfl InversionCriticalM3.C3).2 isInvCritical_C3

/-- `m_1 = 3`. -/
theorem maxCritical_one :
    IsGreatest {n | ∃ T : Fin n → Fin n → Prop, IsTournament T ∧ IsCritical 1 T} 3 :=
  Bridge.isGreatest_critical_of_eq le_rfl maxInvCriticalOrder_one

/-- The largest bound of `I_0` has 3 vertices. -/
theorem maxBound_zero :
    IsGreatest {n | ∃ T : Fin n → Fin n → Prop, IsTournament T ∧ IsBound 0 T} 3 :=
  Bridge.isGreatest_bound_of_eq maxBoundOrder_zero

/-- `V₅` is 2-inversion-critical. -/
theorem isCritical_V5 : IsCritical 2 V5 := by
  rw [← Bridge.v5_eq]
  exact (Bridge.isCritical_iff (by decide) InversionCriticalM3.V5).2 isInvCritical_V5

/-- Theorem 1(B), `k = 1`: every bound of `I_1` has at most 6 vertices and is
2-inversion-critical. -/
theorem card_le_six_of_isBound_one {V : Type} [Fintype V] (T : V → V → Prop)
    (hT : IsTournament T) (hB : IsBound 1 T) : Fintype.card V ≤ 6 ∧ IsCritical 2 T := by
  obtain ⟨h1, -, h3⟩ :=
    bound_one_card_le_and_invNum (Bridge.toTour T hT) ((Bridge.isBound_iff' T hT 1).1 hB)
  exact ⟨h1, (Bridge.isCritical_iff' (by decide) T hT).2 h3⟩

/-- `m_2 = 6`. -/
theorem maxCritical_two :
    IsGreatest {n | ∃ T : Fin n → Fin n → Prop, IsTournament T ∧ IsCritical 2 T} 6 :=
  Bridge.isGreatest_critical_of_eq (by decide) maxInvCriticalOrder_two

/-- The largest bound of `I_1` has 6 vertices. -/
theorem maxBound_one :
    IsGreatest {n | ∃ T : Fin n → Fin n → Prop, IsTournament T ∧ IsBound 1 T} 6 :=
  Bridge.isGreatest_bound_of_eq maxBoundOrder_one

/-- `inv(T) = 0` is decided by the subtournaments on at most 3 vertices. -/
theorem invLe_zero_iff_induced_le_three {V : Type} [Fintype V] (T : V → V → Prop)
    (hT : IsTournament T) : InvLe T 0 ↔ ∀ S : Finset V, S.card ≤ 3 → InvLe (induced T S) 0 := by
  rw [Bridge.invLe_iff' T hT 0, hasInvLe_zero_iff_subtournaments_le_three]
  exact forall_congr' fun S => imp_congr_right fun _ =>
    (Bridge.invLe_induced_iff (Bridge.toTour T hT) S 0).symm

/-- `inv(T) ≤ 1` is decided by the subtournaments on at most 6 vertices. -/
theorem invLe_one_iff_induced_le_six {V : Type} [Fintype V] (T : V → V → Prop)
    (hT : IsTournament T) : InvLe T 1 ↔ ∀ S : Finset V, S.card ≤ 6 → InvLe (induced T S) 1 := by
  rw [Bridge.invLe_iff' T hT 1, hasInvLe_one_iff_subtournaments_le_six]
  exact forall_congr' fun S => imp_congr_right fun _ =>
    (Bridge.invLe_induced_iff (Bridge.toTour T hT) S 1).symm

/-- The `L_1` census: every minimal non-word of `L_1` has length at most 5 and
inversion number at most 2. -/
theorem censusBound_one : CensusBound 1 5 := by
  intro W hW
  obtain ⟨h1, h2⟩ := minNonWord_wordLang_one_props W ((Bridge.isMinNonWord_iff W).1 hW)
  exact ⟨h1, (Bridge.invLe_word_iff W 2).2 h2⟩

/-- Conjecture 11 for `inv(T) ≤ 3`: some vertex deletion lowers the inversion number
by at most one. -/
theorem conj11_invLe_three {V : Type} [Fintype V] [Nonempty V] (T : V → V → Prop)
    (hT : IsTournament T) (h3 : InvLe T 3) :
    ∃ v, ∀ j, InvLe (deleteVertex T v) j → InvLe T (j + 1) := by
  classical
  obtain ⟨v, hv⟩ := conj11_inv_le_three (Bridge.toTour T hT)
    ((invNum_le_iff _ 3).2 ((Bridge.invLe_iff' T hT 3).1 h3))
  exact ⟨v, (Bridge.conj11_vertex_iff (Bridge.toTour T hT) v).1 hv⟩

/-! ## The critical tournament T₁₀ -/

/-- `T₁₀` is 3-inversion-critical. -/
theorem isCritical_T10 : IsCritical 3 T10 := by
  rw [← Bridge.t10_eq]
  exact (Bridge.isCritical_iff (by decide) InversionCriticalM3.T10).2 isInvCritical_T10

/-- Every one-vertex deletion of `T₁₀` has inversion number exactly 2. -/
theorem invEq_T10_delete (v : Fin 10) : InvEq (deleteVertex T10 v) 2 := by
  rw [← Bridge.t10_eq]
  exact (Bridge.invEq_iff (InversionCriticalM3.T10.delete v) 2).2 (invNum_T10_delete v)

/-- Subtournaments on at most 9 vertices do not decide `inv ≤ 2`: `T₁₀` has
`inv > 2` while all its proper subtournaments have `inv ≤ 2`. -/
theorem T10_not_induced_nine :
    ¬ InvLe T10 2 ∧ ∀ S : Finset (Fin 10), S.card ≤ 9 → InvLe (induced T10 S) 2 := by
  rw [← Bridge.t10_eq]
  refine ⟨fun h => not_hasInvLe_T10_two ((Bridge.invLe_iff _ 2).1 h), fun S hS => ?_⟩
  have hne : S ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ, Fintype.card_fin] at hS
    omega
  have hv : ∃ v, v ∉ S := by
    by_contra hall
    exact hne (Finset.eq_univ_iff_forall.2 fun v =>
      Classical.byContradiction fun hv => hall ⟨v, hv⟩)
  obtain ⟨v, hv⟩ := hv
  have h := (hasInvLe_T10_delete_two v).comap
    (fun x : {x : Fin 10 // x ∈ S} => (⟨x.1, fun h => hv (h ▸ x.2)⟩ : {x : Fin 10 // x ≠ v}))
    (fun a b hab => Subtype.ext (congrArg (Subtype.val : {x : Fin 10 // x ≠ v} → Fin 10) hab))
  have h2 := (Bridge.invLe_iff _ 2).2 h
  exact h2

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
  decide +kernel

/-- The out-degrees of `T₁₀`. -/
theorem T10_outDegrees :
    (List.finRange 10).map (fun v => (Finset.univ.filter (fun w => T10 v w)).card) =
      [8, 6, 7, 5, 3, 6, 4, 2, 3, 1] := by
  decide +kernel

/-- The sorted score sequence of `T₁₀`. -/
theorem T10_sortedScores :
    ((List.finRange 10).map (fun v => (Finset.univ.filter (fun w => T10 v w)).card)).mergeSort
      (fun a b => decide (a ≤ b)) = [1, 2, 3, 3, 4, 5, 6, 6, 7, 8] := by
  rw [T10_outDegrees, ← T10_outDeg_list]
  exact T10_sorted_scores

/-- `T₁₀` has no automorphism other than the identity. -/
theorem T10_automorphism_trivial (e : Fin 10 ≃ Fin 10)
    (he : ∀ x y, T10 x y ↔ T10 (e x) (e y)) : e = Equiv.refl (Fin 10) := by
  rw [← Bridge.t10_eq] at he
  exact Equiv.ext fun v => T10_aut_trivial ⟨e, he⟩ v

/-- `T₁₀` is indecomposable: its only intervals are trivial. -/
theorem T10_indecomposable (S : Finset (Fin 10))
    (hS : ∀ x, x ∉ S → (∀ s ∈ S, T10 x s) ∨ (∀ s ∈ S, T10 s x)) :
    S.card ≤ 1 ∨ S.card = 10 := by
  rw [← Bridge.t10_eq] at hS
  have h := T10_isPrime S hS
  simpa using h

/-- A minimum feedback arc set of `T₁₀` has 6 arcs. -/
theorem T10_feedbackArcSet :
    IsLeast {m | ∃ π : Fin 10 ≃ Fin 10,
      (Finset.univ.filter (fun p : Fin 10 × Fin 10 => π p.2 < π p.1 ∧ T10 p.1 p.2)).card = m}
      6 := by
  simp only [Bridge.backArc_card_eq]
  exact T10_minFas_eq_six

/-! ## Exact values from an automaton census -/

/-- Under the `L_k` census at length `b`, every bound of `I_k` has at most `b + 1`
vertices. -/
theorem census_card_le {V : Type} [Fintype V] (k b : ℕ) (hC : CensusBound k b)
    (T : V → V → Prop) (hT : IsTournament T) (hB : IsBound k T) : Fintype.card V ≤ b + 1 := by
  obtain ⟨W, hlen, hmin, -⟩ :=
    (isBound_iff_exists_minNonWord k (Bridge.toTour T hT)).1 ((Bridge.isBound_iff' T hT k).1 hB)
  have := (hC W ((Bridge.isMinNonWord_iff W).2 hmin)).1
  omega

/-- Under the `L_k` census at length `b`, every bound of `I_k` is
`(k + 1)`-inversion-critical. -/
theorem census_isCritical {V : Type} [Fintype V] (k b : ℕ) (hC : CensusBound k b)
    (T : V → V → Prop) (hT : IsTournament T) (hB : IsBound k T) : IsCritical (k + 1) T := by
  obtain ⟨W, -, hmin, ⟨φ⟩⟩ :=
    (isBound_iff_exists_minNonWord k (Bridge.toTour T hT)).1 ((Bridge.isBound_iff' T hT k).1 hB)
  have hW := (hC W ((Bridge.isMinNonWord_iff W).2 hmin)).2
  have hT1 := (HasInvLe.iso φ).2 ((Bridge.invLe_word_iff W (k + 1)).1 hW)
  have hB' := (Bridge.isBound_iff' T hT k).1 hB
  have hinv : invNum (Bridge.toTour T hT) = k + 1 := by
    rw [invNum_eq_iff]
    refine ⟨hT1, Or.inr ?_⟩
    rw [Nat.add_sub_cancel]
    exact hB'.1
  exact (Bridge.isCritical_iff' (by omega) T hT).2 (hB'.isInvCritical_of_invNum_eq hinv)

/-- Under the `L_k` census at length `b`, a `(k + 1)`-inversion-critical tournament
on `b + 1` vertices shows `m_(k+1) = b + 1`; with `k = 2`, `b = 9` and `T₁₀` this is
`m_3 = 10`. -/
theorem census_maxCritical (k b : ℕ) (hC : CensusBound k b)
    (T : Fin (b + 1) → Fin (b + 1) → Prop) (hT : IsTournament T)
    (hcrit : IsCritical (k + 1) T) :
    IsGreatest {n | ∃ T : Fin n → Fin n → Prop, IsTournament T ∧ IsCritical (k + 1) T}
      (b + 1) := by
  refine ⟨⟨T, hT, hcrit⟩, ?_⟩
  rintro n ⟨R, hR, hRc⟩
  simpa using census_card_le k b hC R hR (isBound_of_isCritical k R hR hRc)

/-- Under the `L_k` census at length `b`, a bound of `I_k` on `b + 1` vertices is a
largest one. -/
theorem census_maxBound (k b : ℕ) (hC : CensusBound k b)
    (T : Fin (b + 1) → Fin (b + 1) → Prop) (hT : IsTournament T) (hB : IsBound k T) :
    IsGreatest {n | ∃ T : Fin n → Fin n → Prop, IsTournament T ∧ IsBound k T} (b + 1) := by
  refine ⟨⟨T, hT, hB⟩, ?_⟩
  rintro n ⟨R, hR, hRB⟩
  simpa using census_card_le k b hC R hR hRB

/-- Under the `L_k` census at length `b`, `inv(T) ≤ k` is decided by the
subtournaments on at most `b + 1` vertices. -/
theorem census_invLe_iff_induced {V : Type} [Fintype V] (k b : ℕ) (hC : CensusBound k b)
    (T : V → V → Prop) (hT : IsTournament T) :
    InvLe T k ↔ ∀ S : Finset V, S.card ≤ b + 1 → InvLe (induced T S) k := by
  constructor
  · intro h S _
    exact (Bridge.invLe_induced_iff (Bridge.toTour T hT) S k).2
      (((Bridge.invLe_iff' T hT k).1 h).induceFinset S)
  · intro h
    by_contra hn
    obtain ⟨S, hS⟩ := exists_bound_subtournament k (Bridge.toTour T hT)
      (fun h' => hn ((Bridge.invLe_iff' T hT k).2 h'))
    have hcard := census_card_le k b hC (induced T S)
      (Bridge.isTournament_edge ((Bridge.toTour T hT).induceFinset S))
      ((Bridge.isBound_iff ((Bridge.toTour T hT).induceFinset S) k).2 hS)
    rw [Fintype.card_coe] at hcard
    exact hS.1 ((Bridge.invLe_induced_iff (Bridge.toTour T hT) S k).1 (h S hcard))

/-- Under the `L_k` census at length `b`, `inv(T) ≤ k` holds iff `T` contains no
`(k + 1)`-inversion-critical subtournament. -/
theorem census_invLe_iff_no_critical {V : Type} [Fintype V] (k b : ℕ) (hC : CensusBound k b)
    (T : V → V → Prop) (hT : IsTournament T) :
    InvLe T k ↔ ∀ S : Finset V, ¬ IsCritical (k + 1) (induced T S) := by
  constructor
  · intro h S hS
    exact hS.1.2 k (Nat.lt_succ_self k) ((Bridge.invLe_induced_iff (Bridge.toTour T hT) S k).2
      (((Bridge.invLe_iff' T hT k).1 h).induceFinset S))
  · intro h
    by_contra hn
    obtain ⟨S, hS⟩ := exists_bound_subtournament k (Bridge.toTour T hT)
      (fun h' => hn ((Bridge.invLe_iff' T hT k).2 h'))
    exact h S (census_isCritical k b hC (induced T S)
      (Bridge.isTournament_edge ((Bridge.toTour T hT).induceFinset S))
      ((Bridge.isBound_iff ((Bridge.toTour T hT).induceFinset S) k).2 hS))

/-- Under the `L_k` census at length `b` together with `m_k ≤ b + 1`, a
`(k + 1)`-inversion-critical tournament on `b + 1` vertices shows
`max(m_k, m_(k+1)) = b + 1`. -/
theorem census_maxCritical_or_pred (k b : ℕ) (hC : CensusBound k b)
    (hprev : ∀ n (T : Fin n → Fin n → Prop), IsTournament T → IsCritical k T → n ≤ b + 1)
    (T : Fin (b + 1) → Fin (b + 1) → Prop) (hT : IsTournament T)
    (hcrit : IsCritical (k + 1) T) :
    IsGreatest {n | ∃ T : Fin n → Fin n → Prop, IsTournament T ∧
      (IsCritical k T ∨ IsCritical (k + 1) T)} (b + 1) := by
  refine ⟨⟨T, hT, Or.inr hcrit⟩, ?_⟩
  rintro n ⟨R, hR, hR1 | hR2⟩
  · exact hprev n R hR hR1
  · simpa using census_card_le k b hC R hR (isBound_of_isCritical k R hR hR2)

/-- Under exactness of bounds below `k` and the `L_k` census at length `b`, every nonempty
finite tournament with `inv(T) ≤ k + 2` has a vertex deletion lowering the inversion
number by at most one. -/
theorem census_conj11 {V : Type} [Fintype V] [Nonempty V] (k b : ℕ)
    (hprev : ∀ j, j < k → ∀ n (T : Fin n → Fin n → Prop), IsTournament T → IsBound j T →
      InvEq T (j + 1))
    (hC : CensusBound k b) (T : V → V → Prop) (hT : IsTournament T) (hinv : InvLe T (k + 2)) :
    ∃ v, ∀ j, InvLe (deleteVertex T v) j → InvLe T (j + 1) := by
  classical
  have hExact : AllBoundsExactUpTo k := by
    intro j hj n S hB
    by_cases hlt : j < k
    · exact (Bridge.invEq_iff S (j + 1)).1
        (hprev j hlt n S.edge (Bridge.isTournament_edge S) ((Bridge.isBound_iff S j).2 hB))
    · have hjk : j = k := by omega
      rw [hjk] at hB ⊢
      exact (Bridge.invEq_iff S (k + 1)).1
        (census_isCritical k b hC S.edge (Bridge.isTournament_edge S)
          ((Bridge.isBound_iff S k).2 hB)).1
  have hConj := (conj11_iff_allBoundsExact k).2 hExact
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let T' : Tournament (Fin (Fintype.card V)) := (Bridge.toTour T hT).reindex e
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  let hiso : Iso (Bridge.toTour T hT) T' := (Bridge.toTour T hT).reindexIso e
  have hinv' : invNum T' ≤ k + 2 := by
    rw [← invNum_iso hiso]
    exact (invNum_le_iff _ _).2 ((Bridge.invLe_iff' T hT (k + 2)).1 hinv)
  obtain ⟨u, hu⟩ := hConj (Fintype.card V) T' hpos hinv'
  let v : V := e.symm u
  have hvu : hiso.toEquiv v = u := e.apply_symm_apply u
  rw [← hvu] at hu
  refine ⟨v, (Bridge.conj11_vertex_iff (Bridge.toTour T hT) v).1 ?_⟩
  rw [invNum_iso hiso, invNum_iso (hiso.delete v)]
  exact hu

/-! ## Conjecture 11 and exact bounds -/

/-- Conjecture 11 up to `k + 2` holds iff every bound of `I_j`, `j ≤ k`, has
inversion number exactly `j + 1`. -/
theorem conj11_iff_boundsExact (k : ℕ) :
    (∀ n (T : Fin n → Fin n → Prop), IsTournament T → 0 < n → InvLe T (k + 2) →
      ∃ v, ∀ j, InvLe (deleteVertex T v) j → InvLe T (j + 1)) ↔
    (∀ j, j ≤ k → ∀ n (T : Fin n → Fin n → Prop), IsTournament T → IsBound j T →
      InvEq T (j + 1)) :=
  (Bridge.conj11_iff (k + 2)).symm.trans
    ((conj11_iff_allBoundsExact k).trans (Bridge.boundsExact_iff k))

/-- Every bound of `I_j`, `j ≤ k`, has inversion number `j + 1` iff, for every
`j ≤ k`, `inv(T) ≤ j` holds exactly when `T` has no `(j + 1)`-inversion-critical
subtournament. -/
theorem boundsExact_iff_noCritical (k : ℕ) :
    (∀ j, j ≤ k → ∀ n (T : Fin n → Fin n → Prop), IsTournament T → IsBound j T →
      InvEq T (j + 1)) ↔
    (∀ j, j ≤ k → ∀ n (T : Fin n → Fin n → Prop), IsTournament T →
      (InvLe T j ↔ ∀ S : Finset (Fin n), ¬ IsCritical (j + 1) (induced T S))) :=
  (Bridge.boundsExact_iff k).symm.trans
    ((allBoundsExact_iff_noIC2Needed k).trans (Bridge.noCritical_iff k))

/-- Every bound of `I_0` and of `I_1` is exact. -/
theorem boundsExact_one :
    ∀ j, j ≤ 1 → ∀ n (T : Fin n → Fin n → Prop), IsTournament T → IsBound j T →
      InvEq T (j + 1) :=
  (Bridge.boundsExact_iff 1).1 allBoundsExactUpTo_one

/-- Global equivalence: every nonempty finite tournament has a vertex deletion lowering
its inversion number by at most one iff every bound of every `I_k` has inversion number
`k + 1`. -/
theorem conj11_all_iff_boundsExact :
    (∀ n (T : Fin n → Fin n → Prop), IsTournament T → 0 < n →
      ∃ v, ∀ j, InvLe (deleteVertex T v) j → InvLe T (j + 1)) ↔
    (∀ k n (T : Fin n → Fin n → Prop), IsTournament T → IsBound k T →
      InvEq T (k + 1)) := by
  constructor
  · intro hAll k n T hT hB
    exact (conj11_iff_boundsExact k).1 (fun m S hS hm _ => hAll m S hS hm) k le_rfl n T hT hB
  · intro hAll n T hT hn
    have hinv2 : InvLe T (invNum (Bridge.toTour T hT) + 2) :=
      (Bridge.invLe_iff' T hT _).2 ((invNum_spec (Bridge.toTour T hT)).mono (by omega))
    exact (conj11_iff_boundsExact (invNum (Bridge.toTour T hT))).2
      (fun j _ m S hS hB => hAll j m S hS hB) n T hT hn hinv2

/-- Global equivalence: every bound of every `I_k` has inversion number `k + 1` iff, for
every `k`, `inv(T) ≤ k` holds exactly when `T` contains no `(k + 1)`-inversion-critical
subtournament. -/
theorem boundsExact_all_iff_noCritical :
    (∀ k n (T : Fin n → Fin n → Prop), IsTournament T → IsBound k T →
      InvEq T (k + 1)) ↔
    (∀ k n (T : Fin n → Fin n → Prop), IsTournament T →
      (InvLe T k ↔ ∀ S : Finset (Fin n), ¬ IsCritical (k + 1) (induced T S))) := by
  constructor
  · intro hAll k n T hT
    exact (boundsExact_iff_noCritical k).1 (fun j _ m S hS hB => hAll j m S hS hB) k le_rfl n T hT
  · intro hAll k n T hT hB
    exact (boundsExact_iff_noCritical k).2 (fun j _ m S hS => hAll j m S hS) k le_rfl n T hT hB

/-! ## Unions of consecutive critical classes -/

/-- A tournament in `IC_k ∪ IC_(k+1)` has at most `2 ^ (k + 3 * 4 ^ k) + 1`
vertices. -/
theorem card_le_of_isCritical_or_succ {V : Type} [Fintype V] (k : ℕ) (T : V → V → Prop)
    (hT : IsTournament T) (h : IsCritical k T ∨ IsCritical (k + 1) T) :
    Fintype.card V ≤ 2 ^ (k + 3 * 4 ^ k) + 1 := by
  rcases h with h | h
  · cases k with
    | zero =>
      have : IsEmpty V := ⟨fun v => by obtain ⟨j, hj, -⟩ := h.2 v; omega⟩
      simp
    | succ k =>
      have h1 := card_le_of_isCritical k T hT h
      have h4 : 4 ^ k ≤ 4 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
      have h2 : 2 ^ (k + 3 * 4 ^ k) ≤ 2 ^ (k + 1 + 3 * 4 ^ (k + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  · exact card_le_of_isCritical k T hT h

/-- The largest tournament in `IC_1 ∪ IC_2` has 6 vertices. -/
theorem maxCritical_one_or_two :
    IsGreatest {n | ∃ T : Fin n → Fin n → Prop, IsTournament T ∧
      (IsCritical 1 T ∨ IsCritical 2 T)} 6 := by
  obtain ⟨T, hT, hc⟩ := maxCritical_two.1
  refine ⟨⟨T, hT, Or.inr hc⟩, ?_⟩
  rintro n ⟨R, hR, hR1 | hR2⟩
  · exact le_trans (maxCritical_one.2 ⟨R, hR, hR1⟩) (by decide)
  · exact maxCritical_two.2 ⟨R, hR, hR2⟩

/-! ## Theorem 4: decycling matrices and the dijoin lower bound -/

/-- `tmr(T₁₀) = 2`. -/
theorem T10_tmrEq : TmrEq T10 2 := by
  rw [← Bridge.t10_eq]
  exact (Bridge.tmrEq_iff InversionCriticalM3.T10 2).2 tmr_T10

/-- Every one-vertex deletion of `T₁₀` has `tmr(T₁₀ - v) = 2`. -/
theorem T10_delete_tmrEq (v : Fin 10) : TmrEq (deleteVertex T10 v) 2 := by
  rw [← Bridge.t10_eq]
  exact (Bridge.tmrEq_iff (InversionCriticalM3.T10.delete v) 2).2 (tmr_T10_delete v)

/-- `T₁₀` has Property Z. -/
theorem T10_propertyZ : PropertyZ T10 := by
  rw [← Bridge.t10_eq]
  exact (Bridge.propertyZ_iff InversionCriticalM3.T10).2 propertyZ_T10

/-- `T₁₀` satisfies the certificate `(*)`: it has no bad decycling matrix. -/
theorem T10_no_bad_decycling (A : Matrix (Fin 10) (Fin 10) (ZMod 2)) :
    ¬ IsBadDecycling T10 A := by
  rw [← Bridge.t10_eq]
  exact fun h => starProp_T10 A ((Bridge.isBadDecycling_iff InversionCriticalM3.T10 A).1 h)

/-- A tournament with a bad decycling matrix has inversion number at most 2. -/
theorem invLe_two_of_isBadDecycling {V : Type} (O : V → V → Prop) (hO : IsTournament O)
    (A : Matrix V V (ZMod 2)) (h : IsBadDecycling O A) : InvLe O 2 :=
  (Bridge.invLe_iff' O hO 2).2 (hasInvLe_two_of_isBadDecyclingMatrix
    ((Bridge.isBadDecycling_iff (Bridge.toTour O hO) A).1 h))

/-- `C₃` has a bad decycling matrix, so the certificate `(*)` fails for `C₃`. -/
theorem exists_isBadDecycling_C3 : ∃ A : Matrix (Fin 3) (Fin 3) (ZMod 2), IsBadDecycling C3 A := by
  rw [← Bridge.c3_eq]
  by_contra h
  exact not_starProp_C3 fun A hA =>
    h ⟨A, (Bridge.isBadDecycling_iff InversionCriticalM3.C3 A).2 hA⟩

/-- Theorem 4 (Lemma 2): if `tmr(O) = 2`, `inv(O) > 2` and `P` has Property Z with
`tmr(P) = r`, then `O ⇒ P` has `tmr = r + 2`, has Property Z and has
`inv > r + 2`. -/
theorem dijoin_tmr_propertyZ {V W : Type} [Fintype V] [Fintype W] (O : V → V → Prop)
    (P : W → W → Prop) (hO : IsTournament O) (hP : IsTournament P) (r : ℕ)
    (hOt : TmrEq O 2) (hO2 : ¬ InvLe O 2) (hPt : TmrEq P r) (hPZ : PropertyZ P) :
    TmrEq (dijoin O P) (r + 2) ∧ PropertyZ (dijoin O P) ∧ ¬ InvLe (dijoin O P) (r + 2) := by
  have hOt' := (Bridge.tmrEq_iff (Bridge.toTour O hO) 2).1 hOt
  have hO2' : ¬ HasInvLe (Bridge.toTour O hO) 2 :=
    fun h => hO2 ((Bridge.invLe_iff' O hO 2).2 h)
  have hPt' := (Bridge.tmrEq_iff (Bridge.toTour P hP) r).1 hPt
  have hPZ' := (Bridge.propertyZ_iff (Bridge.toTour P hP)).1 hPZ
  obtain ⟨h1, h2, h3⟩ := lemma2_join_of_not_hasInvLe_two hOt' hO2' hPZ'
  rw [← Bridge.dijoin_eq' O P hO hP]
  refine ⟨(Bridge.tmrEq_iff (join (Bridge.toTour O hO) (Bridge.toTour P hP)) (r + 2)).2
    (by omega), (Bridge.propertyZ_iff (join (Bridge.toTour O hO) (Bridge.toTour P hP))).2 h2,
    fun h => ?_⟩
  have h4 := (invNum_le_iff _ _).2
    ((Bridge.invLe_iff (join (Bridge.toTour O hO) (Bridge.toTour P hP)) (r + 2)).1 h)
  omega

/-- `tmr` of the `j`-fold dijoin of `T₁₀` is `2j`. -/
theorem tmrEq_dijoinPow_T10 (j : ℕ) (hj : 1 ≤ j) : TmrEq (dijoinPow T10 j) (2 * j) := by
  rw [← Bridge.t10_eq]
  exact (Bridge.tmrEq_iff (joinPow InversionCriticalM3.T10 j) (2 * j)).2 (tmr_joinPow_T10 hj)

/-- The `j`-fold dijoin of `T₁₀` has Property Z. -/
theorem propertyZ_dijoinPow_T10 (j : ℕ) (hj : 1 ≤ j) : PropertyZ (dijoinPow T10 j) := by
  rw [← Bridge.t10_eq]
  exact (Bridge.propertyZ_iff (joinPow InversionCriticalM3.T10 j)).2 (propertyZ_joinPow_T10 hj)

/-- The `j`-fold dijoin of `T₁₀` is `(2j + 1)`-inversion-critical. -/
theorem isCritical_dijoinPow_T10 (j : ℕ) (hj : 1 ≤ j) :
    IsCritical (2 * j + 1) (dijoinPow T10 j) := by
  rw [← Bridge.t10_eq]
  exact (Bridge.isCritical_iff (by omega) (joinPow InversionCriticalM3.T10 j)).2
    (isInvCritical_joinPow_T10 hj)

/-- Every one-vertex deletion of the `j`-fold dijoin of `T₁₀` has inversion number
exactly `2j`. -/
theorem invEq_dijoinPow_T10_delete (j : ℕ) (hj : 1 ≤ j) (v : Fin j × Fin 10) :
    InvEq (deleteVertex (dijoinPow T10 j) v) (2 * j) := by
  rw [← Bridge.t10_eq]
  exact (Bridge.invEq_iff ((joinPow InversionCriticalM3.T10 j).delete v) (2 * j)).2
    (invNum_joinPow_T10_delete hj v)

/-- Lower bound `m_(2j+1) ≥ 10j`. -/
theorem exists_critical_ten_mul (j : ℕ) (hj : 1 ≤ j) :
    ∃ T : Fin (10 * j) → Fin (10 * j) → Prop, IsTournament T ∧ IsCritical (2 * j + 1) T :=
  Bridge.exists_critical_fin (by omega) (joinPow InversionCriticalM3.T10 j)
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm j 10))) (isInvCritical_joinPow_T10 hj)

/-- A bound of `I_(2j)` on `10j` vertices. -/
theorem exists_bound_ten_mul (j : ℕ) (hj : 1 ≤ j) :
    ∃ T : Fin (10 * j) → Fin (10 * j) → Prop, IsTournament T ∧ IsBound (2 * j) T :=
  Bridge.exists_bound_fin (joinPow InversionCriticalM3.T10 j)
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm j 10))) (isBound_joinPow_T10 hj)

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
  classical
  let Ot := Bridge.toTour O hO
  have hOt_tmr : tmr Ot = 2 := (Bridge.tmrEq_iff Ot 2).1 hOt
  have hOt_not2 : ¬ HasInvLe Ot 2 := fun h => hOc.1.2 2 (by decide) ((Bridge.invLe_iff Ot 2).2 h)
  have hdel2 : ∀ w : V, HasInvLe (Ot.delete w) 2 := fun w =>
    (Bridge.invLe_delete_iff Ot w 2).1 (hOdel w).1
  have hdel1 : ∀ w : V, ¬ HasInvLe (Ot.delete w) 1 := fun w h =>
    (hOdel w).2 1 (by decide) ((Bridge.invLe_delete_iff Ot w 1).2 h)
  have hdel0 : ∀ w : V, ¬ HasInvLe (Ot.delete w) 0 := fun w h =>
    hdel1 w (h.mono (by decide))
  have hdel_tmr : ∀ w : V, 2 ≤ tmr (Ot.delete w) := fun w =>
    two_mul_add_two_le_tmr_of_not_hasInvLe_odd (r := 0) (hdel1 w)
  obtain ⟨htmr, hZ, hinv⟩ := joinPow_tmr_propertyZ_invNum hOt_tmr hOt_not2 j hj
  have hdel_eq : ∀ v : Fin j × V, invNum ((joinPow Ot j).delete v) = 2 * j := fun v =>
    le_antisymm
      ((invNum_le_iff _ _).2 (hasInvLe_joinPow_delete_of_tmr_two hOt_tmr hdel2 hdel0 j hj v))
      ((two_mul_le_tmr_joinPow_delete hOt_tmr hdel_tmr j hj v).trans (tmr_le_invNum _))
  have hcrit : IsInvCritical (2 * j + 1) (joinPow Ot j) := by
    refine ⟨hinv, fun v => ?_⟩
    rw [show 2 * j + 1 - 1 = 2 * j by omega]
    exact (invNum_le_iff _ _).1 (le_of_eq (hdel_eq v))
  refine ⟨(Bridge.tmrEq_iff (joinPow Ot j) (2 * j)).2 htmr,
    (Bridge.propertyZ_iff (joinPow Ot j)).2 hZ,
    (Bridge.isCritical_iff (by omega) (joinPow Ot j)).2 hcrit,
    fun v => (Bridge.invEq_iff ((joinPow Ot j).delete v) (2 * j)).2 (hdel_eq v)⟩

/-! ## Theorem 5: the critical tournament T₁₃ -/

/-- `T₁₃` is 4-inversion-critical. -/
theorem isCritical_T13 : IsCritical 4 T13 := by
  rw [← Bridge.t13_eq]
  exact (Bridge.isCritical_iff (by decide) InversionCriticalM3.T13).2 isInvCritical_T13

/-- Every one-vertex deletion of `T₁₃` has inversion number exactly 3. -/
theorem invEq_T13_delete (v : Fin 13) : InvEq (deleteVertex T13 v) 3 := by
  rw [← Bridge.t13_eq]
  exact (Bridge.invEq_iff (InversionCriticalM3.T13.delete v) 3).2 (invNum_T13_delete v)

/-- `tmr(T₁₃) = 4`. -/
theorem T13_tmrEq : TmrEq T13 4 := by
  rw [← Bridge.t13_eq]
  exact (Bridge.tmrEq_iff InversionCriticalM3.T13 4).2 tmr_T13

/-- `T₁₃` restricted to its first 10 vertices is `T₁₀`. -/
theorem T13_restrict_T10 :
    ∀ x y : Fin 10, T13 (Fin.castAdd 3 x) (Fin.castAdd 3 y) ↔ T10 x y := by
  decide +kernel

/-- `inv(C₃ ⇒ T₁₃) = 5`. -/
theorem invEq_dijoin_C3_T13 : InvEq (dijoin C3 T13) 5 := by
  rw [← Bridge.c3_eq, ← Bridge.t13_eq, ← Bridge.dijoin_eq]
  exact (Bridge.invEq_iff (join InversionCriticalM3.C3 InversionCriticalM3.T13) 5).2
    invNum_join_C3_T13

/-- `T₁₀` is overfull: `inv(C₃ ⇒ T₁₀) = 3`. -/
theorem invEq_dijoin_C3_T10 : InvEq (dijoin C3 T10) 3 := by
  rw [← Bridge.c3_eq, ← Bridge.t10_eq, ← Bridge.dijoin_eq]
  exact (Bridge.invEq_iff (join InversionCriticalM3.C3 InversionCriticalM3.T10) 3).2
    (Eq.trans isOverfull_T10 invNum_T10)

/-- `T₁₃ ⇒ [C₃]_m` is `(4 + m)`-inversion-critical. -/
theorem isCritical_dijoin_T13 (m : ℕ) : IsCritical (4 + m) (dijoin T13 (dijoinPow C3 m)) :=
  Bridge.isCritical_of_iso (by omega) (Equiv.sumCongr (Equiv.refl _) (Bridge.c3Equiv m))
    (join InversionCriticalM3.T13 (dijoinC3 m)) (Bridge.dijoin_T13_edge m)
    (isInvCritical_join_T13_dijoinC3 m)

/-- Lower bound `m_k ≥ 3k + 1` for every `k ≥ 4`. -/
theorem exists_critical_three_mul_add_one (k : ℕ) (hk : 4 ≤ k) :
    ∃ T : Fin (3 * k + 1) → Fin (3 * k + 1) → Prop, IsTournament T ∧ IsCritical k T := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 4 + m := ⟨k - 4, by omega⟩
  exact Bridge.exists_critical_fin (by omega) (join InversionCriticalM3.T13 (dijoinC3 m))
    (finSumFinEquiv.trans (finCongr (by omega))) (isInvCritical_join_T13_dijoinC3 m)

/-- A bound of `I_k` on `3k + 4` vertices for every `k ≥ 3`. -/
theorem exists_bound_three_mul_add_four (k : ℕ) (hk : 3 ≤ k) :
    ∃ T : Fin (3 * k + 4) → Fin (3 * k + 4) → Prop, IsTournament T ∧ IsBound k T := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 3 + m := ⟨k - 3, by omega⟩
  exact Bridge.exists_bound_fin (join InversionCriticalM3.T13 (dijoinC3 m))
    (finSumFinEquiv.trans (finCongr (by omega))) (isBound_join_T13_dijoinC3 m)

end InversionCriticalM3.Statement
