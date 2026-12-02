/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import InversionCriticalM3.WordEncoding

import Mathlib.Tactic

/-!
# Unconditional All-`k` Upper Bound on Bounds of `I_k` and `m_k` (R20-5-2)

Formalizes Section 3 of the R20-5 proof (`runs/shadow/round20/R20-5/README.md`) and
Correction 1 of `docs/shadow/round20/R20-5/ERRATA.md`:

1. **General Residual / Up-Set Strict Chain Theorem (`minNonWord_length_le_card_states`):**
   - For any finite-state NFA `N : AllAcceptNFA Q Σ` in which every state accepts `[]` and
     whose language `N.lang` is closed under one-letter deletions, every minimal non-word `W`
     of `N.lang` satisfies `W.length ≤ Fintype.card Q`.
2. **Unconditional All-`k` Order Bounds (`bound_order_le`, `invCritical_order_le`):**
   - Instantiating the chain theorem with `N_k` (`Fintype.card (NfaState k) = 2 ^ (k + 3 * 4 ^ k)`):
     - Every bound `T` of `I_k` has `Fintype.card V ≤ 2 ^ (k + 3 * 4 ^ k) + 1`.
     - Every `k`-inversion-critical tournament (`k ≥ 1`) has
       `Fintype.card V ≤ 2 ^ (k - 1 + 3 * 4 ^ (k - 1)) + 1`.
   - Concrete values (incorporating `ERRATA.md` Correction 1):
     - `k = 1`: `≤ 9` (`2 ^ 3 + 1`),
     - `k = 2`: `≤ 8193` (`2 ^ 13 + 1`),
     - `k = 3`: `≤ 2 ^ 50 + 1`,
     - `k = 4`: `≤ 2 ^ 195 + 1` (NOT `2 ^ 50 + 1`).
3. **Subtournament Decidability Theorem (`hasInvLe_iff_subtournaments_le`):**
   - Every finite tournament `T` satisfies `HasInvLe T k` iff every induced subtournament of `T`
     on at most `2 ^ (k + 3 * 4 ^ k) + 1` vertices satisfies `HasInvLe · k`.
-/

@[expose] public section

namespace InversionCriticalM3

open Finset

/-! ## 1. General Residual / Up-Set Strict Chain Theorem -/

/-- A nondeterministic finite automaton in which every state accepts the empty word. -/
structure AllAcceptNFA (Q : Type*) (α : Type*) where
  start : Set Q
  step : Q → α → Q → Prop

/-- Multi-step run of an `AllAcceptNFA`. -/
def AllAcceptNFA.runFrom {Q α : Type*} (N : AllAcceptNFA Q α) : Q → List α → Q → Prop
  | q, [], q' => q' = q
  | q, a :: w, q'' => ∃ q', N.step q a q' ∧ N.runFrom q' w q''

/-- Language accepted from state `q` (every state accepts `[]`). -/
def AllAcceptNFA.langFrom {Q α : Type*} (N : AllAcceptNFA Q α) (q : Q) : Set (List α) :=
  {w | ∃ q', N.runFrom q w q'}

/-- Language accepted by `N` from any start state. -/
def AllAcceptNFA.lang {Q α : Type*} (N : AllAcceptNFA Q α) : Set (List α) :=
  {w | ∃ q ∈ N.start, w ∈ N.langFrom q}

/-- Left residual `u⁻¹ L = {v | u ++ v ∈ L}`. -/
def leftResidual {α : Type*} (L : Set (List α)) (u : List α) : Set (List α) :=
  {v | u ++ v ∈ L}

/-- A language is deletion-closed (subword-closed) iff removing any letter preserves membership. -/
def IsDeletionClosed {α : Type*} (L : Set (List α)) : Prop :=
  ∀ w : List α, w ∈ L → ∀ i : Fin w.length, w.eraseIdx i.val ∈ L

theorem AllAcceptNFA.nil_mem_langFrom {Q α : Type*} (N : AllAcceptNFA Q α) (q : Q) :
    [] ∈ N.langFrom q :=
  ⟨q, rfl⟩

theorem AllAcceptNFA.runFrom_append {Q α : Type*} (N : AllAcceptNFA Q α)
    (q : Q) (u v : List α) (q'' : Q) :
    N.runFrom q (u ++ v) q'' ↔ ∃ q', N.runFrom q u q' ∧ N.runFrom q' v q'' := by
  induction u generalizing q with
  | nil => simp [AllAcceptNFA.runFrom]
  | cons a u ih =>
    simp only [List.cons_append, AllAcceptNFA.runFrom]
    constructor
    · rintro ⟨q₁, hstep, hrest⟩
      obtain ⟨q', hu, hv⟩ := (ih q₁).1 hrest
      exact ⟨q', ⟨q₁, hstep, hu⟩, hv⟩
    · rintro ⟨q', ⟨q₁, hstep, hu⟩, hv⟩
      exact ⟨q₁, hstep, (ih q₁).2 ⟨q', hu, hv⟩⟩

private lemma eraseIdx_take_succ_append {α : Type*} (W v : List α) (i : ℕ) (hi : i < W.length) :
    (W.take (i + 1) ++ v).eraseIdx i = W.take i ++ v := by
  have htake : W.take (i + 1) = W.take i ++ [W[i]] := List.take_succ_eq_append_getElem hi
  have hlen : (W.take i).length = i := List.length_take_of_le (le_of_lt hi)
  rw [htake, List.append_assoc, List.singleton_append]
  rw [List.eraseIdx_append_of_length_le (by omega)]
  rw [hlen, Nat.sub_self]
  rfl

private lemma take_append_drop_succ_eq_eraseIdx {α : Type*} (W : List α) (i : ℕ) (hi : i < W.length) :
    W.take i ++ W.drop (i + 1) = W.eraseIdx i := by
  have h1 : W = W.take i ++ W[i] :: W.drop (i + 1) := by
    have htake : W.take i ++ W.drop i = W := List.take_append_drop i W
    have hdrop : W.drop i = W[i] :: W.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [hdrop] at htake
    exact htake.symm
  have hlen : (W.take i).length = i := List.length_take_of_le (le_of_lt hi)
  conv_rhs => rw [h1]
  rw [List.eraseIdx_append_of_length_le (by omega), hlen, Nat.sub_self]
  rfl

/-- **General Residual / Up-Set Strict Chain Theorem:**
If `N` is a finite-state NFA in which every state accepts `[]` and `N.lang` is deletion-closed,
then every minimal non-word `W` of `N.lang` has length at most `Fintype.card Q`. -/
theorem minNonWord_length_le_card_states {Q α : Type*} [Fintype Q]
    (N : AllAcceptNFA Q α) (hdel : IsDeletionClosed N.lang)
    (W : List α) (hmin : IsMinNonWord N.lang W) :
    W.length ≤ Fintype.card Q := by
  classical
  let R : ℕ → Set (List α) := fun i => leftResidual N.lang (W.take i)
  let U : ℕ → Finset Q := fun i => Finset.univ.filter (fun q => N.langFrom q ⊆ R i)
  have hR_mono : ∀ i, i < W.length → R (i + 1) ⊆ R i := by
    intro i hi v hv
    change W.take (i + 1) ++ v ∈ N.lang at hv
    change W.take i ++ v ∈ N.lang
    have hlt : i < (W.take (i + 1) ++ v).length := by
      simp [List.length_take_of_le (Nat.succ_le_of_lt hi)]
      omega
    have herase := hdel (W.take (i + 1) ++ v) hv ⟨i, hlt⟩
    rw [eraseIdx_take_succ_append W v i hi] at herase
    exact herase
  have hR_strict : ∀ i, i < W.length → W.drop (i + 1) ∈ R i ∧ W.drop (i + 1) ∉ R (i + 1) := by
    intro i hi
    constructor
    · change W.take i ++ W.drop (i + 1) ∈ N.lang
      rw [take_append_drop_succ_eq_eraseIdx W i hi]
      exact hmin.2 ⟨i, hi⟩
    · change W.take (i + 1) ++ W.drop (i + 1) ∉ N.lang
      rw [List.take_append_drop]
      exact hmin.1
  have hR_eq_union : ∀ i, ∀ v, v ∈ R i ↔ ∃ q ∈ U i, v ∈ N.langFrom q := by
    intro i v
    constructor
    · intro hv
      obtain ⟨q₀, hq₀, qf, hrun⟩ := hv
      obtain ⟨q, hrun1, hrun2⟩ := (N.runFrom_append q₀ (W.take i) v qf).1 hrun
      refine ⟨q, ?_, ⟨qf, hrun2⟩⟩
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      intro w ⟨qf', hw⟩
      exact ⟨q₀, hq₀, qf', (N.runFrom_append q₀ (W.take i) w qf').2 ⟨q, hrun1, hw⟩⟩
    · rintro ⟨q, hq, hv⟩
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact hq hv
  have hU_strict : ∀ i, i < W.length → (U (i + 1)).card + 1 ≤ (U i).card := by
    intro i hi
    have hsub : U (i + 1) ⊆ U i := by
      intro q hq
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact Set.Subset.trans hq (hR_mono i hi)
    have hne : U (i + 1) ≠ U i := by
      intro heq
      obtain ⟨hmem, hnot⟩ := hR_strict i hi
      rw [hR_eq_union i, ← heq, ← hR_eq_union (i + 1)] at hmem
      exact hnot hmem
    have hss : U (i + 1) ⊂ U i := Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩
    exact Finset.card_lt_card hss
  have hU_end : U W.length = ∅ := by
    ext q
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hsub
    have hnil : [] ∈ R W.length := hsub (N.nil_mem_langFrom q)
    change W.take W.length ++ [] ∈ N.lang at hnil
    rw [List.take_length, List.append_nil] at hnil
    exact hmin.1 hnil
  have hdesc : ∀ j, j ≤ W.length → j ≤ (U (W.length - j)).card := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ d ih =>
      intro hd
      have hlt : W.length - (d + 1) < W.length := by omega
      have hstep := hU_strict (W.length - (d + 1)) hlt
      have heq : W.length - (d + 1) + 1 = W.length - d := by omega
      rw [heq] at hstep
      have hih := ih (by omega)
      omega
  have h0 : W.length ≤ (U 0).card := by
    have h := hdesc W.length (le_refl W.length)
    rwa [Nat.sub_self] at h
  exact le_trans h0 (Finset.card_le_univ (U 0))

/-! ## 2. Instantiation with `N_k` and Unconditional All-`k` Upper Bounds -/

/-- Package `N_k` from `WordEncoding.lean` as an `AllAcceptNFA`. -/
def invNFA (k : ℕ) : AllAcceptNFA (NfaState k) (Letter k) where
  start := nfaStart k
  step := nfaStep

private lemma invNFA_runFrom_iff {k : ℕ} (s : NfaState k) (W : List (Letter k)) (s' : NfaState k) :
    (invNFA k).runFrom s W s' ↔ nfaRunFrom s W s' := by
  induction W generalizing s with
  | nil => rfl
  | cons a w ih =>
    simp only [AllAcceptNFA.runFrom, nfaRunFrom, invNFA]
    constructor
    · rintro ⟨s₁, h1, h2⟩
      exact ⟨s₁, h1, (ih s₁).1 h2⟩
    · rintro ⟨s₁, h1, h2⟩
      exact ⟨s₁, h1, (ih s₁).2 h2⟩

theorem invNFA_lang_eq_wordLang (k : ℕ) : (invNFA k).lang = wordLang k := by
  ext W
  rw [mem_wordLang_iff_nfaAccepts]
  change (∃ q ∈ nfaStart k, ∃ q', (invNFA k).runFrom q W q') ↔ _
  simp only [invNFA_runFrom_iff]
  rfl

/-- Explicit upper bound `2 ^ (k + 3 * 4 ^ k)` on the length of every minimal non-word of `L_k`. -/
theorem minNonWord_wordLang_length_le (k : ℕ) (W : List (Letter k))
    (hmin : IsMinNonWord (wordLang k) W) :
    W.length ≤ 2 ^ (k + 3 * 4 ^ k) := by
  have hdel : IsDeletionClosed (invNFA k).lang := by
    rw [invNFA_lang_eq_wordLang]
    intro w hw i
    exact wordLang_eraseIdx hw i
  rw [← invNFA_lang_eq_wordLang] at hmin
  have h := minNonWord_length_le_card_states (invNFA k) hdel W hmin
  rwa [card_nfaState] at h

/-- **Theorem B (R20-5-2, Bound Order Upper Bound):**
For every `k : ℕ`, every bound `T` of `I_k` on a finite vertex set `V` has at most
`2 ^ (k + 3 * 4 ^ k) + 1` vertices. -/
theorem bound_order_le {V : Type*} [Fintype V] (k : ℕ) (T : Tournament V)
    (hB : IsBound k T) :
    Fintype.card V ≤ 2 ^ (k + 3 * 4 ^ k) + 1 := by
  obtain ⟨W, hlen, hmin, _⟩ := (isBound_iff_exists_minNonWord k T).1 hB
  have hW := minNonWord_wordLang_length_le k W hmin
  omega

/-- **Theorem B (R20-5-2, `k`-Inversion-Critical Order Upper Bound):**
For every `k ≥ 1`, every `k`-inversion-critical tournament `T` has at most
`2 ^ (k - 1 + 3 * 4 ^ (k - 1)) + 1` vertices. -/
theorem invCritical_order_le {V : Type*} [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    (T : Tournament V) (hC : IsInvCritical k T) :
    Fintype.card V ≤ 2 ^ (k - 1 + 3 * 4 ^ (k - 1)) + 1 :=
  bound_order_le (k - 1) T (hC.isBound hk)

/-- Concrete R20-5-2 bound at `k = 1` (`m_1 ≤ 9`). -/
theorem invCritical_order_le_one {V : Type*} [Fintype V] (T : Tournament V)
    (hC : IsInvCritical 1 T) : Fintype.card V ≤ 9 := by
  have h := invCritical_order_le (by omega) T hC
  simpa using h

/-- Concrete R20-5-2 bound at `k = 2` (`m_2 ≤ 8193`). -/
theorem invCritical_order_le_two {V : Type*} [Fintype V] (T : Tournament V)
    (hC : IsInvCritical 2 T) : Fintype.card V ≤ 8193 := by
  have h := invCritical_order_le (by omega) T hC
  simpa using h

/-- Concrete R20-5-2 bound at `k = 3` (`m_3 ≤ 2 ^ 50 + 1`). -/
theorem invCritical_order_le_three {V : Type*} [Fintype V] (T : Tournament V)
    (hC : IsInvCritical 3 T) : Fintype.card V ≤ 2 ^ 50 + 1 := by
  have h := invCritical_order_le (by omega) T hC
  simpa using h

/-- Concrete R20-5-2 bound at `k = 4` (`m_4 ≤ 2 ^ 195 + 1`, incorporating `ERRATA.md` Correction 1). -/
theorem invCritical_order_le_four {V : Type*} [Fintype V] (T : Tournament V)
    (hC : IsInvCritical 4 T) : Fintype.card V ≤ 2 ^ 195 + 1 := by
  have h := invCritical_order_le (by omega) T hC
  simpa using h

/-! ## 3. Minimal Obstruction Extraction and Subtournament Decidability -/

/-- Every finite tournament outside `I_k` contains an induced subtournament that is a
bound of `I_k`. -/
theorem exists_bound_subtournament {V : Type*} [Fintype V] (k : ℕ) (T : Tournament V)
    (hnot : ¬ HasInvLe T k) :
    ∃ S : Finset V, IsBound k (T.induceFinset S) := by
  classical
  suffices h : ∀ n (S : Finset V), S.card = n → ¬ HasInvLe (T.induceFinset S) k →
      ∃ S' : Finset V, S' ⊆ S ∧ IsBound k (T.induceFinset S') by
    have huniv : ¬ HasInvLe (T.induceFinset Finset.univ) k := by
      intro hinv
      let e : V ≃ {x : V // x ∈ (Finset.univ : Finset V)} :=
        { toFun := fun x => ⟨x, Finset.mem_univ x⟩
          invFun := Subtype.val
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hiso : Iso T (T.induceFinset Finset.univ) := ⟨e, fun _ _ => Iff.rfl⟩
      exact hnot ((HasInvLe.iso hiso).2 hinv)
    obtain ⟨S', _, hB⟩ := h (Finset.univ : Finset V).card Finset.univ rfl huniv
    exact ⟨S', hB⟩
  intro n
  induction n with
  | zero =>
    intro S hcard hnotS
    have hemp : S = ∅ := Finset.card_eq_zero.1 hcard
    subst hemp
    exfalso
    apply hnotS
    have h0 : HasInvLe (T.induceFinset (∅ : Finset V)) 0 := by
      rw [hasInvLe_zero_iff, isAcyclic_iff_isTransitive]
      intro ⟨x, hx⟩
      exact False.elim (Finset.notMem_empty x hx)
    exact h0.mono (Nat.zero_le k)
  | succ m ih =>
    intro S hcard hnotS
    by_cases hall : ∀ v : {x : V // x ∈ S}, HasInvLe ((T.induceFinset S).delete v) k
    · exact ⟨S, Finset.Subset.refl S, hnotS, hall⟩
    · push Not at hall
      obtain ⟨⟨v, hv⟩, hnot_del⟩ := hall
      let S₁ : Finset V := S.erase v
      have hcard1 : S₁.card = m := by
        rw [Finset.card_erase_of_mem hv, hcard]
        omega
      have hiso : Iso ((T.induceFinset S).delete ⟨v, hv⟩) (T.induceFinset S₁) := by
        refine ⟨{
          toFun := fun x => ⟨x.1.1, Finset.mem_erase.2 ⟨fun h => x.2 (Subtype.ext h), x.1.2⟩⟩
          invFun := fun y => ⟨⟨y.1, Finset.mem_of_mem_erase y.2⟩,
            fun h => (Finset.mem_erase.1 y.2).1 (congrArg Subtype.val h)⟩
          left_inv := fun x => by ext; rfl
          right_inv := fun y => by ext; rfl }, fun _ _ => Iff.rfl⟩
      have hnotS1 : ¬ HasInvLe (T.induceFinset S₁) k := fun h => hnot_del ((HasInvLe.iso hiso).2 h)
      obtain ⟨S', hsub, hB⟩ := ih S₁ hcard1 hnotS1
      exact ⟨S', Finset.Subset.trans hsub (Finset.erase_subset v S), hB⟩

/-- **Subtournament Decidability Theorem (R20-5-2):**
For every `k : ℕ` and every finite tournament `T`, `inv(T) ≤ k` iff every induced
subtournament of `T` on at most `2 ^ (k + 3 * 4 ^ k) + 1` vertices has `inv ≤ k`. -/
theorem hasInvLe_iff_subtournaments_le {V : Type*} [Fintype V] (k : ℕ) (T : Tournament V) :
    HasInvLe T k ↔
      ∀ S : Finset V, S.card ≤ 2 ^ (k + 3 * 4 ^ k) + 1 → HasInvLe (T.induceFinset S) k := by
  constructor
  · intro hT S _
    exact hT.induceFinset S
  · intro hall
    by_contra hnot
    obtain ⟨S, hB⟩ := exists_bound_subtournament k T hnot
    have hcard : S.card ≤ 2 ^ (k + 3 * 4 ^ k) + 1 := by
      have h := bound_order_le k (T.induceFinset S) hB
      simpa [Fintype.card_coe] using h
    exact hB.1 (hall S hcard)

end InversionCriticalM3
