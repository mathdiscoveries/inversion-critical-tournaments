/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import InversionCriticalM3.K1Automaton

import Mathlib.Tactic

/-!
# Unconditional Conjecture 11 Equivalences, Aubian et al. `f_T`, and Parameterized `m_3 = 10` Bridge

This module cleanly separates:

1. **100% Unconditional Theorems (ZERO computational hypotheses):**
   - `subtournaments_le_nine_insufficient`: `10` cannot be lowered in the `inv ≤ 2` subtournament
     criterion (witnessed unconditionally by `T10`).
   - Exact equivalence of Alon–Powierski–Savery–Scott–Wilmer (SIDMA 2024) Conjecture 11 on
     tournaments with both "every bound of `I_j` has `inv = j + 1`" and "dropping
     `IC_{j+2}` from the forbidden-subtournament characterization of `I_j`":
     - Bounded version `conj11_iff_allBoundsExact` and `allBoundsExact_iff_noIC2Needed`.
     - Global all-`k` versions `conj11_all_iff_allBoundsExact` and `allBoundsExact_all_iff_noIC2Needed`.
   - Unconditional `AllBoundsExactUpTo 1`, `Conj11UpTo 3`, and `NoIC2NeededUpTo 1` (using the
     unconditional pure-kernel proofs for `L_0` in `SmallCasesAndT10.lean` and `L_1` in
     `K1Automaton.lean`).
   - Aubian et al. (Theorem 1.13) definitions `aubianP k := max (m_k) (m_{k+1})` and
     `aubianFT k₁ k₂ := k₂ + 2 * aubianP k₁` (their explicit choice inside the proof of
     Theorem 1.13, not necessarily the least integer that works),
     with unconditional all-`k` explicit bounds `aubianP_le` and `aubianFT_le`, plus exact
     unconditional `aubianP 1 = 6` and `aubianFT 1 k₂ = k₂ + 12`.
2. **Minimal, Non-Circular Parameterized `L_2` Census Bridge (`FiniteAutomatonCensusHyp`):**
   - `FiniteAutomatonCensusHyp` is passed as an explicit theorem hypothesis (NEVER a Lean `axiom`),
     encapsulating ONLY the two finite computational outputs of the `18,237`-state minimal DFA
     census of `L_2` (`161,956` minimal non-words, `1,328` classes; reported by a companion verification archive that is not shipped or pinned in this package,
     so these figures are reported, not checked here):
     - every minimal non-word of `L_2` has length `≤ 9`;
     - every minimal non-word `W` of `L_2` satisfies `HasInvLe (wordTournament W) 3`.
   - Derives `maxInvCriticalOrder 3 = 10` (`m_3 = 10`, settling Alon et al. Question 4 and
     Bang-Jensen–da Silva–Havet Problem 1.14 at `k = 3`), `maxBoundOrder 2 = 10` (settling
     Pouzet–Si Kaddour–Thatte DMTCS 23:2 (2022) Question 3.4 at `m = 2`),
     the sharp `≤ 10`-vertex subtournament criterion for `inv ≤ 2`, Aubian et al.'s choice
     `aubianFT 2 k₂ = k₂ + 20`, and the `inv ≤ 4` Conjecture 11 companion.
-/

@[expose] public section

namespace InversionCriticalM3

open Finset

/-! ## 1. Unconditional Sharpness of `10` at `k = 2` -/

/-- Unconditional sharpness witness: `10` cannot be lowered to `9` in the subtournament criterion
for `inv(T) ≤ 2`, because `T10` has `inv(T10) = 3` while every subtournament on `≤ 9` vertices
misses at least one vertex and therefore has `inv ≤ 2`. -/
theorem subtournaments_le_nine_insufficient :
    ∃ T : Tournament (Fin 10),
      ¬ HasInvLe T 2 ∧
      ∀ S : Finset (Fin 10), S.card ≤ 9 → HasInvLe (T.induceFinset S) 2 := by
  refine ⟨T10, not_hasInvLe_T10_two, ?_⟩
  intro S hcard
  have hlt : S.card < (Finset.univ : Finset (Fin 10)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hne : S ≠ Finset.univ := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  obtain ⟨v, hv⟩ : ∃ v : Fin 10, v ∉ S := by
    by_contra hall
    push Not at hall
    exact hne (Finset.eq_univ_iff_forall.2 hall)
  let emb : {x : Fin 10 // x ∈ S} → {x : Fin 10 // x ≠ v} := fun x =>
    ⟨x.1, fun heq => hv (heq ▸ x.2)⟩
  have hemb_inj : Function.Injective emb := fun x y h =>
    Subtype.ext (congrArg (fun t : {z : Fin 10 // z ≠ v} => t.1) h)
  have hsub : HasInvLe ((T10.delete v).comap emb hemb_inj) 2 :=
    (hasInvLe_T10_delete_two v).comap emb hemb_inj
  have hiso : Iso ((T10.delete v).comap emb hemb_inj) (T10.induceFinset S) :=
    ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩
  exact (HasInvLe.iso hiso).1 hsub

/-! ## 2. Unconditional Conjecture 11 Equivalences -/

/-- Tournament case of Alon–Powierski–Savery–Scott–Wilmer Conjecture 11 for all tournaments of
inversion number at most `K`. -/
def Conj11UpTo (K : ℕ) : Prop :=
  ∀ (n : ℕ) (T : Tournament (Fin n)), 0 < n → invNum T ≤ K →
    ∃ v : Fin n, invNum T ≤ invNum (T.delete v) + 1

/-- Every bound of `I_j` (for every `j ≤ k`) has inversion number exactly `j + 1` (i.e., is
`(j + 1)`-inversion-critical). -/
def AllBoundsExactUpTo (k : ℕ) : Prop :=
  ∀ j, j ≤ k → ∀ (n : ℕ) (T : Tournament (Fin n)), IsBound j T → invNum T = j + 1

/-- For every `j ≤ k`, `IC_{j+2}` is never needed in the forbidden-subtournament characterization
of `I_j`: `inv(T) ≤ j` iff `T` contains no member of `IC_{j+1}`. -/
def NoIC2NeededUpTo (k : ℕ) : Prop :=
  ∀ j, j ≤ k → ∀ (n : ℕ) (T : Tournament (Fin n)),
    HasInvLe T j ↔ ∀ S : Finset (Fin n), ¬ IsInvCritical (j + 1) (T.induceFinset S)

/-- **Unconditional Conjecture 11 Equivalence I (Bounded):**
Conjecture 11 holds for all tournaments with `inv(T) ≤ k + 2` iff every bound of `I_j`
(`j ≤ k`) has inversion number `j + 1`. -/
theorem conj11_iff_allBoundsExact (k : ℕ) :
    Conj11UpTo (k + 2) ↔ AllBoundsExactUpTo k := by
  constructor
  · intro hConj j hj n T hB
    have hpos : 0 < n := by
      obtain ⟨v⟩ := hB.nonempty
      exact Fin.pos v
    have hle : invNum T ≤ k + 2 := le_trans hB.invNum_le (by omega)
    obtain ⟨v, hv⟩ := hConj n T hpos hle
    have hdel : invNum (T.delete v) ≤ j := (invNum_le_iff _ _).2 (hB.2 v)
    have hge : j + 1 ≤ invNum T := hB.invNum_ge
    omega
  · intro hExact n T hpos hinv
    by_contra hno
    push Not at hno
    have hge2 : 2 ≤ invNum T := by
      have hv := hno ⟨0, hpos⟩
      omega
    let j : ℕ := invNum T - 2
    have hj : j ≤ k := by omega
    have hB : IsBound j T := by
      refine ⟨?_, ?_⟩
      · rw [← lt_invNum_iff]
        omega
      · intro v
        rw [← invNum_le_iff]
        have hv := hno v
        omega
    have heq := hExact j hj n T hB
    omega

/-- **Unconditional Conjecture 11 Equivalence II (Bounded):**
Every bound of `I_j` (`j ≤ k`) has inversion number `j + 1` iff for every `j ≤ k`, `inv(T) ≤ j`
is characterized solely by forbidding `IC_{j+1}` (dropping `IC_{j+2}` from Alon et al.'s criterion). -/
theorem allBoundsExact_iff_noIC2Needed (k : ℕ) :
    AllBoundsExactUpTo k ↔ NoIC2NeededUpTo k := by
  constructor
  · intro hExact j hj n T
    constructor
    · intro hT S hCrit
      have hS : invNum (T.induceFinset S) ≤ j := (invNum_le_iff _ _).2 (hT.induceFinset S)
      have hEq := hCrit.1
      omega
    · intro hNo
      by_contra hnot
      obtain ⟨S, hB⟩ := exists_bound_subtournament j T hnot
      let e : {x : Fin n // x ∈ S} ≃ Fin S.card :=
        (Fintype.equivFin {x : Fin n // x ∈ S}).trans (finCongr (Fintype.card_coe S))
      have hiso : Iso (T.induceFinset S) ((T.induceFinset S).reindex e) :=
        (T.induceFinset S).reindexIso e
      have hB' : IsBound j ((T.induceFinset S).reindex e) := (IsBound.iso hiso).1 hB
      have hinv' : invNum ((T.induceFinset S).reindex e) = j + 1 := hExact j hj S.card _ hB'
      have hinv : invNum (T.induceFinset S) = j + 1 := (invNum_iso hiso).trans hinv'
      exact hNo S (hB.isInvCritical_of_invNum_eq hinv)
  · intro hNo j hj n T hB
    have hiff := hNo j hj n T
    have hex : ∃ S : Finset (Fin n), IsInvCritical (j + 1) (T.induceFinset S) := by
      by_contra hall
      push Not at hall
      exact hB.1 (hiff.2 hall)
    obtain ⟨S, hCrit⟩ := hex
    have hSuniv : S = Finset.univ := by
      by_contra hne
      obtain ⟨v, hv⟩ : ∃ v : Fin n, v ∉ S := by
        by_contra hall
        push Not at hall
        exact hne (Finset.eq_univ_iff_forall.2 hall)
      let emb : {x : Fin n // x ∈ S} → {x : Fin n // x ≠ v} := fun x =>
        ⟨x.1, fun heq => hv (heq ▸ x.2)⟩
      have hemb_inj : Function.Injective emb := fun x y h =>
        Subtype.ext (congrArg (fun t : {z : Fin n // z ≠ v} => t.1) h)
      have hsub : HasInvLe ((T.delete v).comap emb hemb_inj) j :=
        (hB.2 v).comap emb hemb_inj
      have hiso : Iso ((T.delete v).comap emb hemb_inj) (T.induceFinset S) :=
        ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩
      have hS_le : invNum (T.induceFinset S) ≤ j :=
        (invNum_le_iff _ _).2 ((HasInvLe.iso hiso).1 hsub)
      have hEq := hCrit.1
      omega
    subst hSuniv
    let eUniv : Fin n ≃ {x : Fin n // x ∈ (Finset.univ : Finset (Fin n))} :=
      { toFun := fun x => ⟨x, Finset.mem_univ x⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hiso : Iso T (T.induceFinset Finset.univ) := ⟨eUniv, fun _ _ => Iff.rfl⟩
    rw [invNum_iso hiso]
    exact hCrit.1

/-- **Unconditional Conjecture 11 Global Equivalence I:**
Conjecture 11 holds for all finite tournaments iff every bound of every `I_k` has `inv = k + 1`. -/
theorem conj11_all_iff_allBoundsExact :
    (∀ (n : ℕ) (T : Tournament (Fin n)), 0 < n →
      ∃ v : Fin n, invNum T ≤ invNum (T.delete v) + 1) ↔
    (∀ (k n : ℕ) (T : Tournament (Fin n)), IsBound k T → invNum T = k + 1) := by
  constructor
  · intro hAll k n T hB
    have hConj : Conj11UpTo (k + 2) := fun m S hm _ => hAll m S hm
    exact ((conj11_iff_allBoundsExact k).1 hConj) k (le_refl k) n T hB
  · intro hAll n T hpos
    have hExact : AllBoundsExactUpTo (invNum T) := fun j _ m S hB => hAll j m S hB
    exact ((conj11_iff_allBoundsExact (invNum T)).2 hExact) n T hpos (by omega)

/-- **Unconditional Conjecture 11 Global Equivalence II:**
Every bound of every `I_k` has `inv = k + 1` iff for every `k`, `I_k` is characterized solely
by forbidding `IC_{k+1}`. -/
theorem allBoundsExact_all_iff_noIC2Needed :
    (∀ (k n : ℕ) (T : Tournament (Fin n)), IsBound k T → invNum T = k + 1) ↔
    (∀ (k n : ℕ) (T : Tournament (Fin n)),
      HasInvLe T k ↔ ∀ S : Finset (Fin n), ¬ IsInvCritical (k + 1) (T.induceFinset S)) := by
  constructor
  · intro hAll k n T
    have hExact : AllBoundsExactUpTo k := fun j _ m S hB => hAll j m S hB
    exact ((allBoundsExact_iff_noIC2Needed k).1 hExact) k (le_refl k) n T
  · intro hAll k n T hB
    have hNo : NoIC2NeededUpTo k := fun j _ m S => hAll j m S
    exact ((allBoundsExact_iff_noIC2Needed k).2 hNo) k (le_refl k) n T hB

/-- Unconditional pure-kernel verification of `AllBoundsExactUpTo 1` (combining `k = 0` from
`SmallCasesAndT10.lean` and `k = 1` from `K1Automaton.lean`). -/
theorem allBoundsExactUpTo_one : AllBoundsExactUpTo 1 := by
  intro j hj n T hB
  have hcase : j = 0 ∨ j = 1 := by omega
  rcases hcase with rfl | rfl
  · exact (bound_zero_card_and_iso T hB).2.1
  · exact (bound_one_card_le_and_invNum T hB).2.1

/-- Unconditional pure-kernel verification of `Conj11UpTo 3`. -/
theorem conj11UpTo_three : Conj11UpTo 3 :=
  (conj11_iff_allBoundsExact 1).2 allBoundsExactUpTo_one

/-- Unconditional pure-kernel verification of `NoIC2NeededUpTo 1`. -/
theorem noIC2NeededUpTo_one : NoIC2NeededUpTo 1 :=
  (allBoundsExact_iff_noIC2Needed 1).1 allBoundsExactUpTo_one

/-! ## 3. Aubian et al. `p(k)` and `f_T(k₁, k₂)` -/

/-- `p(k) = max(m_k, m_{k+1})`: for positive `k ≥ 1`, the maximum order of a tournament in
`IC_k ∪ IC_{k+1}` (Aubian et al., Theorem 1.13). At `k = 0`, `m_0 = 0` by convention in
`maxInvCriticalOrder`, so `aubianP 0 = maxInvCriticalOrder 1` (the maximum order in `IC_1`). -/
noncomputable def aubianP (k : ℕ) : ℕ :=
  max (maxInvCriticalOrder k) (maxInvCriticalOrder (k + 1))

/-- Aubian et al.'s explicit choice `f_T(k₁, k₂) = k₂ + 2 * p(k₁)` made inside the proof of
Theorem 1.13 (their choice inside the proof, not necessarily the least integer that works). -/
noncomputable def aubianFT (k₁ k₂ : ℕ) : ℕ :=
  k₂ + 2 * aubianP k₁

/-- Unconditional all-`k` explicit upper bound on `p(k)`. -/
theorem aubianP_le (k : ℕ) : aubianP k ≤ 2 ^ (k + 3 * 4 ^ k) + 1 := by
  unfold aubianP
  apply max_le
  · cases k with
    | zero =>
      unfold maxInvCriticalOrder
      simp
    | succ m =>
      have hm := (maxInvCriticalOrder_sandwich (k := m + 1) (by omega)).2
      have hexp : m + 3 * 4 ^ m ≤ (m + 1) + 3 * 4 ^ (m + 1) := by
        have hpow : 4 ^ m ≤ 4 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ m)
        omega
      have h2 : 2 ^ (m + 3 * 4 ^ m) ≤ 2 ^ ((m + 1) + 3 * 4 ^ (m + 1)) :=
        Nat.pow_le_pow_right (by omega) hexp
      simp only [Nat.add_sub_cancel] at hm
      omega
  · have h := (maxInvCriticalOrder_sandwich (k := k + 1) (by omega)).2
    simpa using h

/-- Unconditional all-`k` explicit upper bound on Aubian et al.'s choice `f_T(k₁, k₂)`. -/
theorem aubianFT_le (k₁ k₂ : ℕ) :
    aubianFT k₁ k₂ ≤ k₂ + 2 * (2 ^ (k₁ + 3 * 4 ^ k₁) + 1) := by
  unfold aubianFT
  have h := aubianP_le k₁
  omega

/-- Unconditional exact value `p(1) = max(m_1, m_2) = 6`. -/
theorem aubianP_one : aubianP 1 = 6 := by
  unfold aubianP
  rw [maxInvCriticalOrder_one, maxInvCriticalOrder_two]
  decide

/-- Unconditional exact value of Aubian et al.'s choice at `k₁ = 1`: `f_T(1, k₂) = k₂ + 12`. -/
theorem aubianFT_one (k₂ : ℕ) : aubianFT 1 k₂ = k₂ + 12 := by
  unfold aubianFT
  rw [aubianP_one]

/-! ## 4. Parameterized `L_2` Automaton Census Bridge (`m_3 = 10` & `inv ≤ 4` Conjecture 11) -/

/-- Explicit, minimal computational census hypothesis for the `18,237`-state minimal DFA of
`L_2 = wordLang 2` (`161,956` minimal non-words, `1,328` classes; reported by a companion verification archive that is not shipped or pinned in this package,
so these figures are reported, not checked here).

Passed explicitly as a theorem hypothesis — NEVER declared as a Lean `axiom`.
Note that `L_0` and `L_1` are NOT included here because both are proved 100% unconditionally
inside the Lean 4 kernel (`SmallCasesAndT10.lean` and `K1Automaton.lean`). -/
structure FiniteAutomatonCensusHyp : Prop where
  /-- Every minimal non-word of `L_2` has length at most `9`. -/
  minNonWord_L2_length_le_nine :
    ∀ W : List (Letter 2), IsMinNonWord (wordLang 2) W → W.length ≤ 9
  /-- Every minimal non-word `W` of `L_2` encodes a tournament with `inv(T(W)) ≤ 3`. -/
  minNonWord_L2_hasInvLe_three :
    ∀ W : List (Letter 2), IsMinNonWord (wordLang 2) W → HasInvLe (wordTournament W) 3

/-- Under `FiniteAutomatonCensusHyp`, every bound of `I_2` has at most `10` vertices and
inversion number `3` (is `3`-inversion-critical). -/
theorem bound_two_card_le_and_invNum (hC : FiniteAutomatonCensusHyp)
    {V : Type*} [Fintype V] (T : Tournament V) (hB : IsBound 2 T) :
    Fintype.card V ≤ 10 ∧ invNum T = 3 ∧ IsInvCritical 3 T := by
  obtain ⟨W, hlen, hmin, ⟨φ⟩⟩ := (isBound_iff_exists_minNonWord 2 T).1 hB
  have hWlen : W.length ≤ 9 := hC.minNonWord_L2_length_le_nine W hmin
  have hW3 : HasInvLe (wordTournament W) 3 := hC.minNonWord_L2_hasInvLe_three W hmin
  have hT3 : HasInvLe T 3 := (HasInvLe.iso φ).2 hW3
  have hinv : invNum T = 3 := by
    rw [invNum_eq_iff]
    exact ⟨hT3, Or.inr hB.1⟩
  exact ⟨by omega, hinv, hB.isInvCritical_of_invNum_eq hinv⟩

/-- **Pouzet–Si Kaddour–Thatte (DMTCS 23:2 (2022) #5) Question 3.4 at `m = 2`:**
Under `FiniteAutomatonCensusHyp`, the maximum order of a bound of `I_2` is exactly `10`. -/
theorem maxBoundOrder_two_eq_ten (hC : FiniteAutomatonCensusHyp) :
    maxBoundOrder 2 = 10 := by
  apply le_antisymm
  · rw [maxBoundOrder_le_iff]
    intro n T hB
    have h := (bound_two_card_le_and_invNum hC T hB).1
    simpa using h
  · exact ten_le_maxBoundOrder_two

/-- **Theorem A (Settling Alon et al. SIDMA 2024 Question 4 & Bang-Jensen–da Silva–Havet
DMTCS 2022 Problem 1.14 at `k = 3`):**
Under `FiniteAutomatonCensusHyp`, `m_3 = 10` (`maxInvCriticalOrder 3 = 10`). -/
theorem maxInvCriticalOrder_three_eq_ten (hC : FiniteAutomatonCensusHyp) :
    maxInvCriticalOrder 3 = 10 := by
  apply le_antisymm
  · rw [maxInvCriticalOrder_le_iff (by omega)]
    intro n T hCrit
    have hB : IsBound 2 T := by simpa using hCrit.isBound (by omega)
    have h := (bound_two_card_le_and_invNum hC T hB).1
    simpa using h
  · exact ten_le_maxInvCriticalOrder_three

/-- **Sharp `inv ≤ 2` Subtournament Decidability:**
Under `FiniteAutomatonCensusHyp`, a finite tournament `T` satisfies `inv(T) ≤ 2` iff every
induced subtournament on at most `10` vertices has `inv ≤ 2` (and `10` is best possible by
`subtournaments_le_nine_insufficient`). -/
theorem hasInvLe_two_iff_subtournaments_le_ten (hC : FiniteAutomatonCensusHyp)
    {V : Type*} [Fintype V] (T : Tournament V) :
    HasInvLe T 2 ↔ ∀ S : Finset V, S.card ≤ 10 → HasInvLe (T.induceFinset S) 2 := by
  constructor
  · intro hT S _
    exact hT.induceFinset S
  · intro hall
    by_contra hnot
    obtain ⟨S, hB⟩ := exists_bound_subtournament 2 T hnot
    have hcard : S.card ≤ 10 := by
      have h := (bound_two_card_le_and_invNum hC (T.induceFinset S) hB).1
      simpa [Fintype.card_coe] using h
    exact hB.1 (hall S hcard)

/-- Under `FiniteAutomatonCensusHyp`, `p(2) = max(m_2, m_3) = max(6, 10) = 10`. -/
theorem aubianP_two_eq_ten (hC : FiniteAutomatonCensusHyp) :
    aubianP 2 = 10 := by
  unfold aubianP
  rw [maxInvCriticalOrder_two, maxInvCriticalOrder_three_eq_ten hC]
  decide

/-- **Aubian et al. Theorem 1.13 `f_T` Specialization:**
Under `FiniteAutomatonCensusHyp`, Aubian et al.'s choice `f_T(k₁, k₂) = k₂ + 2 * p(k₁)` becomes
`k₂ + 20` at `k₁ = 2`. -/
theorem aubianFT_two_eq_add_twenty (hC : FiniteAutomatonCensusHyp) (k₂ : ℕ) :
    aubianFT 2 k₂ = k₂ + 20 := by
  unfold aubianFT
  rw [aubianP_two_eq_ten hC]

/-- Under `FiniteAutomatonCensusHyp`, every bound of `I_0`, `I_1`, and `I_2` has inversion number
`j + 1`. -/
theorem allBoundsExactUpTo_two (hC : FiniteAutomatonCensusHyp) :
    AllBoundsExactUpTo 2 := by
  intro j hj n T hB
  by_cases hj1 : j ≤ 1
  · exact allBoundsExactUpTo_one j hj1 n T hB
  · have hj2 : j = 2 := by omega
    subst hj2
    exact (bound_two_card_le_and_invNum hC T hB).2.1

/-- **Theorem C (`inv ≤ 4` Conjecture 11 Companion):**
Under `FiniteAutomatonCensusHyp`, every nonempty finite tournament `T` with `inv(T) ≤ 4` has a
vertex `v` whose deletion drops the inversion number by at most `1`. -/
theorem conj11UpTo_four (hC : FiniteAutomatonCensusHyp) :
    Conj11UpTo 4 :=
  (conj11_iff_allBoundsExact 2).2 (allBoundsExactUpTo_two hC)

/-- General-vertex-type form of the `inv ≤ 4` Conjecture 11 companion theorem under
`FiniteAutomatonCensusHyp`. -/
theorem conj11_inv_le_four (hC : FiniteAutomatonCensusHyp)
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (T : Tournament V) (hinv : invNum T ≤ 4) :
    ∃ v : V, invNum T ≤ invNum (T.delete v) + 1 := by
  by_contra hno
  push Not at hno
  have hge2 : 2 ≤ invNum T := by
    obtain ⟨v⟩ := ‹Nonempty V›
    have hv := hno v
    omega
  by_cases hle3 : invNum T ≤ 3
  · obtain ⟨v, hv⟩ := conj11_inv_le_three T hle3
    have hlt := hno v
    omega
  · have h4 : invNum T = 4 := by omega
    have hB2 : IsBound 2 T := by
      refine ⟨by rw [← lt_invNum_iff, h4]; omega, fun v => ?_⟩
      have hv := hno v
      rw [← invNum_le_iff]
      omega
    have h3 := (bound_two_card_le_and_invNum hC T hB2).2.1
    omega

/-- Under `FiniteAutomatonCensusHyp`, `IC_{j+2}` is unnecessary for all `j ≤ 2`. -/
theorem noIC2NeededUpTo_two (hC : FiniteAutomatonCensusHyp) :
    NoIC2NeededUpTo 2 :=
  (allBoundsExact_iff_noIC2Needed 2).1 (allBoundsExactUpTo_two hC)

/-- Under `FiniteAutomatonCensusHyp`, `inv(T) ≤ 2` iff `T` contains no member of `IC_3`
(dropping `IC_4` from Alon et al.'s criterion). -/
theorem hasInvLe_two_iff_no_IC3 (hC : FiniteAutomatonCensusHyp)
    {V : Type*} [Fintype V] (T : Tournament V) :
    HasInvLe T 2 ↔ ∀ S : Finset V, ¬ IsInvCritical 3 (T.induceFinset S) := by
  constructor
  · intro hT S hCrit
    have hS : invNum (T.induceFinset S) ≤ 2 := (invNum_le_iff _ _).2 (hT.induceFinset S)
    have hEq := hCrit.1
    omega
  · intro hNo
    by_contra hnot
    obtain ⟨S, hB⟩ := exists_bound_subtournament 2 T hnot
    exact hNo S (bound_two_card_le_and_invNum hC (T.induceFinset S) hB).2.2

end InversionCriticalM3
