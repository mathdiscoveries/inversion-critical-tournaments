/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import InversionCriticalM3.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod

import Mathlib.Tactic

/-!
# Word Encoding, `(P2)+(P3)` Characterization, and the NFA `N_k`

Formalizes Section 2 of the R20-5 proof (`runs/shadow/round20/R20-5/README.md`) and
`docs/shadow/round20/R20-5/review/rv_nfa.c`:

1. **Alphabet and Word Tournaments (`Letter k`, `wordTournament W`):**
   - `Letter k := (Fin k → Bool) × Bool` has cardinality `2 ^ (k + 1)`.
   - `wordTournament W` on `Option (Fin W.length)` (`none = z`, `some i = u_i`) satisfies
     `HasInvLe ((wordTournament W).delete none) k` and
     `(wordTournament W).delete (some i) ≃ wordTournament (W.eraseIdx i.val)`.
   - Encoding completeness (`exists_word_iso_of_hasInvLe_delete`): every finite tournament `T`
     having a vertex `z` with `HasInvLe (T.delete z) k` is isomorphic to `wordTournament W`
     for some `W : List (Letter k)` of length `|V| - 1`.
2. **Deletion-Closed Language `wordLang k` and Minimal Non-Words:**
   - `wordLang k := {W | HasInvLe (wordTournament W) k}` is closed under one-letter deletions
     (`wordLang_eraseIdx`), and a finite tournament `T` is a bound of `I_k` iff it is
     isomorphic to `wordTournament W` for a minimal non-word `W` of `wordLang k`.
3. **Exact `(P2)+(P3)` Characterization (`mem_wordLang_iff_p2_p3`):**
   - `W ∈ wordLang k` iff there exist `yz : Vec k` and `y : Fin W.length → Vec k` avoiding
     the forbidden 2-vertex (`z, u_i, u_j`) and 3-vertex (`u_i, u_j, u_l`) cyclic patterns.
4. **Finite-State NFA `N_k` (`NfaState k`, `nfaStep`, `nfaAccepts`):**
   - States `(yz, C, F) : Vec k × Finset (Class k) × Finset (FullType k)` have exact
     cardinality `2 ^ (k + 3 * 4 ^ k)` (`card_nfaState`).
   - Exact soundness and completeness `mem_wordLang_iff_nfaAccepts : W ∈ wordLang k ↔ nfaAccepts k W`,
     every state accepts `[]`, and antichain-domination monotonicity `nfaAcceptsFrom_mono_dom`.
-/

@[expose] public section

namespace InversionCriticalM3

open Finset

/-! ## 1. Alphabet `Letter k` and Word Tournament `wordTournament W` -/

/-- A binary vector of length `k` representing membership in `k` inversion sets. -/
abbrev Vec (k : ℕ) := Fin k → Bool

/-- A letter `(x, N)` encoding a vertex `u_i` of `T - z` (label `x ∈ GF(2)^k`,
arc `N = [z → u_i]`). -/
abbrev Letter (k : ℕ) := Vec k × Bool

theorem card_vec (k : ℕ) : Fintype.card (Vec k) = 2 ^ k := by
  simp [Vec]

theorem card_letter (k : ℕ) : Fintype.card (Letter k) = 2 ^ (k + 1) := by
  simp [Letter, pow_succ]

/-- The tournament `T(W)` encoded by a word `W : List (Letter k)` on vertex set
`Option (Fin W.length)` (`none` is the distinguished vertex `z`, `some i` is `u_i`). -/
def wordTournament {k : ℕ} (W : List (Letter k)) : Tournament (Option (Fin W.length)) where
  edge u v :=
    match u, v with
    | none, none => False
    | none, some i => W[i.val].2 = true
    | some i, none => W[i.val].2 = false
    | some i, some j =>
      if i < j then gf2Dot W[i.val].1 W[j.val].1 = false
      else if j < i then gf2Dot W[i.val].1 W[j.val].1 = true
      else False
  irrefl u := by
    cases u with
    | none => simp
    | some i => simp
  asymm u v := by
    cases u with
    | none =>
      cases v with
      | none => simp
      | some j =>
        intro h1 h2
        dsimp only at h1 h2
        rw [h1] at h2
        exact Bool.false_ne_true h2.symm
    | some i =>
      cases v with
      | none =>
        intro h1 h2
        dsimp only at h1 h2
        rw [h1] at h2
        exact Bool.false_ne_true h2
      | some j =>
        by_cases hij : i < j
        · have hji : ¬ j < i := not_lt.2 (le_of_lt hij)
          simp only [hij, hji, ↓reduceIte]
          intro h1 h2
          rw [gf2Dot_comm, h1] at h2
          exact Bool.false_ne_true h2
        · by_cases hji : j < i
          · simp only [hij, hji, ↓reduceIte]
            intro h1 h2
            rw [gf2Dot_comm, h1] at h2
            exact Bool.false_ne_true h2.symm
          · simp [hij, hji]
  total u v hne := by
    cases u with
    | none =>
      cases v with
      | none => exact absurd rfl hne
      | some j =>
        cases h : W[j.val].2
        · exact Or.inr h
        · exact Or.inl h
    | some i =>
      cases v with
      | none =>
        cases h : W[i.val].2
        · exact Or.inl h
        · exact Or.inr h
      | some j =>
        have hne' : i ≠ j := fun h => hne (congrArg some h)
        rcases lt_or_gt_of_ne hne' with hij | hji
        · have hnot : ¬ j < i := not_lt.2 (le_of_lt hij)
          simp only [hij, hnot, ↓reduceIte]
          cases h : gf2Dot W[i.val].1 W[j.val].1
          · exact Or.inl rfl
          · right; rw [gf2Dot_comm]; exact h
        · have hnot : ¬ i < j := not_lt.2 (le_of_lt hji)
          simp only [hnot, hji, ↓reduceIte]
          cases h : gf2Dot W[i.val].1 W[j.val].1
          · right; rw [gf2Dot_comm]; exact h
          · exact Or.inl rfl

/-- Deleting `z = none` from `wordTournament W` leaves a tournament in `I_k`,
witnessed by the first components `x_i = W[i.val].1`. -/
theorem hasInvLe_wordTournament_delete_none {k : ℕ} (W : List (Letter k)) :
    HasInvLe ((wordTournament W).delete none) k := by
  rw [hasInvLe_iff_labels]
  let x : {v : Option (Fin W.length) // v ≠ none} → Vec k := fun v =>
    match hv : v.1 with
    | none => absurd hv v.2
    | some i => W[i.val].1
  refine ⟨x, ?_⟩
  have hedge : ∀ a b : {v : Option (Fin W.length) // v ≠ none},
      (invertByLabels ((wordTournament W).delete none) x).edge a b ↔
        match a.1, b.1 with
        | some i, some j => i < j
        | _, _ => False := by
    intro ⟨a, ha⟩ ⟨b, hb⟩
    cases a with
    | none => exact absurd rfl ha
    | some i =>
      cases b with
      | none => exact absurd rfl hb
      | some j =>
        simp only [invertByLabels, Tournament.delete, Tournament.induce, Tournament.comap,
          wordTournament, x]
        by_cases hij : i < j
        · have hnot : ¬ j < i := not_lt.2 (le_of_lt hij)
          simp only [hij, hnot, ↓reduceIte, iff_true]
          cases hdot : gf2Dot W[i.val].1 W[j.val].1
          · simp
          · simp [gf2Dot_comm, hdot]
        · by_cases hji : j < i
          · simp only [hij, hji, ↓reduceIte, iff_false]
            cases hdot : gf2Dot W[i.val].1 W[j.val].1
            · simp
            · simp [gf2Dot_comm, hdot]
          · simp [hij, hji]
  intro a b c hab hbc
  rw [hedge] at hab hbc ⊢
  cases ha : a.1 with
  | none => exact absurd ha a.2
  | some i =>
    cases hb : b.1 with
    | none => exact absurd hb b.2
    | some j =>
      cases hc : c.1 with
      | none => exact absurd hc c.2
      | some l =>
        rw [ha, hb] at hab
        rw [hb, hc] at hbc
        exact lt_trans hab hbc

/-- Index map embedding `Fin (W.eraseIdx i.val).length` into `Fin W.length` skipping `i`. -/
private def eraseSuccAbove {α : Type*} (W : List α) (i : Fin W.length)
    (j : Fin (W.eraseIdx i.val).length) : Fin W.length :=
  have hi : i.val < W.length := i.isLt
  have hlen : (W.eraseIdx i.val).length = W.length - 1 := List.length_eraseIdx_of_lt hi
  have hW : W.length = (W.length - 1) + 1 := by omega
  ((i.cast hW).succAbove (j.cast hlen)).cast hW.symm

private lemma eraseSuccAbove_ne {α : Type*} (W : List α) (i : Fin W.length)
    (j : Fin (W.eraseIdx i.val).length) : eraseSuccAbove W i j ≠ i := by
  intro heq
  unfold eraseSuccAbove at heq
  have hi : i.val < W.length := i.isLt
  have hW : W.length = (W.length - 1) + 1 := by omega
  have hlen : (W.eraseIdx i.val).length = W.length - 1 := List.length_eraseIdx_of_lt hi
  have h1 : (i.cast hW).succAbove (j.cast hlen) = i.cast hW := by
    apply Fin.ext
    simpa using congrArg Fin.val heq
  exact Fin.succAbove_ne (i.cast hW) (j.cast hlen) h1

private lemma eraseSuccAbove_strictMono {α : Type*} (W : List α) (i : Fin W.length) :
    StrictMono (eraseSuccAbove W i) := by
  intro a b hab
  unfold eraseSuccAbove
  change ((i.cast _).succAbove (a.cast _)).val < ((i.cast _).succAbove (b.cast _)).val
  exact Fin.succAbove_lt_succAbove_iff.2 hab

private lemma getElem_eraseIdx_eraseSuccAbove {α : Type*} (W : List α) (i : Fin W.length)
    (j : Fin (W.eraseIdx i.val).length) :
    (W.eraseIdx i.val)[j.val] = W[(eraseSuccAbove W i j).val] := by
  rw [List.getElem_eraseIdx]
  unfold eraseSuccAbove
  have hi : i.val < W.length := i.isLt
  by_cases h : j.val < i.val
  · simp only [h]
    simp [Fin.succAbove, Fin.lt_def, h]
  · simp only [h]
    have hnot : ¬ (j.cast (List.length_eraseIdx_of_lt hi)).castSucc <
        i.cast (by omega : W.length = (W.length - 1) + 1) := by
      simp [Fin.lt_def, h]
    simp [Fin.succAbove, hnot]

/-- Deleting vertex `some i` from `wordTournament W` yields a tournament isomorphic to
`wordTournament (W.eraseIdx i.val)`. -/
theorem delete_some_iso_eraseIdx {k : ℕ} (W : List (Letter k)) (i : Fin W.length) :
    Nonempty (Iso ((wordTournament W).delete (some i)) (wordTournament (W.eraseIdx i.val))) := by
  have hlen : (W.eraseIdx i.val).length = W.length - 1 := List.length_eraseIdx_of_lt i.isLt
  let emb : Fin (W.eraseIdx i.val).length → {j : Fin W.length // j ≠ i} := fun j =>
    ⟨eraseSuccAbove W i j, eraseSuccAbove_ne W i j⟩
  have hemb_inj : Function.Injective emb := by
    intro a b hab
    exact (eraseSuccAbove_strictMono W i).injective (congrArg Subtype.val hab)
  have hemb_bij : Function.Bijective emb := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hemb_inj, ?_⟩
    classical
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin, hlen]
  let eIdx : Fin (W.eraseIdx i.val).length ≃ {j : Fin W.length // j ≠ i} :=
    Equiv.ofBijective emb hemb_bij
  let eOpt : Option (Fin (W.eraseIdx i.val).length) ≃ {v : Option (Fin W.length) // v ≠ some i} :=
    { toFun := fun o =>
        match o with
        | none => ⟨none, by simp⟩
        | some j => ⟨some (eIdx j).1, fun h => (eIdx j).2 (Option.some.inj h)⟩
      invFun := fun v =>
        match hv : v.1 with
        | none => none
        | some j => some (eIdx.symm ⟨j, fun h => v.2 (by rw [hv, h])⟩)
      left_inv := fun o => by
        cases o with
        | none => rfl
        | some j => simp
      right_inv := fun v => by
        rcases v with ⟨o, ho⟩
        cases o with
        | none => rfl
        | some j =>
          simp only [Subtype.mk.injEq, Option.some.injEq]
          exact congrArg Subtype.val (eIdx.apply_symm_apply ⟨j, fun h => ho (congrArg some h)⟩) }
  refine ⟨Iso.symm ⟨eOpt, ?_⟩⟩
  intro u v
  cases u with
  | none =>
    cases v with
    | none => simp [eOpt, wordTournament, Tournament.delete, Tournament.induce, Tournament.comap]
    | some j =>
      simp only [eOpt, wordTournament, Tournament.delete, Tournament.induce, Tournament.comap,
        Equiv.coe_fn_mk]
      change (W.eraseIdx i.val)[j.val].2 = true ↔ W[(eraseSuccAbove W i j).val].2 = true
      rw [getElem_eraseIdx_eraseSuccAbove W i j]
  | some j₁ =>
    cases v with
    | none =>
      simp only [eOpt, wordTournament, Tournament.delete, Tournament.induce, Tournament.comap,
        Equiv.coe_fn_mk]
      change (W.eraseIdx i.val)[j₁.val].2 = false ↔ W[(eraseSuccAbove W i j₁).val].2 = false
      rw [getElem_eraseIdx_eraseSuccAbove W i j₁]
    | some j₂ =>
      simp only [eOpt, wordTournament, Tournament.delete, Tournament.induce, Tournament.comap,
        Equiv.coe_fn_mk]
      have hlt1 : (j₁ < j₂) ↔ (eraseSuccAbove W i j₁ < eraseSuccAbove W i j₂) :=
        (eraseSuccAbove_strictMono W i).lt_iff_lt.symm
      have hlt2 : (j₂ < j₁) ↔ (eraseSuccAbove W i j₂ < eraseSuccAbove W i j₁) :=
        (eraseSuccAbove_strictMono W i).lt_iff_lt.symm
      change (if j₁ < j₂ then gf2Dot (W.eraseIdx i.val)[j₁.val].1 (W.eraseIdx i.val)[j₂.val].1 = false
              else if j₂ < j₁ then gf2Dot (W.eraseIdx i.val)[j₁.val].1 (W.eraseIdx i.val)[j₂.val].1 = true
              else False) ↔
             (if eraseSuccAbove W i j₁ < eraseSuccAbove W i j₂
              then gf2Dot W[(eraseSuccAbove W i j₁).val].1 W[(eraseSuccAbove W i j₂).val].1 = false
              else if eraseSuccAbove W i j₂ < eraseSuccAbove W i j₁
              then gf2Dot W[(eraseSuccAbove W i j₁).val].1 W[(eraseSuccAbove W i j₂).val].1 = true
              else False)
      simp only [getElem_eraseIdx_eraseSuccAbove W i j₁, getElem_eraseIdx_eraseSuccAbove W i j₂,
        hlt1, hlt2]

/-- Encoding completeness: if `T` is a finite tournament with a vertex `z` such that
`HasInvLe (T.delete z) k`, then `T` is isomorphic to `wordTournament W` for a word `W`
of length `|V| - 1`. -/
theorem exists_word_iso_of_hasInvLe_delete {V : Type*} [Fintype V]
    (T : Tournament V) (z : V) (k : ℕ) (hdel : HasInvLe (T.delete z) k) :
    ∃ W : List (Letter k), W.length + 1 = Fintype.card V ∧ Nonempty (Iso T (wordTournament W)) := by
  classical
  rw [hasInvLe_iff_labels] at hdel
  obtain ⟨x, hx⟩ := hdel
  obtain ⟨e, he⟩ := (isTransitive_iff_hasLinearOrder _).1 hx
  have hm : Fintype.card {u : V // u ≠ z} + 1 = Fintype.card V := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨z⟩
    omega
  let W : List (Letter k) :=
    List.ofFn (fun i : Fin (Fintype.card {u : V // u ≠ z}) =>
      (x (e.symm i), decide (T.edge z (e.symm i).1)))
  have hWlen : W.length = Fintype.card {u : V // u ≠ z} := List.length_ofFn
  refine ⟨W, hWlen.symm ▸ hm, ⟨?_⟩⟩
  let eV : V ≃ Option (Fin W.length) :=
    { toFun := fun v =>
        if hv : v = z then none else some ((e ⟨v, hv⟩).cast hWlen.symm)
      invFun := fun o =>
        match o with
        | none => z
        | some i => (e.symm (i.cast hWlen)).1
      left_inv := fun v => by
        by_cases hv : v = z
        · simp [hv]
        · simp [hv]
      right_inv := fun o => by
        cases o with
        | none => simp
        | some i =>
          have hne : (e.symm (i.cast hWlen)).1 ≠ z := (e.symm (i.cast hWlen)).2
          simp [hne] }
  refine ⟨eV, ?_⟩
  intro u v
  by_cases hu : u = z
  · subst hu
    by_cases hv : v = u
    · subst hv
      simp [eV, wordTournament, T.irrefl v]
    · have hget : W[(e ⟨v, hv⟩).val] = (x ⟨v, hv⟩, decide (T.edge u v)) := by
        simp [W]
      simp only [eV, Equiv.coe_fn_mk, ↓reduceDIte, hv, wordTournament]
      change T.edge u v ↔ W[(e ⟨v, hv⟩).val].2 = true
      rw [hget]
      simp
  · by_cases hv : v = z
    · subst hv
      have hget : W[(e ⟨u, hu⟩).val] = (x ⟨u, hu⟩, decide (T.edge v u)) := by
        simp [W]
      simp only [eV, Equiv.coe_fn_mk, hu, ↓reduceDIte, wordTournament]
      change T.edge u v ↔ W[(e ⟨u, hu⟩).val].2 = false
      rw [hget]
      simp [T.not_edge_iff (Ne.symm hu)]
    · have hgetU : W[(e ⟨u, hu⟩).val] = (x ⟨u, hu⟩, decide (T.edge z u)) := by simp [W]
      have hgetV : W[(e ⟨v, hv⟩).val] = (x ⟨v, hv⟩, decide (T.edge z v)) := by simp [W]
      simp only [eV, Equiv.coe_fn_mk, hu, hv, ↓reduceDIte, wordTournament]
      set i : Fin W.length := (e ⟨u, hu⟩).cast hWlen.symm
      set j : Fin W.length := (e ⟨v, hv⟩).cast hWlen.symm
      have hi_get : W[i.val].1 = x ⟨u, hu⟩ := by
        change W[(e ⟨u, hu⟩).val].1 = x ⟨u, hu⟩
        rw [hgetU]
      have hj_get : W[j.val].1 = x ⟨v, hv⟩ := by
        change W[(e ⟨v, hv⟩).val].1 = x ⟨v, hv⟩
        rw [hgetV]
      rw [hi_get, hj_get]
      by_cases hij : i < j
      · have hlt : e ⟨u, hu⟩ < e ⟨v, hv⟩ := hij
        have hinv : (invertByLabels (T.delete z) x).edge ⟨u, hu⟩ ⟨v, hv⟩ := (he _ _).2 hlt
        simp only [invertByLabels, Tournament.delete, Tournament.induce, Tournament.comap] at hinv
        simp only [hij, ↓reduceIte]
        cases hdot : gf2Dot (x ⟨u, hu⟩) (x ⟨v, hv⟩)
        · simp only [hdot, Bool.false_eq_true, ↓reduceIte] at hinv
          simpa using hinv
        · simp only [hdot, ↓reduceIte] at hinv
          have hnot : ¬ T.edge u v := T.asymm v u hinv
          simpa using hnot
      · by_cases hji : j < i
        · have hlt : e ⟨v, hv⟩ < e ⟨u, hu⟩ := hji
          have hinv : (invertByLabels (T.delete z) x).edge ⟨v, hv⟩ ⟨u, hu⟩ := (he _ _).2 hlt
          simp only [invertByLabels, Tournament.delete, Tournament.induce, Tournament.comap] at hinv
          rw [gf2Dot_comm] at hinv
          simp only [hij, hji, ↓reduceIte]
          cases hdot : gf2Dot (x ⟨u, hu⟩) (x ⟨v, hv⟩)
          · simp only [hdot, Bool.false_eq_true, ↓reduceIte] at hinv
            have hnot : ¬ T.edge u v := T.asymm v u hinv
            simpa using hnot
          · simp only [hdot, ↓reduceIte] at hinv
            simpa using hinv
        · have heq_ij : i = j := le_antisymm (not_lt.1 hji) (not_lt.1 hij)
          have heq_e : e ⟨u, hu⟩ = e ⟨v, hv⟩ :=
            Fin.ext (by simpa [i, j] using congrArg Fin.val heq_ij)
          have heq_uv : u = v := congrArg Subtype.val (e.injective heq_e)
          subst heq_uv
          simp [hij, hji, T.irrefl u]

/-! ## 2. Deletion-Closed Language `wordLang k` and Minimal Non-Words -/

/-- `wordLang k` (`L_k`) is the language of words `W` whose tournament `T(W)` belongs to `I_k`. -/
def wordLang (k : ℕ) : Set (List (Letter k)) :=
  {W | HasInvLe (wordTournament W) k}

/-- `wordLang k` is closed under deleting any single letter. -/
theorem wordLang_eraseIdx {k : ℕ} {W : List (Letter k)} (hW : W ∈ wordLang k)
    (i : Fin W.length) : W.eraseIdx i.val ∈ wordLang k := by
  have hdel : HasInvLe ((wordTournament W).delete (some i)) k := hW.delete (some i)
  obtain ⟨φ⟩ := delete_some_iso_eraseIdx W i
  exact (HasInvLe.iso φ).1 hdel

/-- A word `W` is a minimal non-word of a language `L` iff `W ∉ L` and every single-letter
deletion `W.eraseIdx i` lies in `L`. -/
def IsMinNonWord {α : Type*} (L : Set (List α)) (W : List α) : Prop :=
  W ∉ L ∧ ∀ i : Fin W.length, W.eraseIdx i.val ∈ L

/-- `wordTournament W` is a bound of `I_k` iff `W` is a minimal non-word of `wordLang k`. -/
theorem isBound_wordTournament_iff_isMinNonWord {k : ℕ} (W : List (Letter k)) :
    IsBound k (wordTournament W) ↔ IsMinNonWord (wordLang k) W := by
  constructor
  · rintro ⟨hnot, hdel⟩
    refine ⟨hnot, fun i => ?_⟩
    obtain ⟨φ⟩ := delete_some_iso_eraseIdx W i
    exact (HasInvLe.iso φ).1 (hdel (some i))
  · rintro ⟨hnot, hdel⟩
    refine ⟨hnot, fun v => ?_⟩
    cases v with
    | none => exact hasInvLe_wordTournament_delete_none W
    | some i =>
      obtain ⟨φ⟩ := delete_some_iso_eraseIdx W i
      exact (HasInvLe.iso φ).2 (hdel i)

/-- Every bound `T` of `I_k` on a finite type `V` is encoded as a minimal non-word of
`wordLang k` of length `|V| - 1`, and conversely. -/
theorem isBound_iff_exists_minNonWord {V : Type*} [Fintype V] (k : ℕ) (T : Tournament V) :
    IsBound k T ↔
      ∃ W : List (Letter k),
        W.length + 1 = Fintype.card V ∧
        IsMinNonWord (wordLang k) W ∧
        Nonempty (Iso T (wordTournament W)) := by
  constructor
  · intro hB
    obtain ⟨z⟩ := hB.nonempty
    obtain ⟨W, hlen, ⟨φ⟩⟩ := exists_word_iso_of_hasInvLe_delete T z k (hB.2 z)
    refine ⟨W, hlen, ?_, ⟨φ⟩⟩
    rw [← isBound_wordTournament_iff_isMinNonWord]
    exact (IsBound.iso φ).1 hB
  · rintro ⟨W, _, hmin, ⟨φ⟩⟩
    rw [← isBound_wordTournament_iff_isMinNonWord] at hmin
    exact (IsBound.iso φ).2 hmin

/-! ## 3. The Exact `(P2)+(P3)` Characterization -/

/-- Out-of-order indicator `q_ij = x_i · x_j ⊕ y_i · y_j`: for `i < j`, `u_i → u_j` in
the inverted tournament iff `qBit = false`. -/
def qBit {k : ℕ} (W : List (Letter k)) (y : Fin W.length → Vec k) (i j : Fin W.length) : Bool :=
  xor (gf2Dot W[i.val].1 W[j.val].1) (gf2Dot (y i) (y j))

/-- Inverted `z`-arc indicator `e_i = N_i ⊕ y_z · y_i`: `z → u_i` in the inverted
tournament iff `eBit = true`. -/
def eBit {k : ℕ} (W : List (Letter k)) (yz : Vec k) (y : Fin W.length → Vec k)
    (i : Fin W.length) : Bool :=
  xor W[i.val].2 (gf2Dot yz (y i))

/-- Pattern condition `(P3)`: no `i < j < l` forms a directed 3-cycle among `{u_i, u_j, u_l}`
after inverting by `y`. -/
def SatisfiesP3 {k : ℕ} (W : List (Letter k)) (y : Fin W.length → Vec k) : Prop :=
  ∀ i j l : Fin W.length, i < j → j < l →
    ¬ ((qBit W y i j == qBit W y j l) && (qBit W y i l != qBit W y i j)) = true

/-- Pattern condition `(P2)`: no `i < j` forms a directed 3-cycle among `{z, u_i, u_j}`
after inverting by `(yz, y)`. -/
def SatisfiesP2 {k : ℕ} (W : List (Letter k)) (yz : Vec k) (y : Fin W.length → Vec k) : Prop :=
  ∀ i j : Fin W.length, i < j →
    ¬ (((!qBit W y i j) && eBit W yz y i && (!eBit W yz y j)) ||
       (qBit W y i j && (!eBit W yz y i) && eBit W yz y j)) = true

/-- Combine `yz` and `y` into a labelling of `Option (Fin W.length)`. -/
def optLabel {k : ℕ} {m : ℕ} (yz : Vec k) (y : Fin m → Vec k) : Option (Fin m) → Vec k
  | none => yz
  | some i => y i

private lemma invert_word_edge_none_some {k : ℕ} (W : List (Letter k)) (yz : Vec k)
    (y : Fin W.length → Vec k) (i : Fin W.length) :
    (invertByLabels (wordTournament W) (optLabel yz y)).edge none (some i) ↔
      eBit W yz y i = true := by
  dsimp only [invertByLabels, wordTournament, optLabel, eBit]
  by_cases h : gf2Dot yz (y i) = true
  · simp only [h, ↓reduceIte]
    cases W[i.val].2 <;> simp
  · have hf : gf2Dot yz (y i) = false := Bool.eq_false_iff.2 h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    cases W[i.val].2 <;> simp

private lemma invert_word_edge_some_none {k : ℕ} (W : List (Letter k)) (yz : Vec k)
    (y : Fin W.length → Vec k) (i : Fin W.length) :
    (invertByLabels (wordTournament W) (optLabel yz y)).edge (some i) none ↔
      eBit W yz y i = false := by
  dsimp only [invertByLabels, wordTournament, optLabel, eBit]
  by_cases h : gf2Dot (y i) yz = true
  · have h' : gf2Dot yz (y i) = true := by rwa [gf2Dot_comm]
    simp only [h, h', ↓reduceIte]
    cases W[i.val].2 <;> simp
  · have hf : gf2Dot yz (y i) = false := by
      rw [gf2Dot_comm]
      exact Bool.eq_false_iff.2 h
    simp only [h, hf]
    cases W[i.val].2 <;> simp

private lemma invert_word_edge_some_some_lt {k : ℕ} (W : List (Letter k)) (yz : Vec k)
    (y : Fin W.length → Vec k) {i j : Fin W.length} (hij : i < j) :
    (invertByLabels (wordTournament W) (optLabel yz y)).edge (some i) (some j) ↔
      qBit W y i j = false := by
  have hnot : ¬ j < i := not_lt.2 (le_of_lt hij)
  dsimp only [invertByLabels, wordTournament, optLabel, qBit]
  simp only [hij, hnot, ↓reduceIte]
  by_cases h : gf2Dot (y i) (y j) = true
  · simp only [h, ↓reduceIte, gf2Dot_comm W[j.val].1 W[i.val].1]
    cases gf2Dot W[i.val].1 W[j.val].1 <;> simp
  · have hf : gf2Dot (y i) (y j) = false := Bool.eq_false_iff.2 h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    cases gf2Dot W[i.val].1 W[j.val].1 <;> simp

private lemma invert_word_edge_some_some_gt {k : ℕ} (W : List (Letter k)) (yz : Vec k)
    (y : Fin W.length → Vec k) {i j : Fin W.length} (hij : i < j) :
    (invertByLabels (wordTournament W) (optLabel yz y)).edge (some j) (some i) ↔
      qBit W y i j = true := by
  have hnot : ¬ j < i := not_lt.2 (le_of_lt hij)
  dsimp only [invertByLabels, wordTournament, optLabel, qBit]
  simp only [hij, hnot, ↓reduceIte]
  by_cases h : gf2Dot (y j) (y i) = true
  · have h' : gf2Dot (y i) (y j) = true := by rwa [gf2Dot_comm]
    simp only [h, h', ↓reduceIte]
    cases gf2Dot W[i.val].1 W[j.val].1 <;> simp
  · have hf : gf2Dot (y i) (y j) = false := by
      rw [gf2Dot_comm]
      exact Bool.eq_false_iff.2 h
    simp only [h, hf, gf2Dot_comm W[j.val].1 W[i.val].1]
    cases gf2Dot W[i.val].1 W[j.val].1 <;> simp

/-- Exact `(P2)+(P3)` characterization of membership in `wordLang k`. -/
theorem mem_wordLang_iff_p2_p3 {k : ℕ} (W : List (Letter k)) :
    W ∈ wordLang k ↔
      ∃ (yz : Vec k) (y : Fin W.length → Vec k), SatisfiesP3 W y ∧ SatisfiesP2 W yz y := by
  unfold wordLang
  change HasInvLe (wordTournament W) k ↔ _
  rw [hasInvLe_iff_labels_no3Cycle]
  constructor
  · rintro ⟨Y, hno⟩
    let yz : Vec k := Y none
    let y : Fin W.length → Vec k := fun i => Y (some i)
    have hY : Y = optLabel yz y := by
      funext v
      cases v <;> rfl
    rw [hY] at hno
    refine ⟨yz, y, ?_, ?_⟩
    · intro i j l hij hjl hbad
      have hil : i < l := lt_trans hij hjl
      cases h1 : qBit W y i j <;> cases h2 : qBit W y j l <;> cases h3 : qBit W y i l
      · simp [h1, h2, h3] at hbad
      · exact hno (some i) (some j) (some l)
          ⟨(invert_word_edge_some_some_lt W yz y hij).2 h1,
           (invert_word_edge_some_some_lt W yz y hjl).2 h2,
           (invert_word_edge_some_some_gt W yz y hil).2 h3⟩
      · simp [h1, h2, h3] at hbad
      · simp [h1, h2, h3] at hbad
      · simp [h1, h2, h3] at hbad
      · simp [h1, h2, h3] at hbad
      · exact hno (some l) (some j) (some i)
          ⟨(invert_word_edge_some_some_gt W yz y hjl).2 h2,
           (invert_word_edge_some_some_gt W yz y hij).2 h1,
           (invert_word_edge_some_some_lt W yz y hil).2 h3⟩
      · simp [h1, h2, h3] at hbad
    · intro i j hij hbad
      cases hq : qBit W y i j <;> cases hei : eBit W yz y i <;> cases hej : eBit W yz y j
      · simp [hq, hei, hej] at hbad
      · simp [hq, hei, hej] at hbad
      · exact hno none (some i) (some j)
          ⟨(invert_word_edge_none_some W yz y i).2 hei,
           (invert_word_edge_some_some_lt W yz y hij).2 hq,
           (invert_word_edge_some_none W yz y j).2 hej⟩
      · simp [hq, hei, hej] at hbad
      · simp [hq, hei, hej] at hbad
      · exact hno none (some j) (some i)
          ⟨(invert_word_edge_none_some W yz y j).2 hej,
           (invert_word_edge_some_some_gt W yz y hij).2 hq,
           (invert_word_edge_some_none W yz y i).2 hei⟩
      · simp [hq, hei, hej] at hbad
      · simp [hq, hei, hej] at hbad
  · rintro ⟨yz, y, hp3, hp2⟩
    refine ⟨optLabel yz y, ?_⟩
    set T := invertByLabels (wordTournament W) (optLabel yz y)
    have hP2_check : ∀ i j : Fin W.length, i < j →
        ¬ (T.edge none (some i) ∧ T.edge (some i) (some j) ∧ T.edge (some j) none) ∧
        ¬ (T.edge none (some j) ∧ T.edge (some j) (some i) ∧ T.edge (some i) none) := by
      intro i j hij
      constructor
      · rintro ⟨h1, h2, h3⟩
        have h1' := (invert_word_edge_none_some W yz y i).1 h1
        have h2' := (invert_word_edge_some_some_lt W yz y hij).1 h2
        have h3' := (invert_word_edge_some_none W yz y j).1 h3
        exact hp2 i j hij (by simp [h1', h2', h3'])
      · rintro ⟨h1, h2, h3⟩
        have h1' := (invert_word_edge_none_some W yz y j).1 h1
        have h2' := (invert_word_edge_some_some_gt W yz y hij).1 h2
        have h3' := (invert_word_edge_some_none W yz y i).1 h3
        exact hp2 i j hij (by simp [h1', h2', h3'])
    have hP3_check : ∀ i j l : Fin W.length, i < j → j < l →
        ¬ (T.edge (some i) (some j) ∧ T.edge (some j) (some l) ∧ T.edge (some l) (some i)) ∧
        ¬ (T.edge (some l) (some j) ∧ T.edge (some j) (some i) ∧ T.edge (some i) (some l)) := by
      intro i j l hij hjl
      have hil : i < l := lt_trans hij hjl
      constructor
      · rintro ⟨h1, h2, h3⟩
        have h1' := (invert_word_edge_some_some_lt W yz y hij).1 h1
        have h2' := (invert_word_edge_some_some_lt W yz y hjl).1 h2
        have h3' := (invert_word_edge_some_some_gt W yz y hil).1 h3
        exact hp3 i j l hij hjl (by simp [h1', h2', h3'])
      · rintro ⟨h1, h2, h3⟩
        have h1' := (invert_word_edge_some_some_gt W yz y hjl).1 h1
        have h2' := (invert_word_edge_some_some_gt W yz y hij).1 h2
        have h3' := (invert_word_edge_some_some_lt W yz y hil).1 h3
        exact hp3 i j l hij hjl (by simp [h1', h2', h3'])
    have hno_none : ∀ a b : Fin W.length,
        ¬ (T.edge none (some a) ∧ T.edge (some a) (some b) ∧ T.edge (some b) none) := by
      intro a b ⟨h1, h2, h3⟩
      have hne : a ≠ b := fun h => T.irrefl (some a) (h ▸ h2)
      rcases lt_or_gt_of_ne hne with hab | hba
      · exact (hP2_check a b hab).1 ⟨h1, h2, h3⟩
      · exact (hP2_check b a hba).2 ⟨h1, h2, h3⟩
    have hno_some : ∀ a b c : Fin W.length,
        ¬ (T.edge (some a) (some b) ∧ T.edge (some b) (some c) ∧ T.edge (some c) (some a)) := by
      intro a b c ⟨h1, h2, h3⟩
      have hab : a ≠ b := fun h => T.irrefl (some a) (h ▸ h1)
      have hbc : b ≠ c := fun h => T.irrefl (some b) (h ▸ h2)
      have hca : c ≠ a := fun h => T.irrefl (some c) (h ▸ h3)
      rcases lt_or_gt_of_ne hab with h1lt | h1gt
      · rcases lt_or_gt_of_ne hbc with h2lt | h2gt
        · exact (hP3_check a b c h1lt h2lt).1 ⟨h1, h2, h3⟩
        · rcases lt_or_gt_of_ne hca with h3lt | h3gt
          · exact (hP3_check c a b h3lt h1lt).1 ⟨h3, h1, h2⟩
          · exact (hP3_check a c b h3gt h2gt).2 ⟨h2, h3, h1⟩
      · rcases lt_or_gt_of_ne hbc with h2lt | h2gt
        · rcases lt_or_gt_of_ne hca with h3lt | h3gt
          · exact (hP3_check b c a h2lt h3lt).1 ⟨h2, h3, h1⟩
          · exact (hP3_check b a c h1gt h3gt).2 ⟨h3, h1, h2⟩
        · exact (hP3_check c b a h2gt h1gt).2 ⟨h1, h2, h3⟩
    intro u v w ⟨huv, hvw, hwu⟩
    cases u with
    | none =>
      cases v with
      | none => exact T.irrefl none huv
      | some a =>
        cases w with
        | none => exact T.irrefl none hwu
        | some b => exact hno_none a b ⟨huv, hvw, hwu⟩
    | some a =>
      cases v with
      | none =>
        cases w with
        | none => exact T.irrefl none hvw
        | some b => exact hno_none b a ⟨hvw, hwu, huv⟩
      | some b =>
        cases w with
        | none => exact hno_none a b ⟨hwu, huv, hvw⟩
        | some c => exact hno_some a b c ⟨huv, hvw, hwu⟩

/-! ## 4. The Finite-State NFA `N_k` -/

/-- A class `c = (x, y) ∈ GF(2)^k × GF(2)^k` of a vertex read so far. -/
abbrev Class (k : ℕ) := Vec k × Vec k

/-- A full type `f = ((x, y), N)` of a letter together with its guessed label `y`. -/
abbrev FullType (k : ℕ) := Class k × Bool

/-- NFA state `(y_z, C, F)` of `N_k` matching `README.md` §2 and `review/rv_nfa.c`. -/
abbrev NfaState (k : ℕ) := Vec k × Finset (Class k) × Finset (FullType k)

theorem card_class (k : ℕ) : Fintype.card (Class k) = 4 ^ k := by
  rw [Fintype.card_prod, card_vec, ← mul_pow]
  norm_num

theorem card_fullType (k : ℕ) : Fintype.card (FullType k) = 2 * 4 ^ k := by
  rw [Fintype.card_prod, card_class, Fintype.card_bool]
  ring

/-- Exact NFA state count: `|NfaState k| = 2 ^ (k + 3 * 4 ^ k)`. -/
theorem card_nfaState (k : ℕ) : Fintype.card (NfaState k) = 2 ^ (k + 3 * 4 ^ k) := by
  rw [Fintype.card_prod, Fintype.card_prod, card_vec, Fintype.card_finset, Fintype.card_finset,
    card_class, card_fullType, ← pow_add, ← pow_add]
  congr 1
  ring

/-- `(P3)` bad-triple predicate for classes `c₁` (earlier), `c₂` (middle), and full type `f` (later). -/
def innerBad {k : ℕ} (c₁ c₂ : Class k) (f : FullType k) : Bool :=
  let q12 := xor (gf2Dot c₁.1 c₂.1) (gf2Dot c₁.2 c₂.2)
  let q23 := xor (gf2Dot c₂.1 f.1.1) (gf2Dot c₂.2 f.1.2)
  let q13 := xor (gf2Dot c₁.1 f.1.1) (gf2Dot c₁.2 f.1.2)
  (q12 == q23) && (q13 != q12)

/-- `(P2)` bad-pair predicate with `z` (label `yz`) for full types `f₁` (earlier) and `f₂` (later). -/
def zBad {k : ℕ} (yz : Vec k) (f₁ f₂ : FullType k) : Bool :=
  let q12 := xor (gf2Dot f₁.1.1 f₂.1.1) (gf2Dot f₁.1.2 f₂.1.2)
  let e1 := xor f₁.2 (gf2Dot yz f₁.1.2)
  let e2 := xor f₂.2 (gf2Dot yz f₂.1.2)
  ((!q12) && e1 && (!e2)) || (q12 && (!e1) && e2)

/-- Start states of `N_k`: `(y_z, ∅, ∅)` for all `y_z ∈ GF(2)^k`. -/
def nfaStart (k : ℕ) : Set (NfaState k) :=
  {s | s.2.1 = ∅ ∧ s.2.2 = ∅}

/-- Single-letter transition of `N_k`: guess `y : Vec k`, verify `f = ((a.1, y), a.2) ∉ F`,
add `(a.1, y)` to `C`, and add all full types newly forbidden by `(P2)` or `(P3)` to `F`. -/
def nfaStep {k : ℕ} (s : NfaState k) (a : Letter k) (s' : NfaState k) : Prop :=
  ∃ y : Vec k,
    let c : Class k := (a.1, y)
    let f : FullType k := (c, a.2)
    f ∉ s.2.2 ∧
    s' = (s.1, insert c s.2.1,
      s.2.2 ∪
        Finset.univ.filter (fun f' : FullType k => zBad s.1 f f' = true) ∪
        s.2.1.biUnion (fun c₁ => Finset.univ.filter (fun f' : FullType k => innerBad c₁ c f' = true)))

/-- Multi-step run of `N_k` along a word `W`. -/
def nfaRunFrom {k : ℕ} : NfaState k → List (Letter k) → NfaState k → Prop
  | s, [], s' => s' = s
  | s, a :: w, s'' => ∃ s', nfaStep s a s' ∧ nfaRunFrom s' w s''

/-- Every state of `N_k` is accepting (`nfaAcceptsFrom s W` iff some run on `W` survives). -/
def nfaAcceptsFrom {k : ℕ} (s : NfaState k) (W : List (Letter k)) : Prop :=
  ∃ s', nfaRunFrom s W s'

/-- Acceptance by `N_k` from some start state. -/
def nfaAccepts (k : ℕ) (W : List (Letter k)) : Prop :=
  ∃ s ∈ nfaStart k, nfaAcceptsFrom s W

theorem nfaAcceptsFrom_nil {k : ℕ} (s : NfaState k) : nfaAcceptsFrom s [] :=
  ⟨s, rfl⟩

theorem nfaRunFrom_append {k : ℕ} (s : NfaState k) (u v : List (Letter k)) (s'' : NfaState k) :
    nfaRunFrom s (u ++ v) s'' ↔ ∃ s', nfaRunFrom s u s' ∧ nfaRunFrom s' v s'' := by
  induction u generalizing s with
  | nil => simp [nfaRunFrom]
  | cons a u ih =>
    simp only [List.cons_append, nfaRunFrom]
    constructor
    · rintro ⟨s₁, hstep, hrest⟩
      obtain ⟨s', hu, hv⟩ := (ih s₁).1 hrest
      exact ⟨s', ⟨s₁, hstep, hu⟩, hv⟩
    · rintro ⟨s', ⟨s₁, hstep, hu⟩, hv⟩
      exact ⟨s₁, hstep, (ih s₁).2 ⟨s', hu, hv⟩⟩

/-- State domination: `s₁ ⊑ s₂` (`y_z` equal, `C₁ ⊆ C₂`, `F₁ ⊆ F₂`). -/
def NfaStateDom {k : ℕ} (s₁ s₂ : NfaState k) : Prop :=
  s₁.1 = s₂.1 ∧ s₁.2.1 ⊆ s₂.2.1 ∧ s₁.2.2 ⊆ s₂.2.2

theorem nfaStep_mono_dom {k : ℕ} {s₁ s₂ s₂' : NfaState k} {a : Letter k}
    (hdom : NfaStateDom s₁ s₂) (hstep : nfaStep s₂ a s₂') :
    ∃ s₁', nfaStep s₁ a s₁' ∧ NfaStateDom s₁' s₂' := by
  rcases hdom with ⟨hyz, hC, hF⟩
  obtain ⟨y, hfnot, rfl⟩ := hstep
  let c : Class k := (a.1, y)
  let f : FullType k := (c, a.2)
  refine ⟨(s₁.1, insert c s₁.2.1,
      s₁.2.2 ∪
        Finset.univ.filter (fun f' : FullType k => zBad s₁.1 f f' = true) ∪
        s₁.2.1.biUnion (fun c₁ => Finset.univ.filter (fun f' : FullType k => innerBad c₁ c f' = true))),
    ?_, ?_⟩
  · exact ⟨y, fun h => hfnot (hF h), rfl⟩
  · refine ⟨hyz, Finset.insert_subset_insert c hC, ?_⟩
    intro f' hf'
    rw [hyz] at hf'
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion] at hf' ⊢
    rcases hf' with (hf1 | hz) | ⟨c₁, hc₁, hbad⟩
    · exact Or.inl (Or.inl (hF hf1))
    · exact Or.inl (Or.inr hz)
    · exact Or.inr ⟨c₁, hC hc₁, hbad⟩

theorem nfaAcceptsFrom_mono_dom {k : ℕ} {s₁ s₂ : NfaState k} {W : List (Letter k)}
    (hdom : NfaStateDom s₁ s₂) (hacc : nfaAcceptsFrom s₂ W) :
    nfaAcceptsFrom s₁ W := by
  induction W generalizing s₁ s₂ with
  | nil => exact nfaAcceptsFrom_nil s₁
  | cons a w ih =>
    obtain ⟨s₂'', s₂', hstep, hrun⟩ := hacc
    obtain ⟨s₁', hstep1, hdom'⟩ := nfaStep_mono_dom hdom hstep
    obtain ⟨s₁'', hrun1⟩ := ih hdom' ⟨s₂'', hrun⟩
    exact ⟨s₁'', s₁', hstep1, hrun1⟩

/-- The canonical NFA state reached after reading `W` with initial guess `yz` and
letter-by-letter guesses `y`. -/
def stateAfter {k : ℕ} (W : List (Letter k)) (yz : Vec k) (y : Fin W.length → Vec k) :
    NfaState k :=
  (yz,
   Finset.univ.image (fun i : Fin W.length => (W[i.val].1, y i)),
   Finset.univ.filter (fun f' : FullType k =>
     (∃ i : Fin W.length, zBad yz ((W[i.val].1, y i), W[i.val].2) f' = true) ∨
     (∃ i j : Fin W.length, i < j ∧ innerBad (W[i.val].1, y i) (W[j.val].1, y j) f' = true)))

private lemma nfaRunFrom_iff_p2_p3_stateAfter {k : ℕ} (W : List (Letter k))
    (yz : Vec k) (s : NfaState k) :
    nfaRunFrom (yz, ∅, ∅) W s ↔
      ∃ y : Fin W.length → Vec k, SatisfiesP3 W y ∧ SatisfiesP2 W yz y ∧ s = stateAfter W yz y := by
  induction W using List.reverseRecOn generalizing s with
  | nil =>
    simp only [nfaRunFrom]
    constructor
    · intro hs
      refine ⟨fun i => Fin.elim0 i, ?_, ?_, ?_⟩
      · intro i; exact Fin.elim0 i
      · intro i; exact Fin.elim0 i
      · subst hs
        unfold stateAfter
        ext <;> simp
    · rintro ⟨y, _, _, rfl⟩
      unfold stateAfter
      ext <;> simp
  | append_singleton W a ih =>
    rw [nfaRunFrom_append]
    have hlen : (W ++ [a]).length = W.length + 1 := by simp
    constructor
    · rintro ⟨s', hrunW, hstepA⟩
      obtain ⟨s'', hstep, rfl⟩ := hstepA
      obtain ⟨yW, hp3W, hp2W, rfl⟩ := (ih s').1 hrunW
      obtain ⟨yLast, hfnot, hs_eq⟩ := hstep
      let y : Fin (W ++ [a]).length → Vec k := fun idx =>
        if hi : idx.val < W.length then yW ⟨idx.val, hi⟩ else yLast
      refine ⟨y, ?_, ?_, ?_⟩
      · -- SatisfiesP3 (W ++ [a]) y
        intro i j l hij hjl hbad
        by_cases hl : l.val < W.length
        · have hi : i.val < W.length := lt_trans (lt_trans hij hjl) hl
          have hj : j.val < W.length := lt_trans hjl hl
          have hqi : ∀ (u v : Fin (W ++ [a]).length) (hu : u.val < W.length) (hv : v.val < W.length),
              qBit (W ++ [a]) y u v = qBit W yW ⟨u.val, hu⟩ ⟨v.val, hv⟩ := by
            intro u v hu hv
            simp only [qBit, y, hu, hv, ↓reduceDIte, List.getElem_append_left hu,
              List.getElem_append_left hv]
          rw [hqi i j hi hj, hqi j l hj hl, hqi i l hi hl] at hbad
          exact hp3W ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨l.val, hl⟩ hij hjl hbad
        · have hl_eq : l.val = W.length := by omega
          have hj : j.val < W.length := by omega
          have hi : i.val < W.length := lt_trans hij hj
          have hmem : ((a.1, yLast), a.2) ∈ (stateAfter W yz yW).2.2 := by
            simp only [stateAfter, Finset.mem_filter, Finset.mem_univ, true_and]
            right
            refine ⟨⟨i.val, hi⟩, ⟨j.val, hj⟩, hij, ?_⟩
            unfold innerBad
            have hqij : xor (gf2Dot W[i.val].1 W[j.val].1) (gf2Dot (yW ⟨i.val, hi⟩) (yW ⟨j.val, hj⟩)) =
                qBit (W ++ [a]) y i j := by
              simp only [qBit, y, hi, hj, ↓reduceDIte, List.getElem_append_left hi,
                List.getElem_append_left hj]
            have hqjl : xor (gf2Dot W[j.val].1 a.1) (gf2Dot (yW ⟨j.val, hj⟩) yLast) =
                qBit (W ++ [a]) y j l := by
              simp only [qBit, y, hj, hl, ↓reduceDIte, List.getElem_append_left hj]
              simp [hl_eq]
            have hqil : xor (gf2Dot W[i.val].1 a.1) (gf2Dot (yW ⟨i.val, hi⟩) yLast) =
                qBit (W ++ [a]) y i l := by
              simp only [qBit, y, hi, hl, ↓reduceDIte, List.getElem_append_left hi]
              simp [hl_eq]
            dsimp only
            rw [hqij, hqjl, hqil]
            exact hbad
          exact hfnot hmem
      · -- SatisfiesP2 (W ++ [a]) yz y
        intro i j hij hbad
        by_cases hj : j.val < W.length
        · have hi : i.val < W.length := lt_trans hij hj
          have hq : qBit (W ++ [a]) y i j = qBit W yW ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
            simp only [qBit, y, hi, hj, ↓reduceDIte, List.getElem_append_left hi,
              List.getElem_append_left hj]
          have hei : eBit (W ++ [a]) yz y i = eBit W yz yW ⟨i.val, hi⟩ := by
            simp only [eBit, y, hi, ↓reduceDIte, List.getElem_append_left hi]
          have hej : eBit (W ++ [a]) yz y j = eBit W yz yW ⟨j.val, hj⟩ := by
            simp only [eBit, y, hj, ↓reduceDIte, List.getElem_append_left hj]
          rw [hq, hei, hej] at hbad
          exact hp2W ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij hbad
        · have hj_eq : j.val = W.length := by omega
          have hi : i.val < W.length := by omega
          have hmem : ((a.1, yLast), a.2) ∈ (stateAfter W yz yW).2.2 := by
            simp only [stateAfter, Finset.mem_filter, Finset.mem_univ, true_and]
            left
            refine ⟨⟨i.val, hi⟩, ?_⟩
            unfold zBad
            have hq : xor (gf2Dot W[i.val].1 a.1) (gf2Dot (yW ⟨i.val, hi⟩) yLast) =
                qBit (W ++ [a]) y i j := by
              simp only [qBit, y, hi, hj, ↓reduceDIte, List.getElem_append_left hi]
              simp [hj_eq]
            have hei : xor W[i.val].2 (gf2Dot yz (yW ⟨i.val, hi⟩)) = eBit (W ++ [a]) yz y i := by
              simp only [eBit, y, hi, ↓reduceDIte, List.getElem_append_left hi]
            have hej : xor a.2 (gf2Dot yz yLast) = eBit (W ++ [a]) yz y j := by
              simp only [eBit, y, hj, ↓reduceDIte]
              simp [hj_eq]
            dsimp only
            rw [hq, hei, hej]
            exact hbad
          exact hfnot hmem
      · -- state equality
        rw [hs_eq]
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · ext c
          simp only [stateAfter, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro (rfl | ⟨i, rfl⟩)
            · refine ⟨⟨W.length, by simp⟩, ?_⟩
              simp [y]
            · refine ⟨⟨i.val, by omega⟩, ?_⟩
              simp [y, i.isLt, List.getElem_append_left i.isLt]
          · rintro ⟨idx, rfl⟩
            by_cases hi : idx.val < W.length
            · right
              refine ⟨⟨idx.val, hi⟩, ?_⟩
              simp [y, hi, List.getElem_append_left hi]
            · left
              have heq : idx.val = W.length := by omega
              simp [y, heq]
        · ext f'
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_biUnion]
          dsimp only [stateAfter]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro (((⟨i, hz⟩ | ⟨i, j, hij, hin⟩) | hzLast) | ⟨c₁, ⟨i, rfl⟩, hinLast⟩)
            · left
              refine ⟨⟨i.val, by omega⟩, ?_⟩
              simpa [y, i.isLt, List.getElem_append_left i.isLt] using hz
            · right
              refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, hij, ?_⟩
              simpa [y, i.isLt, j.isLt, List.getElem_append_left i.isLt,
                List.getElem_append_left j.isLt] using hin
            · left
              refine ⟨⟨W.length, by simp⟩, ?_⟩
              simpa [y] using hzLast
            · right
              refine ⟨⟨i.val, by omega⟩, ⟨W.length, by simp⟩, i.isLt, ?_⟩
              simpa [y, i.isLt, List.getElem_append_left i.isLt] using hinLast
          · rintro (⟨idx, hz⟩ | ⟨i, j, hij, hin⟩)
            · by_cases hi : idx.val < W.length
              · left; left; left
                refine ⟨⟨idx.val, hi⟩, ?_⟩
                simpa [y, hi, List.getElem_append_left hi] using hz
              · left; right
                have hidx_lt : idx.val < W.length + 1 := by simpa [hlen] using idx.isLt
                have heq : idx.val = W.length := by omega
                simpa [y, heq] using hz
            · by_cases hj : j.val < W.length
              · have hi : i.val < W.length := lt_trans hij hj
                left; left; right
                refine ⟨⟨i.val, hi⟩, ⟨j.val, hj⟩, hij, ?_⟩
                simpa [y, hi, hj, List.getElem_append_left hi,
                  List.getElem_append_left hj] using hin
              · have hj_lt : j.val < W.length + 1 := by simpa [hlen] using j.isLt
                have hj_eq : j.val = W.length := by omega
                have hi : i.val < W.length := by omega
                right
                refine ⟨(W[i.val].1, yW ⟨i.val, hi⟩), ⟨⟨i.val, hi⟩, rfl⟩, ?_⟩
                simpa [y, hi, hj_eq, List.getElem_append_left hi] using hin
    · -- Converse: given y satisfying (P3) and (P2) on W ++ [a], build the NFA run
      rintro ⟨y, hp3, hp2, rfl⟩
      let yW : Fin W.length → Vec k := fun i => y ⟨i.val, by omega⟩
      let yLast : Vec k := y ⟨W.length, by simp⟩
      have hp3W : SatisfiesP3 W yW := by
        intro i j l hij hjl hbad
        refine hp3 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨l.val, by omega⟩ hij hjl ?_
        have hq : ∀ (u v : Fin W.length),
            qBit (W ++ [a]) y ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ = qBit W yW u v := by
          intro u v
          simp only [qBit, yW, List.getElem_append_left u.isLt, List.getElem_append_left v.isLt]
        rw [hq i j, hq j l, hq i l]
        exact hbad
      have hp2W : SatisfiesP2 W yz yW := by
        intro i j hij hbad
        refine hp2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij ?_
        have hq : qBit (W ++ [a]) y ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = qBit W yW i j := by
          simp only [qBit, yW, List.getElem_append_left i.isLt, List.getElem_append_left j.isLt]
        have hei : eBit (W ++ [a]) yz y ⟨i.val, by omega⟩ = eBit W yz yW i := by
          simp only [eBit, yW, List.getElem_append_left i.isLt]
        have hej : eBit (W ++ [a]) yz y ⟨j.val, by omega⟩ = eBit W yz yW j := by
          simp only [eBit, yW, List.getElem_append_left j.isLt]
        rw [hq, hei, hej]
        exact hbad
      refine ⟨stateAfter W yz yW, (ih _).2 ⟨yW, hp3W, hp2W, rfl⟩, stateAfter (W ++ [a]) yz y, ?_, rfl⟩
      refine ⟨yLast, ?_, ?_⟩
      · intro hmem
        simp only [stateAfter, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rcases hmem with ⟨i, hz⟩ | ⟨i, j, hij, hin⟩
        · refine hp2 ⟨i.val, by omega⟩ ⟨W.length, by simp⟩ i.isLt ?_
          unfold zBad at hz
          have hq : qBit (W ++ [a]) y ⟨i.val, by omega⟩ ⟨W.length, by simp⟩ =
              xor (gf2Dot W[i.val].1 a.1) (gf2Dot (yW i) yLast) := by
            simp only [qBit, yW, yLast, List.getElem_append_left i.isLt]
            simp
          have hei : eBit (W ++ [a]) yz y ⟨i.val, by omega⟩ =
              xor W[i.val].2 (gf2Dot yz (yW i)) := by
            simp only [eBit, yW, List.getElem_append_left i.isLt]
          have hej : eBit (W ++ [a]) yz y ⟨W.length, by simp⟩ =
              xor a.2 (gf2Dot yz yLast) := by
            simp only [eBit, yLast]
            simp
          rw [hq, hei, hej]
          exact hz
        · refine hp3 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨W.length, by simp⟩ hij j.isLt ?_
          unfold innerBad at hin
          have hqij : qBit (W ++ [a]) y ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
              xor (gf2Dot W[i.val].1 W[j.val].1) (gf2Dot (yW i) (yW j)) := by
            simp only [qBit, yW, List.getElem_append_left i.isLt, List.getElem_append_left j.isLt]
          have hqjl : qBit (W ++ [a]) y ⟨j.val, by omega⟩ ⟨W.length, by simp⟩ =
              xor (gf2Dot W[j.val].1 a.1) (gf2Dot (yW j) yLast) := by
            simp only [qBit, yW, yLast, List.getElem_append_left j.isLt]
            simp
          have hqil : qBit (W ++ [a]) y ⟨i.val, by omega⟩ ⟨W.length, by simp⟩ =
              xor (gf2Dot W[i.val].1 a.1) (gf2Dot (yW i) yLast) := by
            simp only [qBit, yW, yLast, List.getElem_append_left i.isLt]
            simp
          rw [hqij, hqjl, hqil]
          exact hin
      · refine Prod.ext rfl (Prod.ext ?_ ?_)
        · ext c
          simp only [stateAfter, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨idx, rfl⟩
            by_cases hi : idx.val < W.length
            · right
              refine ⟨⟨idx.val, hi⟩, ?_⟩
              simp [yW, List.getElem_append_left hi]
            · left
              have hidx_lt : idx.val < W.length + 1 := by simpa [hlen] using idx.isLt
              have hidx : idx = ⟨W.length, by simp⟩ := Fin.ext (show idx.val = W.length by omega)
              rw [hidx]
              simp [yLast]
          · rintro (rfl | ⟨i, rfl⟩)
            · refine ⟨⟨W.length, by simp⟩, ?_⟩
              simp [yLast]
            · refine ⟨⟨i.val, by omega⟩, ?_⟩
              simp [yW, List.getElem_append_left i.isLt]
        · ext f'
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_biUnion]
          dsimp only [stateAfter]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro (⟨idx, hz⟩ | ⟨i, j, hij, hin⟩)
            · by_cases hi : idx.val < W.length
              · left; left; left
                refine ⟨⟨idx.val, hi⟩, ?_⟩
                simpa [yW, List.getElem_append_left hi] using hz
              · left; right
                have hidx_lt : idx.val < W.length + 1 := by simpa [hlen] using idx.isLt
                have hidx : idx = ⟨W.length, by simp⟩ := Fin.ext (show idx.val = W.length by omega)
                rw [hidx] at hz
                simpa [yLast] using hz
            · by_cases hj : j.val < W.length
              · have hi : i.val < W.length := lt_trans hij hj
                left; left; right
                refine ⟨⟨i.val, hi⟩, ⟨j.val, hj⟩, hij, ?_⟩
                simpa [yW, List.getElem_append_left hi, List.getElem_append_left hj] using hin
              · have hj_lt : j.val < W.length + 1 := by simpa [hlen] using j.isLt
                have hj' : j = ⟨W.length, by simp⟩ := Fin.ext (show j.val = W.length by omega)
                rw [hj'] at hij hin
                have hi : i.val < W.length := hij
                right
                refine ⟨(W[i.val].1, yW ⟨i.val, hi⟩), ⟨⟨i.val, hi⟩, rfl⟩, ?_⟩
                simpa [yW, yLast, List.getElem_append_left hi] using hin
          · rintro (((⟨i, hz⟩ | ⟨i, j, hij, hin⟩) | hzLast) | ⟨c₁, ⟨i, rfl⟩, hinLast⟩)
            · left
              refine ⟨⟨i.val, by omega⟩, ?_⟩
              simpa [yW, List.getElem_append_left i.isLt] using hz
            · right
              refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, hij, ?_⟩
              simpa [yW, List.getElem_append_left i.isLt, List.getElem_append_left j.isLt] using hin
            · left
              refine ⟨⟨W.length, by simp⟩, ?_⟩
              simpa [yLast] using hzLast
            · right
              refine ⟨⟨i.val, by omega⟩, ⟨W.length, by simp⟩, i.isLt, ?_⟩
              simpa [yW, yLast, List.getElem_append_left i.isLt] using hinLast

/-- Exact soundness and completeness of the NFA `N_k`: `W ∈ wordLang k ↔ nfaAccepts k W`. -/
theorem mem_wordLang_iff_nfaAccepts {k : ℕ} (W : List (Letter k)) :
    W ∈ wordLang k ↔ nfaAccepts k W := by
  rw [mem_wordLang_iff_p2_p3]
  unfold nfaAccepts nfaAcceptsFrom nfaStart
  constructor
  · rintro ⟨yz, y, hp3, hp2⟩
    refine ⟨(yz, ∅, ∅), ⟨rfl, rfl⟩, stateAfter W yz y, ?_⟩
    exact (nfaRunFrom_iff_p2_p3_stateAfter W yz _).2 ⟨y, hp3, hp2, rfl⟩
  · rintro ⟨⟨yz, C, F⟩, ⟨rfl, rfl⟩, s, hrun⟩
    obtain ⟨y, hp3, hp2, _⟩ := (nfaRunFrom_iff_p2_p3_stateAfter W yz s).1 hrun
    exact ⟨yz, y, hp3, hp2⟩

end InversionCriticalM3
