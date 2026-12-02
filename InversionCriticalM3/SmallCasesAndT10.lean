/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import InversionCriticalM3.DijoinLowerBound

import Mathlib.Tactic

/-!
# Small Cases (`k = 0`, `V5`) and Unconditional Pure-Kernel Verification of `T10`

100% unconditional pure-kernel formalization of:

1. **`k = 0` (`C3`, `IC_1 = {C3}`, `m_1 = 3`):**
   - Every bound `T` of `I_0` has `3` vertices, `inv(T) = 1`, and `T ≃ C3` (`bound_zero_card_and_iso`).
   - Exact `maxBoundOrder 0 = 3` and `maxInvCriticalOrder 1 = 3`.
2. **`k = 1` (BBBP's `V5`, `ERRATA.md` Correction 2, and `6 ≤ m_2`):**
   - `V5` on `Fin 5` (forward arcs except `3 → 0, 3 → 1, 4 → 1` — explicitly `V5`, NOT `T5` per
     `ERRATA.md` Correction 2) satisfies `invNum V5 = 2`, `IsInvCritical 2 V5`, and `IsBound 1 V5`.
   - `6 ≤ maxInvCriticalOrder 2` via `dijoinC3 2`.
3. **Unconditional Pure-Kernel `T10` (`invNum T10 = 3`, `IsInvCritical 3 T10`, `10 ≤ m_3`):**
   - `T10` on `Fin 10` (forward arcs except `5 → 0, 5 → 1, 6 → 1, 8 → 3, 8 → 4, 9 → 4`) is the
     `AAABBAABBB` merge of two disjoint copies of `V5` (`{0,1,2,5,6}` and `{3,4,7,8,9}`) with all
     cross arcs forward.
   - `HasInvLe T10 3` via an explicit 3-set labelling witness.
   - `¬ HasInvLe T10 2` via a compact 3-cycle-pruned branch-and-bound refutation tree `t10Cert2`
     verified purely by `decide +kernel` (ZERO `native_decide`, ZERO `set_option`).
   - `∀ v : Fin 10, invNum (T10.delete v) = 2` (10 explicit 2-set witnesses, and `¬ HasInvLe · 1`
     from survival of one of the two disjoint `V5` copies).
   - Concludes `invNum T10 = 3`, `IsInvCritical 3 T10`, `IsBound 2 T10`, `10 ≤ maxInvCriticalOrder 3`,
     and `10 ≤ maxBoundOrder 2`.
4. **All 4 Structural Invariants of `T10` (100% Unconditional Pure Kernel):**
   - Exact per-vertex out-degrees `[8, 6, 7, 5, 3, 6, 4, 2, 3, 1]` and sorted score sequence
     `[1, 2, 3, 3, 4, 5, 6, 6, 7, 8]`.
   - Trivial automorphism group `|Aut(T10)| = 1` (`∀ φ : Iso T10 T10, ∀ v, φ.toEquiv v = v`).
   - Primality (`IsPrime T10`: no nontrivial interval `1 < |S| < 10`), via verified 8-step closure
     witnesses for all `45` vertex pairs.
   - Exact minimum feedback arc set `fas(T10) = 6` (`≤ 6` by identity ordering; `≥ 6` via verified
     1024-entry subset-DP certificate `t10FasDPTree` checked by `decide +kernel`).
-/

@[expose] public section

namespace InversionCriticalM3

open Finset

/-! ## 1. Exact `k = 0` Classification: `IC_1 = {C3}`, `m_1 = 3` -/

/-- The directed 3-cycle `C_3` (`0 → 1 → 2 → 0`), defined as `dijoinC3 1`. -/
abbrev C3 : Tournament (Fin 3) := dijoinC3 1

theorem invNum_C3 : invNum C3 = 1 :=
  invNum_dijoinC3 1

theorem isInvCritical_C3 : IsInvCritical 1 C3 :=
  isInvCritical_dijoinC3 (by omega)

theorem isBound_zero_C3 : IsBound 0 C3 :=
  isBound_dijoinC3_succ 0

/-- Every bound of `I_0` has `3` vertices, inversion number `1`, and is isomorphic to `C_3`. -/
theorem bound_zero_card_and_iso {V : Type*} [Fintype V] (T : Tournament V) (hB : IsBound 0 T) :
    Fintype.card V = 3 ∧ invNum T = 1 ∧ Nonempty (Iso T C3) := by
  classical
  have hnot0 : ¬ HasNo3Cycle T := by
    intro hno
    exact hB.1 ((hasInvLe_zero_iff T).2 ((isAcyclic_iff_hasNo3Cycle T).2 hno))
  unfold HasNo3Cycle at hnot0
  push Not at hnot0
  obtain ⟨a, b, c, hab, hbc, hca⟩ := hnot0
  have hab_ne : a ≠ b := T.ne_of_edge hab
  have hbc_ne : b ≠ c := T.ne_of_edge hbc
  have hca_ne : c ≠ a := T.ne_of_edge hca
  have hall : ∀ x : V, x = a ∨ x = b ∨ x = c := by
    intro x
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hxa, hxb, hxc⟩
    have hdel : HasNo3Cycle (T.delete x) :=
      (isAcyclic_iff_hasNo3Cycle _).1 ((hasInvLe_zero_iff _).1 (hB.2 x))
    exact hdel ⟨a, hxa.symm⟩ ⟨b, hxb.symm⟩ ⟨c, hxc.symm⟩ ⟨hab, hbc, hca⟩
  let toV : Fin 3 → V := fun i =>
    match i.val with
    | 0 => a
    | 1 => b
    | _ => c
  let ofV : V → Fin 3 := fun x =>
    if x = a then 0 else if x = b then 1 else 2
  let e : Fin 3 ≃ V :=
    { toFun := toV
      invFun := ofV
      left_inv := fun i => by
        fin_cases i <;> simp [toV, ofV, hca_ne, hab_ne.symm, hbc_ne.symm]
      right_inv := fun x => by
        rcases hall x with rfl | rfl | rfl <;>
          simp [toV, ofV, hca_ne, hab_ne.symm, hbc_ne.symm] }
  have hmap : ∀ i j : Fin 3, C3.edge i j ↔ T.edge (e i) (e j) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [e, toV, C3, dijoinC3_edge_iff, T.irrefl, hab, hbc, hca,
        T.asymm a b hab, T.asymm b c hbc, T.asymm c a hca]
  let φ : Iso T C3 := (Iso.mk e hmap).symm
  refine ⟨?_, ?_, ⟨φ⟩⟩
  · have hcard := Fintype.card_congr φ.toEquiv
    simpa using hcard
  · rw [invNum_iso φ, invNum_C3]

theorem bound_zero_isInvCritical {V : Type*} [Fintype V] (T : Tournament V) (hB : IsBound 0 T) :
    IsInvCritical 1 T :=
  hB.isInvCritical_of_invNum_eq (bound_zero_card_and_iso T hB).2.1

theorem maxBoundOrder_zero : maxBoundOrder 0 = 3 := by
  apply le_antisymm
  · rw [maxBoundOrder_le_iff]
    intro n T hB
    have hcard := (bound_zero_card_and_iso T hB).1
    rw [Fintype.card_fin] at hcard
    omega
  · have h := card_le_maxBoundOrder 0 C3 isBound_zero_C3
    simpa using h

theorem maxInvCriticalOrder_one : maxInvCriticalOrder 1 = 3 := by
  rw [maxInvCriticalOrder_eq_iff (by omega)]
  refine ⟨⟨C3, isInvCritical_C3⟩, ?_⟩
  intro n T hC
  have hcard := (bound_zero_card_and_iso T (by simpa using hC.isBound (by omega))).1
  rw [Fintype.card_fin] at hcard
  omega

theorem hasInvLe_zero_iff_subtournaments_le_three {V : Type*} [Fintype V] (T : Tournament V) :
    HasInvLe T 0 ↔ ∀ S : Finset V, S.card ≤ 3 → HasInvLe (T.induceFinset S) 0 := by
  constructor
  · intro h S _
    exact h.induceFinset S
  · intro hall
    by_contra hnot
    obtain ⟨S, hB⟩ := exists_bound_subtournament 0 T hnot
    have hcard : S.card = 3 := by
      have h := (bound_zero_card_and_iso (T.induceFinset S) hB).1
      simpa [Fintype.card_coe] using h
    exact hB.1 (hall S (by omega))

/-! ## 2. Compact Pure-Kernel Label Types and BBBP's `V5` (`ERRATA.md` Correction 2) -/

/-- Two-bit GF(2) label for fast division-free kernel reduction (`k = 2`). -/
inductive Lab2 where
  | c0 | c1 | c2 | c3
  deriving DecidableEq

/-- GF(2) dot product on `Lab2`. -/
def Lab2.dot : Lab2 → Lab2 → Bool
  | .c0, _ => false
  | _, .c0 => false
  | .c1, .c1 => true
  | .c1, .c2 => false
  | .c1, .c3 => true
  | .c2, .c1 => false
  | .c2, .c2 => true
  | .c2, .c3 => true
  | .c3, .c1 => true
  | .c3, .c2 => true
  | .c3, .c3 => false

/-- Conversion from `Lab2` to `Vec 2 = Fin 2 → Bool`. -/
def Lab2.toVec : Lab2 → Vec 2
  | .c0 => fun _ => false
  | .c1 => fun i => i.val == 0
  | .c2 => fun i => i.val == 1
  | .c3 => fun _ => true

/-- Conversion from `Vec 2` to `Lab2`. -/
def Lab2.ofVec (v : Vec 2) : Lab2 :=
  match v 0, v 1 with
  | false, false => .c0
  | true, false => .c1
  | false, true => .c2
  | true, true => .c3

theorem Lab2.dot_eq_gf2Dot (a b : Lab2) : a.dot b = gf2Dot a.toVec b.toVec := by
  cases a <;> cases b <;> rfl

theorem Lab2.toVec_ofVec (v : Vec 2) : (Lab2.ofVec v).toVec = v := by
  funext i
  fin_cases i
  · cases h0 : v 0 <;> cases h1 : v 1 <;> simp [Lab2.ofVec, Lab2.toVec, h0, h1]
  · cases h0 : v 0 <;> cases h1 : v 1 <;> simp [Lab2.ofVec, Lab2.toVec, h0, h1]

theorem Lab2.dot_ofVec (u v : Vec 2) : (Lab2.ofVec u).dot (Lab2.ofVec v) = gf2Dot u v := by
  rw [Lab2.dot_eq_gf2Dot, Lab2.toVec_ofVec, Lab2.toVec_ofVec]

/-- Boolean adjacency matrix of BBBP's `V5` on `Fin 5`: forward (`i < j`) except the three
backward arcs `3 → 0, 3 → 1, 4 → 1` (`ERRATA.md` Correction 2: `V5`, NOT `T5`). -/
def v5Adj (u v : Fin 5) : Bool :=
  if u == v then false
  else if (u.val == 3 && v.val == 0) || (u.val == 3 && v.val == 1) || (u.val == 4 && v.val == 1) then true
  else if (u.val == 0 && v.val == 3) || (u.val == 1 && v.val == 3) || (u.val == 1 && v.val == 4) then false
  else decide (u.val < v.val)

/-- BBBP's 2-inversion-critical 5-vertex tournament `V5`. -/
def V5 : Tournament (Fin 5) :=
  Tournament.ofBool v5Adj
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

instance : DecidableRel V5.edge :=
  fun u v => inferInstanceAs (Decidable (v5Adj u v = true))

private def v5Wit2 : Fin 5 → Lab2
  | ⟨0, _⟩ => .c0
  | ⟨1, _⟩ => .c0
  | ⟨2, _⟩ => .c1
  | ⟨3, _⟩ => .c3
  | ⟨4, _⟩ => .c3

private def v5Flip2 (y : Fin 5 → Lab2) (u v : Fin 5) : Bool :=
  if y u |>.dot (y v) then v5Adj v u else v5Adj u v

private lemma v5Wit2_no3Cycle :
    ∀ u v w : Fin 5, (!(v5Flip2 v5Wit2 u v && v5Flip2 v5Wit2 v w && v5Flip2 v5Wit2 w u)) = true := by
  decide +kernel

theorem hasInvLe_V5_two : HasInvLe V5 2 := by
  rw [hasInvLe_iff_labels_no3Cycle]
  refine ⟨fun u => (v5Wit2 u).toVec, ?_⟩
  intro u v w ⟨h1, h2, h3⟩
  have hcheck := v5Wit2_no3Cycle u v w
  have hf : ∀ a b : Fin 5, (invertByLabels V5 (fun x => (v5Wit2 x).toVec)).edge a b ↔
      v5Flip2 v5Wit2 a b = true := by
    intro a b
    simp only [invertByLabels, V5, Tournament.ofBool, v5Flip2, ← Lab2.dot_eq_gf2Dot]
    cases (v5Wit2 a).dot (v5Wit2 b) <;> simp
  rw [hf] at h1 h2 h3
  simp [h1, h2, h3] at hcheck

private def v5Flip1 (y : Fin 5 → Bool) (u v : Fin 5) : Bool :=
  if y u && y v then v5Adj v u else v5Adj u v

private def v5Has3Cycle1 (b0 b1 b2 b3 b4 : Bool) : Bool :=
  let y : Fin 5 → Bool := fun i =>
    match i.val with
    | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4
  (List.finRange 5).any fun u =>
    (List.finRange 5).any fun v =>
      (List.finRange 5).any fun w =>
        v5Flip1 y u v && v5Flip1 y v w && v5Flip1 y w u

private lemma v5Has3Cycle1_all :
    ∀ b0 b1 b2 b3 b4 : Bool, v5Has3Cycle1 b0 b1 b2 b3 b4 = true := by
  decide +kernel

theorem not_hasInvLe_V5_one : ¬ HasInvLe V5 1 := by
  rw [hasInvLe_iff_labels_no3Cycle]
  rintro ⟨y, hno⟩
  have hcyc := v5Has3Cycle1_all (y 0 0) (y 1 0) (y 2 0) (y 3 0) (y 4 0)
  simp only [v5Has3Cycle1, List.any_eq_true, Bool.and_eq_true] at hcyc
  obtain ⟨u, _, v, _, w, _, ⟨h1, h2⟩, h3⟩ := hcyc
  let yb : Fin 5 → Bool := fun i =>
    match i.val with
    | 0 => y 0 0 | 1 => y 1 0 | 2 => y 2 0 | 3 => y 3 0 | _ => y 4 0
  have hyb : ∀ i : Fin 5, yb i = y i 0 := by
    intro i; fin_cases i <;> rfl
  have hf : ∀ a b : Fin 5, v5Flip1 yb a b = true → (invertByLabels V5 y).edge a b := by
    intro a b hab
    have hdot : gf2Dot (y a) (y b) = (yb a && yb b) := by
      rw [hyb a, hyb b]
      change (List.finRange 1).foldl (fun acc i => xor acc (y a i && y b i)) false = (y a 0 && y b 0)
      simp [List.finRange_succ]
    simp only [invertByLabels, V5, Tournament.ofBool, hdot]
    simpa [v5Flip1] using hab
  exact hno u v w ⟨hf u v h1, hf v w h2, hf w u h3⟩

theorem invNum_V5 : invNum V5 = 2 := by
  rw [invNum_eq_iff]
  exact ⟨hasInvLe_V5_two, Or.inr not_hasInvLe_V5_one⟩

private def v5DelWit1 (d : Fin 5) (u : Fin 5) : Bool :=
  match d.val, u.val with
  | 0, 2 | 0, 3 | 0, 4 => true
  | 1, 2 | 1, 3 => true
  | 3, 2 | 3, 4 => true
  | 4, 2 | 4, 3 => true
  | _, _ => false

private lemma v5DelWit1_no3Cycle :
    ∀ d u v w : Fin 5,
      (u != d && v != d && w != d) = true →
      (!(v5Flip1 (v5DelWit1 d) u v && v5Flip1 (v5DelWit1 d) v w && v5Flip1 (v5DelWit1 d) w u)) = true := by
  decide +kernel

theorem hasInvLe_V5_delete_one (d : Fin 5) : HasInvLe (V5.delete d) 1 := by
  rw [hasInvLe_iff_labels_no3Cycle]
  refine ⟨fun x (_ : Fin 1) => v5DelWit1 d x.1, ?_⟩
  intro ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ ⟨h1, h2, h3⟩
  have hne : (u != d && v != d && w != d) = true := by
    simp [hu, hv, hw]
  have hcheck := v5DelWit1_no3Cycle d u v w hne
  have hf : ∀ (a b : {x : Fin 5 // x ≠ d}),
      (invertByLabels (V5.delete d) (fun x (_ : Fin 1) => v5DelWit1 d x.1)).edge a b →
      v5Flip1 (v5DelWit1 d) a.1 b.1 = true := by
    intro a b hab
    have hdot : gf2Dot (fun _ : Fin 1 => v5DelWit1 d a.1) (fun _ : Fin 1 => v5DelWit1 d b.1) =
        (v5DelWit1 d a.1 && v5DelWit1 d b.1) := by
      simp [gf2Dot, List.finRange_succ]
    simp only [invertByLabels, Tournament.delete, Tournament.induce, Tournament.comap, V5,
      Tournament.ofBool, hdot] at hab
    simpa [v5Flip1] using hab
  have h1' := hf ⟨u, hu⟩ ⟨v, hv⟩ h1
  have h2' := hf ⟨v, hv⟩ ⟨w, hw⟩ h2
  have h3' := hf ⟨w, hw⟩ ⟨u, hu⟩ h3
  simp [h1', h2', h3'] at hcheck

theorem isInvCritical_V5 : IsInvCritical 2 V5 :=
  ⟨invNum_V5, hasInvLe_V5_delete_one⟩

theorem isBound_one_V5 : IsBound 1 V5 := by
  simpa using isInvCritical_V5.isBound (by omega)

theorem six_le_maxInvCriticalOrder_two : 6 ≤ maxInvCriticalOrder 2 := by
  simpa using (maxInvCriticalOrder_sandwich (k := 2) (by omega)).1

/-! ## 3. `T10`: Definition, `AAABBAABBB` Merge of Two `V5`s, and Unconditional 3-Criticality -/

/-- Boolean adjacency matrix of the unique 10-vertex 3-inversion-critical tournament `T10`:
forward (`i < j`) except the six backward arcs `5 → 0, 5 → 1, 6 → 1, 8 → 3, 8 → 4, 9 → 4`. -/
def t10Adj (u v : Fin 10) : Bool :=
  if u == v then false
  else if (u.val == 5 && v.val == 0) || (u.val == 5 && v.val == 1) || (u.val == 6 && v.val == 1) ||
          (u.val == 8 && v.val == 3) || (u.val == 8 && v.val == 4) || (u.val == 9 && v.val == 4) then true
  else if (u.val == 0 && v.val == 5) || (u.val == 1 && v.val == 5) || (u.val == 1 && v.val == 6) ||
          (u.val == 3 && v.val == 8) || (u.val == 4 && v.val == 8) || (u.val == 4 && v.val == 9) then false
  else decide (u.val < v.val)

/-- The 10-vertex 3-inversion-critical tournament `T10`. -/
def T10 : Tournament (Fin 10) :=
  Tournament.ofBool t10Adj
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

instance : DecidableRel T10.edge :=
  fun u v => inferInstanceAs (Decidable (t10Adj u v = true))

/-- Embedding of Copy A (`{0, 1, 2, 5, 6}`) of `V5` inside `T10` (`AAABBAABBB` merge). -/
def copyAEmb (i : Fin 5) : Fin 10 :=
  match i.val with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 5 | _ => 6

/-- Embedding of Copy B (`{3, 4, 7, 8, 9}`) of `V5` inside `T10` (`AAABBAABBB` merge). -/
def copyBEmb (i : Fin 5) : Fin 10 :=
  match i.val with
  | 0 => 3 | 1 => 4 | 2 => 7 | 3 => 8 | _ => 9

theorem copyAEmb_injective : Function.Injective copyAEmb := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [copyAEmb] at h ⊢

theorem copyBEmb_injective : Function.Injective copyBEmb := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [copyBEmb] at h ⊢

theorem copyA_disjoint_copyB (a b : Fin 5) : copyAEmb a ≠ copyBEmb b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem T10_partition_AB (v : Fin 10) :
    (∃ a : Fin 5, copyAEmb a = v) ∨ (∃ b : Fin 5, copyBEmb b = v) := by
  fin_cases v
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inl ⟨2, rfl⟩
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨1, rfl⟩
  · exact Or.inl ⟨3, rfl⟩
  · exact Or.inl ⟨4, rfl⟩
  · exact Or.inr ⟨2, rfl⟩
  · exact Or.inr ⟨3, rfl⟩
  · exact Or.inr ⟨4, rfl⟩

/-- Copy A `{0, 1, 2, 5, 6}` in `T10` induces a tournament isomorphic to `V5`. -/
theorem T10_comap_copyA_iso_V5 : Nonempty (Iso (T10.comap copyAEmb copyAEmb_injective) V5) := by
  refine ⟨⟨Equiv.refl (Fin 5), ?_⟩⟩
  have h : ∀ u v : Fin 5, t10Adj (copyAEmb u) (copyAEmb v) = v5Adj u v := by decide +kernel
  intro u v
  simp [Tournament.comap, T10, V5, Tournament.ofBool, h]

/-- Copy B `{3, 4, 7, 8, 9}` in `T10` induces a tournament isomorphic to `V5`. -/
theorem T10_comap_copyB_iso_V5 : Nonempty (Iso (T10.comap copyBEmb copyBEmb_injective) V5) := by
  refine ⟨⟨Equiv.refl (Fin 5), ?_⟩⟩
  have h : ∀ u v : Fin 5, t10Adj (copyBEmb u) (copyBEmb v) = v5Adj u v := by decide +kernel
  intro u v
  simp [Tournament.comap, T10, V5, Tournament.ofBool, h]

/-- All cross arcs between Copy A and Copy B in `T10` point strictly forward (`i < j`). -/
theorem T10_cross_arcs_forward (a b : Fin 5) :
    (copyAEmb a < copyBEmb b → T10.edge (copyAEmb a) (copyBEmb b)) ∧
    (copyBEmb b < copyAEmb a → T10.edge (copyBEmb b) (copyAEmb a)) := by
  have h1 : ∀ a b : Fin 5, copyAEmb a < copyBEmb b → t10Adj (copyAEmb a) (copyBEmb b) = true := by
    decide +kernel
  have h2 : ∀ a b : Fin 5, copyBEmb b < copyAEmb a → t10Adj (copyBEmb b) (copyAEmb a) = true := by
    decide +kernel
  exact ⟨h1 a b, h2 a b⟩

/-! ### 3a. Upper bound `HasInvLe T10 3` -/

private def t10Wit3 (u : Fin 10) : Vec 3 :=
  match u.val with
  | 0 | 1 => fun _ => false
  | 2 | 3 | 4 => fun i => i.val == 0
  | 5 | 6 | 7 => fun i => i.val == 0 || i.val == 1
  | _ => fun _ => true

private def t10Flip3 (u v : Fin 10) : Bool :=
  if gf2Dot (t10Wit3 u) (t10Wit3 v) then t10Adj v u else t10Adj u v

private lemma t10Wit3_no3Cycle :
    ∀ u v w : Fin 10, !(t10Flip3 u v && t10Flip3 v w && t10Flip3 w u) = true := by
  decide +kernel

theorem hasInvLe_T10_three : HasInvLe T10 3 := by
  rw [hasInvLe_iff_labels_no3Cycle]
  refine ⟨t10Wit3, ?_⟩
  intro u v w ⟨h1, h2, h3⟩
  have hcheck := t10Wit3_no3Cycle u v w
  have hf : ∀ a b : Fin 10, (invertByLabels T10 t10Wit3).edge a b ↔ t10Flip3 a b = true := by
    intro a b
    simp only [invertByLabels, T10, Tournament.ofBool, t10Flip3]
    cases gf2Dot (t10Wit3 a) (t10Wit3 b) <;> simp
  rw [hf] at h1 h2 h3
  simp [h1, h2, h3] at hcheck

/-! ### 3b. Pure-kernel lower bound `¬ HasInvLe T10 2` via 3-cycle-pruned branch-and-bound certificate -/

/-- Flat partial assignment of `Lab2` labels to the `10` vertices of `T10` (zero `Nat` arithmetic). -/
structure Assign10 where
  a0 : Option Lab2
  a1 : Option Lab2
  a2 : Option Lab2
  a3 : Option Lab2
  a4 : Option Lab2
  a5 : Option Lab2
  a6 : Option Lab2
  a7 : Option Lab2
  a8 : Option Lab2
  a9 : Option Lab2

def Assign10.empty : Assign10 :=
  ⟨none, none, none, none, none, none, none, none, none, none⟩

def Assign10.get (st : Assign10) (v : Fin 10) : Option Lab2 :=
  match v.val with
  | 0 => st.a0 | 1 => st.a1 | 2 => st.a2 | 3 => st.a3 | 4 => st.a4
  | 5 => st.a5 | 6 => st.a6 | 7 => st.a7 | 8 => st.a8 | _ => st.a9

def Assign10.set (st : Assign10) (v : Fin 10) (c : Lab2) : Assign10 :=
  match v.val with
  | 0 => { st with a0 := some c }
  | 1 => { st with a1 := some c }
  | 2 => { st with a2 := some c }
  | 3 => { st with a3 := some c }
  | 4 => { st with a4 := some c }
  | 5 => { st with a5 := some c }
  | 6 => { st with a6 := some c }
  | 7 => { st with a7 := some c }
  | 8 => { st with a8 := some c }
  | _ => { st with a9 := some c }

private lemma Assign10.get_set (st : Assign10) (v i : Fin 10) (c : Lab2) :
    (st.set v c).get i = if i = v then some c else st.get i := by
  fin_cases v <;> fin_cases i <;> rfl

/-- Refutation tree certificate proving `¬ HasInvLe T10 2`:
- `.l u v w` asserts that `(u, v, w)` is an already-assigned directed 3-cycle in the inverted tournament;
- `.b v c0 c1 c2 c3` branches on the four `Lab2` values of vertex `v`. -/
inductive Cert2 where
  | l (u v w : Fin 10)
  | b (v : Fin 10) (c0 c1 c2 c3 : Cert2)

def t10FlipEdge2 (u v : Fin 10) (lu lv : Lab2) : Bool :=
  if lu.dot lv then t10Adj v u else t10Adj u v

def Cert2.check (st : Assign10) : Cert2 → Bool
  | .l u v w =>
    match st.get u, st.get v, st.get w with
    | some lu, some lv, some lw =>
      t10FlipEdge2 u v lu lv && t10FlipEdge2 v w lv lw && t10FlipEdge2 w u lw lu
    | _, _, _ => false
  | .b v c0 c1 c2 c3 =>
    c0.check (st.set v .c0) &&
    c1.check (st.set v .c1) &&
    c2.check (st.set v .c2) &&
    c3.check (st.set v .c3)

/-- Verified 3-cycle-pruned refutation tree for `T10` at `k = 2`. -/
def t10Cert2 : Cert2 :=
  .b 8 (.b 0 (.b 1 (.b 2 (.b 5 (.l 0 2 5) (.l 0 2 5) (.l 0 2 5) (.l 0 2 5)) (.b 3 (.b 5 (.l 8 3 5) (.l 8 3 5) (.l 8 3 5) (.l 8 3 5)) (.l 8 3 2) (.b 5 (.l 8 3 5) (.l 8 3 5) (.l 0 2 5) (.b 4 (.l 8 4 5) (.l 8 4 2) (.b 9 (.l 3 9 4) (.l 8 9 2) (.l 8 9 5) (.l 8 9 2)) (.l 8 4 2))) (.l 8 3 2)) (.b 3 (.b 5 (.l 8 3 5) (.l 8 3 5) (.l 8 3 5) (.l 8 3 5)) (.b 5 (.l 8 3 5) (.l 0 2 5) (.l 8 3 5) (.b 4 (.l 8 4 5) (.b 9 (.l 3 9 4) (.l 8 9 5) (.l 8 9 2) (.l 8 9 2)) (.l 8 4 2) (.l 8 4 2))) (.l 8 3 2) (.l 8 3 2)) (.b 3 (.b 5 (.l 8 3 5) (.l 8 3 5) (.l 8 3 5) (.l 8 3 5)) (.l 8 3 2) (.l 8 3 2) (.b 4 (.b 5 (.l 8 3 5) (.l 8 4 5) (.l 8 4 5) (.l 8 3 5)) (.l 8 4 2) (.l 8 4 2) (.b 5 (.l 8 3 5) (.b 6 (.l 8 3 6) (.l 0 6 5) (.b 7 (.l 8 3 7) (.l 0 7 5) (.l 1 7 6) (.l 8 3 7)) (.l 8 3 6)) (.b 6 (.l 8 3 6) (.b 7 (.l 8 3 7) (.l 1 7 6) (.l 0 7 5) (.l 8 3 7)) (.l 0 6 5) (.l 8 3 6)) (.l 8 3 5))))) (.b 3 (.b 5 (.l 8 3 5) (.l 8 3 5) (.l 8 3 5) (.l 8 3 5)) (.l 8 3 1) (.b 5 (.l 8 3 5) (.l 8 3 5) (.b 2 (.l 0 2 5) (.l 0 2 5) (.l 8 3 2) (.l 8 3 2)) (.l 0 1 5)) (.l 8 3 1)) (.b 3 (.b 5 (.l 8 3 5) (.l 8 3 5) (.l 8 3 5) (.l 8 3 5)) (.b 5 (.l 8 3 5) (.b 2 (.l 0 2 5) (.l 8 3 2) (.l 0 2 5) (.l 8 3 2)) (.l 8 3 5) (.l 0 1 5)) (.l 8 3 1) (.l 8 3 1)) (.b 3 (.b 5 (.l 8 3 5) (.l 8 3 5) (.l 8 3 5) (.l 8 3 5)) (.l 8 3 1) (.l 8 3 1) (.b 5 (.l 8 3 5) (.l 0 1 5) (.l 0 1 5) (.l 8 3 5)))) (.b 3 (.b 5 (.l 8 3 5) (.l 8 3 5) (.l 8 3 5) (.l 8 3 5)) (.l 8 3 0) (.b 1 (.b 2 (.b 5 (.l 8 3 5) (.l 8 3 5) (.l 0 2 5) (.l 1 2 5)) (.l 0 1 2) (.l 8 3 2) (.l 8 3 2)) (.b 6 (.l 8 3 6) (.l 8 3 6) (.l 0 6 1) (.b 2 (.l 0 2 6) (.l 1 6 2) (.l 8 3 2) (.l 8 3 2))) (.l 8 3 1) (.l 8 3 1)) (.l 8 3 0)) (.b 3 (.b 5 (.l 8 3 5) (.l 8 3 5) (.l 8 3 5) (.l 8 3 5)) (.b 1 (.b 2 (.b 5 (.l 8 3 5) (.l 0 2 5) (.l 8 3 5) (.l 1 2 5)) (.l 8 3 2) (.l 0 1 2) (.l 8 3 2)) (.l 8 3 1) (.b 6 (.l 8 3 6) (.l 0 6 1) (.l 8 3 6) (.b 2 (.l 0 2 6) (.l 8 3 2) (.l 1 6 2) (.l 8 3 2))) (.l 8 3 1)) (.l 8 3 0) (.l 8 3 0)) (.b 3 (.b 5 (.l 8 3 5) (.l 8 3 5) (.l 8 3 5) (.l 8 3 5)) (.l 8 3 0) (.l 8 3 0) (.b 1 (.b 7 (.l 8 3 7) (.l 0 1 7) (.l 0 1 7) (.l 8 3 7)) (.l 8 3 1) (.l 8 3 1) (.b 6 (.l 8 3 6) (.l 0 1 6) (.l 0 1 6) (.l 8 3 6))))) (.b 0 (.b 5 (.b 2 (.l 0 2 5) (.l 8 2 5) (.l 0 2 5) (.l 8 2 5)) (.l 8 5 0) (.b 1 (.b 6 (.b 2 (.l 0 2 5) (.l 8 2 5) (.l 1 2 6) (.l 8 2 6)) (.l 8 6 1) (.l 0 6 5) (.l 8 6 5)) (.b 2 (.l 8 1 2) (.l 8 2 5) (.l 8 1 2) (.b 3 (.l 8 3 5) (.l 0 3 5) (.l 1 3 2) (.l 8 2 3))) (.l 0 1 5) (.l 8 1 5)) (.l 8 5 0)) (.b 1 (.l 8 0 1) (.b 2 (.l 8 0 2) (.b 5 (.l 8 2 5) (.l 0 5 2) (.l 8 2 5) (.l 0 5 2)) (.l 8 0 2) (.b 6 (.l 8 0 6) (.l 1 6 2) (.l 8 0 6) (.b 3 (.l 0 3 6) (.l 8 6 3) (.l 0 3 2) (.l 8 2 3)))) (.l 8 0 1) (.b 2 (.l 8 0 2) (.b 5 (.l 8 2 5) (.l 0 5 2) (.l 8 1 5) (.l 0 5 1)) (.l 8 0 2) (.b 5 (.l 8 2 5) (.l 0 5 2) (.l 8 1 5) (.l 0 5 1)))) (.b 1 (.b 2 (.b 5 (.l 0 2 5) (.l 8 5 0) (.l 1 2 5) (.l 8 5 1)) (.b 5 (.l 8 2 5) (.l 8 5 0) (.l 8 2 5) (.l 8 5 1)) (.l 0 1 2) (.l 8 2 0)) (.b 2 (.l 8 1 2) (.b 5 (.l 8 2 5) (.l 8 5 0) (.l 8 2 5) (.l 1 5 2)) (.l 8 1 2) (.l 8 2 0)) (.b 6 (.l 0 6 1) (.l 8 6 1) (.b 2 (.l 0 2 6) (.l 8 2 6) (.l 1 6 2) (.l 8 2 0)) (.l 8 6 0)) (.l 8 1 0)) (.b 1 (.l 8 0 1) (.b 2 (.l 8 0 2) (.b 5 (.l 8 2 5) (.l 0 5 2) (.l 8 0 5) (.l 1 5 2)) (.l 8 1 2) (.l 0 2 1)) (.b 2 (.l 8 0 2) (.b 6 (.l 8 0 6) (.l 8 6 1) (.l 8 2 6) (.l 0 6 2)) (.b 6 (.l 8 0 6) (.l 8 6 1) (.l 1 6 2) (.l 8 6 2)) (.l 8 2 1)) (.b 6 (.l 8 0 6) (.l 0 1 6) (.l 8 1 6) (.b 2 (.l 8 0 2) (.l 0 6 2) (.l 8 6 2) (.l 1 2 6))))) (.b 0 (.b 5 (.b 2 (.l 0 2 5) (.l 0 2 5) (.l 8 2 5) (.l 8 2 5)) (.b 1 (.b 6 (.b 2 (.l 0 2 5) (.l 1 2 6) (.l 8 2 5) (.l 8 2 6)) (.l 0 6 5) (.l 8 6 1) (.l 8 6 5)) (.l 0 1 5) (.b 2 (.l 8 1 2) (.l 8 1 2) (.l 8 2 5) (.b 3 (.l 8 3 5) (.l 1 3 2) (.l 0 3 5) (.l 8 2 3))) (.l 8 1 5)) (.l 8 5 0) (.l 8 5 0)) (.b 1 (.b 2 (.b 5 (.l 0 2 5) (.l 1 2 5) (.l 8 5 0) (.l 8 5 1)) (.l 0 1 2) (.b 5 (.l 8 2 5) (.l 8 2 5) (.l 8 5 0) (.l 8 5 1)) (.l 8 2 0)) (.b 6 (.l 0 6 1) (.b 2 (.l 0 2 6) (.l 1 6 2) (.l 8 2 6) (.l 8 2 0)) (.l 8 6 1) (.l 8 6 0)) (.b 2 (.l 8 1 2) (.l 8 1 2) (.b 5 (.l 8 2 5) (.l 8 2 5) (.l 8 5 0) (.l 1 5 2)) (.l 8 2 0)) (.l 8 1 0)) (.b 1 (.l 8 0 1) (.l 8 0 1) (.b 2 (.l 8 0 2) (.l 8 0 2) (.b 5 (.l 8 2 5) (.l 8 2 5) (.l 0 5 2) (.l 0 5 2)) (.b 6 (.l 8 0 6) (.l 8 0 6) (.l 1 6 2) (.b 3 (.l 0 3 6) (.l 0 3 2) (.l 8 6 3) (.l 8 2 3)))) (.b 2 (.l 8 0 2) (.l 8 0 2) (.b 5 (.l 8 2 5) (.l 8 1 5) (.l 0 5 2) (.l 0 5 1)) (.b 5 (.l 8 2 5) (.l 8 1 5) (.l 0 5 2) (.l 0 5 1)))) (.b 1 (.l 8 0 1) (.b 2 (.l 8 0 2) (.b 6 (.l 8 0 6) (.l 1 6 2) (.l 8 6 1) (.l 8 6 2)) (.b 6 (.l 8 0 6) (.l 8 2 6) (.l 8 6 1) (.l 0 6 2)) (.l 8 2 1)) (.b 2 (.l 8 0 2) (.l 8 1 2) (.b 5 (.l 8 2 5) (.l 8 0 5) (.l 0 5 2) (.l 1 5 2)) (.l 0 2 1)) (.b 6 (.l 8 0 6) (.l 8 1 6) (.l 0 1 6) (.b 2 (.l 8 0 2) (.l 8 6 2) (.l 0 6 2) (.l 1 2 6))))) (.b 0 (.b 5 (.b 2 (.l 0 2 5) (.l 8 2 5) (.l 8 2 5) (.l 0 2 5)) (.l 8 5 0) (.l 8 5 0) (.b 1 (.b 2 (.l 0 2 5) (.b 3 (.l 8 3 5) (.b 4 (.l 8 4 5) (.b 9 (.l 8 9 4) (.l 0 9 5) (.l 8 2 9) (.l 8 9 3)) (.l 8 2 4) (.l 8 4 5)) (.l 8 2 3) (.l 8 3 5)) (.b 3 (.l 8 3 5) (.l 8 2 3) (.b 4 (.l 8 4 5) (.l 8 2 4) (.b 9 (.l 8 9 4) (.l 8 2 9) (.l 0 9 5) (.l 8 9 3)) (.l 8 4 5)) (.l 8 3 5)) (.l 0 2 5)) (.l 8 1 5) (.l 8 1 5) (.b 2 (.l 0 2 5) (.l 8 2 1) (.l 8 2 1) (.l 0 2 5)))) (.b 1 (.l 8 0 1) (.b 6 (.l 8 0 6) (.b 2 (.l 8 0 2) (.l 1 6 2) (.l 0 2 6) (.l 8 6 2)) (.l 0 6 1) (.l 8 1 6)) (.b 2 (.l 8 0 2) (.l 0 1 2) (.b 6 (.l 8 0 6) (.l 0 2 6) (.l 1 6 2) (.l 8 1 6)) (.b 6 (.l 8 0 6) (.l 8 6 2) (.l 8 6 2) (.l 8 1 6))) (.b 2 (.l 8 0 2) (.l 8 2 1) (.l 8 2 1) (.b 5 (.l 1 2 5) (.l 8 5 2) (.l 8 5 2) (.l 8 0 5)))) (.b 1 (.l 8 0 1) (.b 2 (.l 8 0 2) (.b 6 (.l 8 0 6) (.l 1 6 2) (.l 0 2 6) (.l 8 1 6)) (.l 0 1 2) (.b 6 (.l 8 0 6) (.l 8 6 2) (.l 8 6 2) (.l 8 1 6))) (.b 6 (.l 8 0 6) (.l 0 6 1) (.b 2 (.l 8 0 2) (.l 0 2 6) (.l 1 6 2) (.l 8 6 2)) (.l 8 1 6)) (.b 2 (.l 8 0 2) (.l 8 2 1) (.l 8 2 1) (.b 5 (.l 1 2 5) (.l 8 5 2) (.l 8 5 2) (.l 8 0 5)))) (.b 1 (.b 2 (.b 5 (.l 0 2 5) (.l 8 5 1) (.l 8 5 1) (.l 0 2 5)) (.l 8 2 0) (.l 8 2 0) (.b 5 (.l 0 2 5) (.l 8 5 1) (.l 8 5 1) (.l 0 2 5))) (.l 8 1 0) (.l 8 1 0) (.b 2 (.b 6 (.l 1 2 6) (.l 8 6 0) (.l 8 6 0) (.l 1 2 6)) (.l 8 2 0) (.l 8 2 0) (.b 5 (.l 0 2 5) (.l 8 5 2) (.l 8 5 2) (.l 0 2 5)))))

private lemma t10Cert2_valid : t10Cert2.check Assign10.empty = true := by
  decide +kernel

/-- Soundness of `Cert2.check`: any valid refutation tree rules out all compatible acyclic `Lab2`
labellings of `T10`. -/
theorem Cert2.sound (t : Cert2) (st : Assign10) (y : Fin 10 → Lab2)
    (hmatch : ∀ i c, st.get i = some c → y i = c)
    (hcheck : t.check st = true) :
    ¬ HasNo3Cycle (invertByLabels T10 (fun u => (y u).toVec)) := by
  induction t generalizing st with
  | l u v w =>
    simp only [Cert2.check] at hcheck
    cases hu : st.get u with
    | none => simp [hu] at hcheck
    | some lu =>
      cases hv : st.get v with
      | none => simp [hu, hv] at hcheck
      | some lv =>
        cases hw : st.get w with
        | none => simp [hu, hv, hw] at hcheck
        | some lw =>
          simp only [hu, hv, hw, Bool.and_eq_true] at hcheck
          rcases hcheck with ⟨⟨h1, h2⟩, h3⟩
          have hyu : y u = lu := hmatch u lu hu
          have hyv : y v = lv := hmatch v lv hv
          have hyw : y w = lw := hmatch w lw hw
          intro hno
          have hedge : ∀ a b : Fin 10, t10FlipEdge2 a b (y a) (y b) = true →
              (invertByLabels T10 (fun x => (y x).toVec)).edge a b := by
            intro a b hab
            simp only [invertByLabels, T10, Tournament.ofBool, ← Lab2.dot_eq_gf2Dot]
            simpa [t10FlipEdge2] using hab
          rw [← hyu, ← hyv] at h1
          rw [← hyv, ← hyw] at h2
          rw [← hyw, ← hyu] at h3
          exact hno u v w ⟨hedge u v h1, hedge v w h2, hedge w u h3⟩
  | b v c0 c1 c2 c3 ih0 ih1 ih2 ih3 =>
    simp only [Cert2.check, Bool.and_eq_true] at hcheck
    rcases hcheck with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    have hstep : ∀ (c : Lab2), y v = c → ∀ i d, (st.set v c).get i = some d → y i = d := by
      intro c hyc i d hget
      rw [Assign10.get_set] at hget
      by_cases hi : i = v
      · subst hi
        simp only [↓reduceIte, Option.some.injEq] at hget
        exact hyc.trans hget
      · simp only [hi, ↓reduceIte] at hget
        exact hmatch i d hget
    cases hv : y v
    · exact ih0 (st.set v .c0) (hstep .c0 hv) h0
    · exact ih1 (st.set v .c1) (hstep .c1 hv) h1
    · exact ih2 (st.set v .c2) (hstep .c2 hv) h2
    · exact ih3 (st.set v .c3) (hstep .c3 hv) h3

/-- Unconditional pure-kernel proof that `inv(T10) > 2`. -/
theorem not_hasInvLe_T10_two : ¬ HasInvLe T10 2 := by
  rw [hasInvLe_iff_labels_no3Cycle]
  rintro ⟨y, hno⟩
  let y2 : Fin 10 → Lab2 := fun u => Lab2.ofVec (y u)
  have hno2 : HasNo3Cycle (invertByLabels T10 (fun u => (y2 u).toVec)) := by
    have heq : (fun u => (y2 u).toVec) = y := by
      funext u
      exact Lab2.toVec_ofVec (y u)
    rwa [heq]
  exact Cert2.sound t10Cert2 Assign10.empty y2 (fun i _ h => by fin_cases i <;> simp [Assign10.get, Assign10.empty] at h)
    t10Cert2_valid hno2

/-! ### 3c. All 10 vertex deletions of `T10` have exact inversion number `2` -/

private def lab2OfNat : ℕ → Lab2
  | 0 => .c0 | 1 => .c1 | 2 => .c2 | _ => .c3

private def t10DelWit2 (d u : Fin 10) : Lab2 :=
  let code : ℕ :=
    match d.val, u.val with
    | 0, 2 | 0, 3 | 0, 4 => 3
    | 0, 5 | 0, 6 => 1
    | 0, 7 => 2
    | 1, 2 | 1, 3 | 1, 4 => 3
    | 1, 5 => 1
    | 1, 6 | 1, 7 => 2
    | 2, 3 | 2, 4 => 1
    | 2, 5 | 2, 6 | 2, 7 | 2, 9 => 3
    | 3, 2 | 3, 4 => 1
    | 3, 5 | 3, 6 | 3, 7 | 3, 8 | 3, 9 => 3
    | 4, 2 | 4, 3 => 1
    | 4, 5 | 4, 6 | 4, 7 | 4, 8 => 3
    | 5, 2 | 5, 3 | 5, 4 => 3
    | 5, 6 => 1
    | 5, 7 => 2
    | 6, 2 | 6, 3 | 6, 4 => 3
    | 6, 5 => 1
    | 6, 7 => 2
    | 7, 2 | 7, 3 | 7, 4 => 3
    | 7, 5 => 1
    | 7, 6 => 2
    | 8, 2 | 8, 3 | 8, 4 => 1
    | 8, 5 | 8, 6 | 8, 7 | 8, 9 => 3
    | 9, 2 | 9, 3 | 9, 4 => 1
    | 9, 5 | 9, 6 | 9, 7 | 9, 8 => 3
    | _, _ => 0
  lab2OfNat code

private lemma t10DelWit2_no3Cycle :
    ∀ d u v w : Fin 10,
      (u != d && v != d && w != d) →
      !(t10FlipEdge2 u v (t10DelWit2 d u) (t10DelWit2 d v) &&
        t10FlipEdge2 v w (t10DelWit2 d v) (t10DelWit2 d w) &&
        t10FlipEdge2 w u (t10DelWit2 d w) (t10DelWit2 d u)) = true := by
  decide +kernel

theorem hasInvLe_T10_delete_two (d : Fin 10) : HasInvLe (T10.delete d) 2 := by
  rw [hasInvLe_iff_labels_no3Cycle]
  refine ⟨fun x => (t10DelWit2 d x.1).toVec, ?_⟩
  intro ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ ⟨h1, h2, h3⟩
  have hne : (u != d && v != d && w != d) = true := by
    simp [hu, hv, hw]
  have hcheck := t10DelWit2_no3Cycle d u v w hne
  have hf : ∀ (a b : {x : Fin 10 // x ≠ d}),
      (invertByLabels (T10.delete d) (fun x => (t10DelWit2 d x.1).toVec)).edge a b →
      t10FlipEdge2 a.1 b.1 (t10DelWit2 d a.1) (t10DelWit2 d b.1) = true := by
    intro a b hab
    simp only [invertByLabels, Tournament.delete, Tournament.induce, Tournament.comap, T10,
      Tournament.ofBool, ← Lab2.dot_eq_gf2Dot] at hab
    simpa [t10FlipEdge2] using hab
  have h1' := hf ⟨u, hu⟩ ⟨v, hv⟩ h1
  have h2' := hf ⟨v, hv⟩ ⟨w, hw⟩ h2
  have h3' := hf ⟨w, hw⟩ ⟨u, hu⟩ h3
  simp [h1', h2', h3'] at hcheck

/-- Every vertex deletion of `T10` still contains an intact copy of `V5`, hence has `inv > 1`. -/
theorem not_hasInvLe_T10_delete_one (d : Fin 10) : ¬ HasInvLe (T10.delete d) 1 := by
  intro hdel
  rcases T10_partition_AB d with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · -- d lies in Copy A, so Copy B survives inside T10.delete d
    let emb : Fin 5 → {x : Fin 10 // x ≠ copyAEmb a} := fun i =>
      ⟨copyBEmb i, (copyA_disjoint_copyB a i).symm⟩
    have hemb_inj : Function.Injective emb := fun x y h =>
      copyBEmb_injective (congrArg Subtype.val h)
    have hB1 : HasInvLe ((T10.delete (copyAEmb a)).comap emb hemb_inj) 1 :=
      hdel.comap emb hemb_inj
    have hEq : Iso ((T10.delete (copyAEmb a)).comap emb hemb_inj) (T10.comap copyBEmb copyBEmb_injective) :=
      ⟨Equiv.refl (Fin 5), fun _ _ => Iff.rfl⟩
    obtain ⟨φB⟩ := T10_comap_copyB_iso_V5
    exact not_hasInvLe_V5_one ((HasInvLe.iso (hEq.trans φB)).1 hB1)
  · -- d lies in Copy B, so Copy A survives inside T10.delete d
    let emb : Fin 5 → {x : Fin 10 // x ≠ copyBEmb b} := fun i =>
      ⟨copyAEmb i, copyA_disjoint_copyB i b⟩
    have hemb_inj : Function.Injective emb := fun x y h =>
      copyAEmb_injective (congrArg Subtype.val h)
    have hA1 : HasInvLe ((T10.delete (copyBEmb b)).comap emb hemb_inj) 1 :=
      hdel.comap emb hemb_inj
    have hEq : Iso ((T10.delete (copyBEmb b)).comap emb hemb_inj) (T10.comap copyAEmb copyAEmb_injective) :=
      ⟨Equiv.refl (Fin 5), fun _ _ => Iff.rfl⟩
    obtain ⟨φA⟩ := T10_comap_copyA_iso_V5
    exact not_hasInvLe_V5_one ((HasInvLe.iso (hEq.trans φA)).1 hA1)

theorem invNum_T10_delete (d : Fin 10) : invNum (T10.delete d) = 2 := by
  rw [invNum_eq_iff]
  exact ⟨hasInvLe_T10_delete_two d, Or.inr (not_hasInvLe_T10_delete_one d)⟩

theorem invNum_T10 : invNum T10 = 3 := by
  rw [invNum_eq_iff]
  exact ⟨hasInvLe_T10_three, Or.inr not_hasInvLe_T10_two⟩

theorem isInvCritical_T10 : IsInvCritical 3 T10 :=
  ⟨invNum_T10, hasInvLe_T10_delete_two⟩

theorem isBound_two_T10 : IsBound 2 T10 := by
  simpa using isInvCritical_T10.isBound (by omega)

/-- Unconditional lower bound `10 ≤ m_3` witnessed by `T10 ∈ IC_3`. -/
theorem ten_le_maxInvCriticalOrder_three : 10 ≤ maxInvCriticalOrder 3 := by
  have h := card_le_maxInvCriticalOrder (k := 3) (by omega) T10 isInvCritical_T10
  simpa using h

/-- Unconditional lower bound `10 ≤ maxBoundOrder 2` witnessed by `T10`. -/
theorem ten_le_maxBoundOrder_two : 10 ≤ maxBoundOrder 2 := by
  have h := card_le_maxBoundOrder 2 T10 isBound_two_T10
  simpa using h

/-! ## 4. All Four Structural Invariants of `T10` (100% Unconditional Pure Kernel) -/

/-! ### 4a. Score sequence and trivial automorphism group `|Aut(T10)| = 1` -/

/-- Out-degree (score) of vertex `v` in a finite decidable tournament `T`. -/
def outDeg {V : Type*} [Fintype V] (T : Tournament V) [DecidableRel T.edge] (v : V) : ℕ :=
  (Finset.univ.filter (fun w => T.edge v w)).card

theorem outDeg_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : Tournament V₁} {T₂ : Tournament V₂}
    [DecidableRel T₁.edge] [DecidableRel T₂.edge]
    (φ : Iso T₁ T₂) (v : V₁) :
    outDeg T₂ (φ.toEquiv v) = outDeg T₁ v := by
  unfold outDeg
  apply Finset.card_bij (fun w _ => φ.toEquiv.symm w)
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact (φ.map_edge v (φ.toEquiv.symm w)).2 (by simpa using hw)
  · intro w₁ _ w₂ _ h
    exact φ.toEquiv.symm.injective h
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨φ.toEquiv u, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (φ.map_edge v u).1 hu

theorem T10_outDeg_list :
    (List.finRange 10).map (outDeg T10) = [8, 6, 7, 5, 3, 6, 4, 2, 3, 1] := by
  decide +kernel

private lemma eq_of_perm_pairwise_le {l₁ l₂ : List ℕ}
    (hp : List.Perm l₁ l₂) (h1 : List.Pairwise (· ≤ ·) l₁) (h2 : List.Pairwise (· ≤ ·) l₂) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact (List.perm_nil.1 hp.symm).symm
  | cons a as ih =>
    cases l₂ with
    | nil => exact False.elim (List.cons_ne_nil a as (List.perm_nil.1 hp))
    | cons b bs =>
      have ha_mem : a ∈ b :: bs := hp.subset List.mem_cons_self
      have hb_mem : b ∈ a :: as := hp.symm.subset List.mem_cons_self
      have hba : b ≤ a := by
        rcases List.mem_cons.1 ha_mem with rfl | hmem
        · exact le_rfl
        · exact (List.pairwise_cons.1 h2).1 a hmem
      have hab : a ≤ b := by
        rcases List.mem_cons.1 hb_mem with rfl | hmem
        · exact le_rfl
        · exact (List.pairwise_cons.1 h1).1 b hmem
      have heq : a = b := le_antisymm hab hba
      subst heq
      congr 1
      exact ih ((List.perm_cons a).1 hp) (List.pairwise_cons.1 h1).2 (List.pairwise_cons.1 h2).2

theorem T10_scores_perm :
    List.Perm ((List.finRange 10).map (outDeg T10)) [1, 2, 3, 3, 4, 5, 6, 6, 7, 8] := by
  rw [T10_outDeg_list, List.perm_iff_count]
  intro x
  by_cases hx : x < 10
  · have hsmall : ∀ y : Fin 10,
        List.count y.val [8, 6, 7, 5, 3, 6, 4, 2, 3, 1] =
        List.count y.val [1, 2, 3, 3, 4, 5, 6, 6, 7, 8] := by
      decide +kernel
    exact hsmall ⟨x, hx⟩
  · have h1 : x ∉ ([8, 6, 7, 5, 3, 6, 4, 2, 3, 1] : List ℕ) := by simp; omega
    have h2 : x ∉ ([1, 2, 3, 3, 4, 5, 6, 6, 7, 8] : List ℕ) := by simp; omega
    rw [List.count_eq_zero.2 h1, List.count_eq_zero.2 h2]

theorem T10_sorted_scores :
    ((List.finRange 10).map (outDeg T10)).mergeSort (fun a b => decide (a ≤ b)) =
      [1, 2, 3, 3, 4, 5, 6, 6, 7, 8] := by
  apply eq_of_perm_pairwise_le ((List.mergeSort_perm _ _).trans T10_scores_perm)
  · have hp := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
      (l := (List.finRange 10).map (outDeg T10))
      (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; omega)
    exact hp.imp (by intro a b h; simpa using h)
  · decide +kernel

/-- Every automorphism of `T10` is the identity (`|Aut(T10)| = 1`). -/
theorem T10_aut_trivial (φ : Iso T10 T10) (v : Fin 10) : φ.toEquiv v = v := by
  have hdeg : ∀ u : Fin 10, outDeg T10 (φ.toEquiv u) = outDeg T10 u := outDeg_iso φ
  have h0 : outDeg T10 0 = 8 := by decide +kernel
  have h1 : outDeg T10 1 = 6 := by decide +kernel
  have h2 : outDeg T10 2 = 7 := by decide +kernel
  have h3 : outDeg T10 3 = 5 := by decide +kernel
  have h4 : outDeg T10 4 = 3 := by decide +kernel
  have h5 : outDeg T10 5 = 6 := by decide +kernel
  have h6 : outDeg T10 6 = 4 := by decide +kernel
  have h7 : outDeg T10 7 = 2 := by decide +kernel
  have h8 : outDeg T10 8 = 3 := by decide +kernel
  have h9 : outDeg T10 9 = 1 := by decide +kernel
  have hfix0 : φ.toEquiv 0 = 0 := by
    have hd := hdeg 0; rw [h0] at hd
    generalize hq : φ.toEquiv 0 = q at hd
    fin_cases q <;> simp_all
  have hfix2 : φ.toEquiv 2 = 2 := by
    have hd := hdeg 2; rw [h2] at hd
    generalize hq : φ.toEquiv 2 = q at hd
    fin_cases q <;> simp_all
  have hfix3 : φ.toEquiv 3 = 3 := by
    have hd := hdeg 3; rw [h3] at hd
    generalize hq : φ.toEquiv 3 = q at hd
    fin_cases q <;> simp_all
  have hfix6 : φ.toEquiv 6 = 6 := by
    have hd := hdeg 6; rw [h6] at hd
    generalize hq : φ.toEquiv 6 = q at hd
    fin_cases q <;> simp_all
  have hfix7 : φ.toEquiv 7 = 7 := by
    have hd := hdeg 7; rw [h7] at hd
    generalize hq : φ.toEquiv 7 = q at hd
    fin_cases q <;> simp_all
  have hfix9 : φ.toEquiv 9 = 9 := by
    have hd := hdeg 9; rw [h9] at hd
    generalize hq : φ.toEquiv 9 = q at hd
    fin_cases q <;> simp_all
  have hfix1 : φ.toEquiv 1 = 1 := by
    have hd := hdeg 1; rw [h1] at hd
    have h01 : T10.edge 0 1 := by decide +kernel
    have h05 : ¬ T10.edge 0 5 := by decide +kernel
    have hmap01 : T10.edge 0 (φ.toEquiv 1) := by
      rw [← hfix0]
      exact (φ.map_edge 0 1).1 h01
    generalize hq : φ.toEquiv 1 = q at hd hmap01
    fin_cases q <;> simp_all
  have hfix5 : φ.toEquiv 5 = 5 := by
    have hd := hdeg 5; rw [h5] at hd
    have hne : φ.toEquiv 5 ≠ 1 := by
      rw [← hfix1]
      exact fun h => absurd (φ.toEquiv.injective h) (by decide)
    generalize hq : φ.toEquiv 5 = q at hd hne
    fin_cases q <;> simp_all
  have hfix4 : φ.toEquiv 4 = 4 := by
    have hd := hdeg 4; rw [h4] at hd
    have h34 : T10.edge 3 4 := by decide +kernel
    have h38 : ¬ T10.edge 3 8 := by decide +kernel
    have hmap34 : T10.edge 3 (φ.toEquiv 4) := by
      rw [← hfix3]
      exact (φ.map_edge 3 4).1 h34
    generalize hq : φ.toEquiv 4 = q at hd hmap34
    fin_cases q <;> simp_all
  have hfix8 : φ.toEquiv 8 = 8 := by
    have hd := hdeg 8; rw [h8] at hd
    have hne : φ.toEquiv 8 ≠ 4 := by
      rw [← hfix4]
      exact fun h => absurd (φ.toEquiv.injective h) (by decide)
    generalize hq : φ.toEquiv 8 = q at hd hne
    fin_cases q <;> simp_all
  fin_cases v <;> assumption

theorem T10_aut_unique (φ : Iso T10 T10) : φ = Iso.refl T10 := by
  cases φ with
  | mk e he =>
    have hEq : e = Equiv.refl (Fin 10) := Equiv.ext (T10_aut_trivial ⟨e, he⟩)
    subst hEq
    rfl

/-! ### 4b. Primality (`IsPrime T10`: no nontrivial interval `1 < |S| < 10`) -/

/-- A subset `S` of vertices of a tournament `T` is an **interval** (module) iff every external
vertex `x ∉ S` either beats every vertex of `S` or loses to every vertex of `S`. -/
def IsInterval {V : Type*} (T : Tournament V) (S : Finset V) : Prop :=
  ∀ x : V, x ∉ S → (∀ s ∈ S, T.edge x s) ∨ (∀ s ∈ S, T.edge s x)

/-- A finite tournament `T` is **prime** (indecomposable) iff it has no nontrivial interval
(`1 < |S| < |V|`). -/
def IsPrime {V : Type*} [Fintype V] (T : Tournament V) : Prop :=
  ∀ S : Finset V, IsInterval T S → S.card ≤ 1 ∨ S.card = Fintype.card V

/-- Flat 10-bit membership mask for `Fin 10` (used for both primality closure and FAS DP). -/
structure Mask10 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  b8 : Bool
  b9 : Bool
  deriving DecidableEq

def Mask10.empty : Mask10 :=
  ⟨false, false, false, false, false, false, false, false, false, false⟩

def Mask10.full : Mask10 :=
  ⟨true, true, true, true, true, true, true, true, true, true⟩

def Mask10.mem (m : Mask10) (v : Fin 10) : Bool :=
  match v.val with
  | 0 => m.b0 | 1 => m.b1 | 2 => m.b2 | 3 => m.b3 | 4 => m.b4
  | 5 => m.b5 | 6 => m.b6 | 7 => m.b7 | 8 => m.b8 | _ => m.b9

def Mask10.set (m : Mask10) (v : Fin 10) : Mask10 :=
  match v.val with
  | 0 => { m with b0 := true }
  | 1 => { m with b1 := true }
  | 2 => { m with b2 := true }
  | 3 => { m with b3 := true }
  | 4 => { m with b4 := true }
  | 5 => { m with b5 := true }
  | 6 => { m with b6 := true }
  | 7 => { m with b7 := true }
  | 8 => { m with b8 := true }
  | _ => { m with b9 := true }

private lemma Mask10.mem_set (m : Mask10) (v i : Fin 10) :
    (m.set v).mem i = (i == v || m.mem i) := by
  fin_cases v <;> fin_cases i <;> simp [Mask10.set, Mask10.mem]

private def t10PrimeWit (a b : Fin 10) : List (Fin 10 × Fin 10 × Fin 10) :=
  match a.val, b.val with
  | 0, 1 => [(1, 0, 6), (6, 0, 2), (6, 0, 3), (6, 0, 4), (0, 2, 5), (3, 0, 8), (8, 0, 7), (4, 0, 9)]
  | 0, 2 => [(2, 0, 1), (0, 2, 5), (5, 0, 3), (5, 0, 4), (1, 0, 6), (3, 0, 8), (8, 0, 7), (4, 0, 9)]
  | 0, 3 => [(3, 0, 1), (3, 0, 2), (0, 2, 5), (5, 0, 4), (1, 0, 6), (3, 0, 8), (8, 0, 7), (4, 0, 9)]
  | 0, 4 => [(4, 0, 1), (4, 0, 2), (4, 0, 3), (0, 2, 5), (1, 0, 6), (3, 0, 8), (8, 0, 7), (4, 0, 9)]
  | 0, 5 => [(5, 0, 2), (2, 0, 1), (5, 0, 3), (5, 0, 4), (1, 0, 6), (3, 0, 8), (8, 0, 7), (4, 0, 9)]
  | 0, 6 => [(6, 0, 2), (2, 0, 1), (6, 0, 3), (6, 0, 4), (0, 2, 5), (3, 0, 8), (8, 0, 7), (4, 0, 9)]
  | 0, 7 => [(7, 0, 1), (7, 0, 2), (7, 0, 3), (7, 0, 4), (0, 2, 5), (1, 0, 6), (3, 0, 8), (4, 0, 9)]
  | 0, 8 => [(8, 0, 1), (8, 0, 2), (0, 2, 5), (5, 0, 3), (5, 0, 4), (1, 0, 6), (8, 0, 7), (4, 0, 9)]
  | 0, 9 => [(9, 0, 1), (9, 0, 2), (9, 0, 3), (0, 2, 5), (5, 0, 4), (1, 0, 6), (9, 0, 7), (3, 0, 8)]
  | 1, 2 => [(1, 2, 5), (1, 5, 0), (5, 0, 3), (5, 0, 4), (1, 0, 6), (3, 0, 8), (8, 0, 7), (4, 0, 9)]
  | 1, 3 => [(3, 1, 2), (1, 2, 5), (1, 5, 0), (5, 0, 4), (1, 0, 6), (3, 0, 8), (8, 0, 7), (4, 0, 9)]
  | 1, 4 => [(4, 1, 2), (4, 1, 3), (1, 2, 5), (1, 5, 0), (1, 0, 6), (3, 0, 8), (8, 0, 7), (4, 0, 9)]
  | 1, 5 => [(1, 5, 0), (5, 0, 2), (5, 0, 3), (5, 0, 4), (1, 0, 6), (3, 0, 8), (8, 0, 7), (4, 0, 9)]
  | 1, 6 => [(6, 1, 2), (6, 1, 3), (6, 1, 4), (1, 2, 5), (1, 5, 0), (3, 0, 8), (8, 0, 7), (4, 0, 9)]
  | 1, 7 => [(7, 1, 2), (7, 1, 3), (7, 1, 4), (1, 2, 5), (1, 5, 0), (1, 0, 6), (3, 0, 8), (4, 0, 9)]
  | 1, 8 => [(8, 1, 2), (1, 2, 5), (1, 5, 0), (5, 0, 3), (5, 0, 4), (1, 0, 6), (8, 0, 7), (4, 0, 9)]
  | 1, 9 => [(9, 1, 2), (9, 1, 3), (1, 2, 5), (1, 5, 0), (5, 0, 4), (1, 0, 6), (9, 0, 7), (3, 0, 8)]
  | 2, 3 => [(3, 2, 8), (8, 2, 5), (2, 5, 0), (2, 0, 1), (5, 0, 4), (1, 0, 6), (8, 0, 7), (4, 0, 9)]
  | 2, 4 => [(4, 2, 3), (3, 2, 8), (8, 2, 5), (2, 5, 0), (2, 0, 1), (1, 0, 6), (8, 0, 7), (4, 0, 9)]
  | 2, 5 => [(2, 5, 0), (2, 0, 1), (5, 0, 3), (5, 0, 4), (1, 0, 6), (3, 0, 8), (8, 0, 7), (4, 0, 9)]
  | 2, 6 => [(2, 6, 1), (6, 1, 3), (6, 1, 4), (1, 2, 5), (1, 5, 0), (3, 0, 8), (8, 0, 7), (4, 0, 9)]
  | 2, 7 => [(7, 2, 3), (7, 2, 4), (7, 2, 5), (2, 5, 0), (2, 0, 1), (1, 0, 6), (3, 0, 8), (4, 0, 9)]
  | 2, 8 => [(8, 2, 5), (2, 5, 0), (2, 0, 1), (5, 0, 3), (5, 0, 4), (1, 0, 6), (8, 0, 7), (4, 0, 9)]
  | 2, 9 => [(9, 2, 3), (9, 2, 5), (2, 5, 0), (2, 0, 1), (5, 0, 4), (1, 0, 6), (9, 0, 7), (3, 0, 8)]
  | 3, 4 => [(4, 3, 9), (9, 3, 5), (3, 5, 0), (3, 0, 1), (3, 0, 2), (1, 0, 6), (9, 0, 7), (3, 0, 8)]
  | 3, 5 => [(3, 5, 0), (3, 0, 1), (3, 0, 2), (5, 0, 4), (1, 0, 6), (3, 0, 8), (8, 0, 7), (4, 0, 9)]
  | 3, 6 => [(3, 6, 1), (3, 1, 2), (6, 1, 4), (1, 2, 5), (1, 5, 0), (3, 0, 8), (8, 0, 7), (4, 0, 9)]
  | 3, 7 => [(7, 3, 4), (7, 3, 5), (3, 5, 0), (3, 0, 1), (3, 0, 2), (1, 0, 6), (3, 0, 8), (4, 0, 9)]
  | 3, 8 => [(8, 3, 5), (3, 5, 0), (3, 0, 1), (3, 0, 2), (5, 0, 4), (1, 0, 6), (8, 0, 7), (4, 0, 9)]
  | 3, 9 => [(9, 3, 5), (3, 5, 0), (3, 0, 1), (3, 0, 2), (5, 0, 4), (1, 0, 6), (9, 0, 7), (3, 0, 8)]
  | 4, 5 => [(4, 5, 0), (4, 0, 1), (4, 0, 2), (4, 0, 3), (1, 0, 6), (3, 0, 8), (8, 0, 7), (4, 0, 9)]
  | 4, 6 => [(4, 6, 1), (4, 1, 2), (4, 1, 3), (1, 2, 5), (1, 5, 0), (3, 0, 8), (8, 0, 7), (4, 0, 9)]
  | 4, 7 => [(7, 4, 5), (4, 5, 0), (4, 0, 1), (4, 0, 2), (4, 0, 3), (1, 0, 6), (3, 0, 8), (4, 0, 9)]
  | 4, 8 => [(4, 8, 3), (8, 3, 5), (3, 5, 0), (3, 0, 1), (3, 0, 2), (1, 0, 6), (8, 0, 7), (4, 0, 9)]
  | 4, 9 => [(9, 4, 5), (4, 5, 0), (4, 0, 1), (4, 0, 2), (4, 0, 3), (1, 0, 6), (9, 0, 7), (3, 0, 8)]
  | 5, 6 => [(6, 5, 0), (5, 0, 2), (2, 0, 1), (5, 0, 3), (5, 0, 4), (3, 0, 8), (8, 0, 7), (4, 0, 9)]
  | 5, 7 => [(7, 5, 0), (7, 0, 1), (5, 0, 2), (5, 0, 3), (5, 0, 4), (1, 0, 6), (3, 0, 8), (4, 0, 9)]
  | 5, 8 => [(8, 5, 0), (8, 0, 1), (5, 0, 2), (5, 0, 3), (5, 0, 4), (1, 0, 6), (8, 0, 7), (4, 0, 9)]
  | 5, 9 => [(9, 5, 0), (9, 0, 1), (5, 0, 2), (5, 0, 3), (5, 0, 4), (1, 0, 6), (9, 0, 7), (3, 0, 8)]
  | 6, 7 => [(7, 6, 1), (6, 1, 2), (6, 1, 3), (6, 1, 4), (1, 2, 5), (1, 5, 0), (3, 0, 8), (4, 0, 9)]
  | 6, 8 => [(8, 6, 1), (6, 1, 2), (6, 1, 3), (6, 1, 4), (1, 2, 5), (1, 5, 0), (8, 0, 7), (4, 0, 9)]
  | 6, 9 => [(9, 6, 1), (6, 1, 2), (6, 1, 3), (6, 1, 4), (1, 2, 5), (1, 5, 0), (9, 0, 7), (3, 0, 8)]
  | 7, 8 => [(7, 8, 3), (7, 3, 4), (7, 3, 5), (3, 5, 0), (3, 0, 1), (3, 0, 2), (1, 0, 6), (4, 0, 9)]
  | 7, 9 => [(7, 9, 4), (7, 4, 5), (4, 5, 0), (4, 0, 1), (4, 0, 2), (4, 0, 3), (1, 0, 6), (3, 0, 8)]
  | 8, 9 => [(9, 8, 3), (8, 3, 5), (3, 5, 0), (3, 0, 1), (3, 0, 2), (5, 0, 4), (1, 0, 6), (8, 0, 7)]
  | _, _ => []

private def checkClosureSteps (m : Mask10) : List (Fin 10 × Fin 10 × Fin 10) → Bool
  | [] => m == Mask10.full
  | (u, v, x) :: rest =>
    m.mem u && m.mem v && t10Adj x u && t10Adj v x && checkClosureSteps (m.set x) rest

private lemma t10PrimeWit_valid :
    ∀ a b : Fin 10, a < b →
      checkClosureSteps ((Mask10.empty.set a).set b) (t10PrimeWit a b) = true := by
  decide +kernel

private lemma checkClosureSteps_sound (S : Finset (Fin 10)) (hInt : IsInterval T10 S)
    (steps : List (Fin 10 × Fin 10 × Fin 10)) (m : Mask10)
    (hsub : ∀ v : Fin 10, m.mem v = true → v ∈ S)
    (hchk : checkClosureSteps m steps = true) :
    ∀ v : Fin 10, v ∈ S := by
  induction steps generalizing m with
  | nil =>
    simp only [checkClosureSteps, beq_iff_eq] at hchk
    subst hchk
    intro v
    apply hsub v
    fin_cases v <;> rfl
  | cons step rest ih =>
    rcases step with ⟨u, v, x⟩
    simp only [checkClosureSteps, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨⟨hu, hv⟩, hxu⟩, hvx⟩, hrest⟩
    have hxS : x ∈ S := by
      by_contra hxnot
      rcases hInt x hxnot with hbeat | hlose
      · exact T10.asymm v x hvx (hbeat v (hsub v hv))
      · exact T10.asymm x u hxu (hlose u (hsub u hu))
    apply ih (m.set x)
    · intro w hw
      rw [Mask10.mem_set] at hw
      simp only [Bool.or_eq_true, beq_iff_eq] at hw
      rcases hw with rfl | hmw
      · exact hxS
      · exact hsub w hmw
    · exact hrest

/-- Unconditional pure-kernel proof that `T10` is prime (has no nontrivial interval). -/
theorem T10_isPrime : IsPrime T10 := by
  intro S hInt
  by_cases hle : S.card ≤ 1
  · exact Or.inl hle
  · right
    have hgt : 1 < S.card := by omega
    obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.1 hgt
    have hall : ∀ v : Fin 10, v ∈ S := by
      rcases lt_or_gt_of_ne hne with hab | hba
      · refine checkClosureSteps_sound S hInt (t10PrimeWit a b)
          ((Mask10.empty.set a).set b) ?_ (t10PrimeWit_valid a b hab)
        intro v hv
        rw [Mask10.mem_set, Mask10.mem_set] at hv
        simp only [Bool.or_eq_true, beq_iff_eq] at hv
        rcases hv with rfl | rfl | hemp
        · exact hb
        · exact ha
        · exfalso; fin_cases v <;> simp [Mask10.empty, Mask10.mem] at hemp
      · refine checkClosureSteps_sound S hInt (t10PrimeWit b a)
          ((Mask10.empty.set b).set a) ?_ (t10PrimeWit_valid b a hba)
        intro v hv
        rw [Mask10.mem_set, Mask10.mem_set] at hv
        simp only [Bool.or_eq_true, beq_iff_eq] at hv
        rcases hv with rfl | rfl | hemp
        · exact ha
        · exact hb
        · exfalso; fin_cases v <;> simp [Mask10.empty, Mask10.mem] at hemp
    have hEq : S = Finset.univ := Finset.eq_univ_iff_forall.2 hall
    rw [hEq, Finset.card_univ]

/-! ### 4c. Exact minimum feedback arc set `fas(T10) = 6` via verified 1024-entry subset-DP tree -/

/-- Number of backward arcs `(u → v with π v < π u)` of a tournament `T` under a linear vertex
ordering `π : V ≃ Fin |V|`. -/
def backArcCount {V : Type*} [Fintype V] (T : Tournament V) [DecidableRel T.edge]
    (π : V ≃ Fin (Fintype.card V)) : ℕ :=
  (Finset.univ.filter (fun p : V × V => π p.2 < π p.1 ∧ T.edge p.1 p.2)).card

theorem T10_backArcCount_refl : backArcCount T10 (Equiv.refl (Fin 10)) = 6 := by
  decide +kernel

/-- Complete 4-ary lookup tree for fast division-free pure-kernel table evaluation. -/
inductive Tree4 (α : Type*) where
  | leaf (v : α)
  | node (c0 c1 c2 c3 : Tree4 α)

def Tree4.step2 {α : Type*} (t : Tree4 α) (lo hi : Bool) : Tree4 α :=
  match t with
  | .leaf v => .leaf v
  | .node c0 c1 c2 c3 =>
    match lo, hi with
    | false, false => c0
    | true, false => c1
    | false, true => c2
    | true, true => c3

def Tree4.valOf {α : Type*} : Tree4 α → α
  | .leaf v => v
  | .node c0 _ _ _ => c0.valOf

def Tree4.getMask10 {α : Type*} (t : Tree4 α) (m : Mask10) : α :=
  (((((t.step2 m.b0 m.b1).step2 m.b2 m.b3).step2 m.b4 m.b5).step2 m.b6 m.b7).step2 m.b8 m.b9).valOf

/-- Verified 1024-entry subset-DP lower-bound table for `fas(T10)`. -/
def t10FasDPTree : Tree4 ℕ :=
  .node (.node (.node (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (2)))) (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (2))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (2))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (2))))) (.node (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (2)))) (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (2))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (2))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (2))))) (.node (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)) (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)) (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)) (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (2))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (2))) (.node (.leaf (0)) (.leaf (2)) (.leaf (1)) (.leaf (3)))) (.node (.node (.leaf (0)) (.leaf (1)) (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)) (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)) (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)) (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (2))) (.node (.leaf (0)) (.leaf (2)) (.leaf (1)) (.leaf (3))) (.node (.leaf (0)) (.leaf (2)) (.leaf (1)) (.leaf (3))) (.node (.leaf (0)) (.leaf (2)) (.leaf (1)) (.leaf (3))))) (.node (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)) (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)) (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)) (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (2))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (2))) (.node (.leaf (0)) (.leaf (2)) (.leaf (1)) (.leaf (3)))) (.node (.node (.leaf (0)) (.leaf (1)) (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)) (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)) (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)) (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (2))) (.node (.leaf (0)) (.leaf (2)) (.leaf (1)) (.leaf (3))) (.node (.leaf (0)) (.leaf (2)) (.leaf (1)) (.leaf (3))) (.node (.leaf (0)) (.leaf (2)) (.leaf (1)) (.leaf (3)))))) (.node (.node (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (2)))) (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (2)) (.leaf (2)) (.leaf (2))) (.node (.leaf (1)) (.leaf (2)) (.leaf (2)) (.leaf (2))) (.node (.leaf (1)) (.leaf (2)) (.leaf (2)) (.leaf (3))))) (.node (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (2)))) (.node (.node (.leaf (1)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)) (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (2)) (.leaf (2)) (.leaf (2))) (.node (.leaf (1)) (.leaf (2)) (.leaf (2)) (.leaf (3))) (.node (.leaf (1)) (.leaf (2)) (.leaf (2)) (.leaf (3))) (.node (.leaf (1)) (.leaf (2)) (.leaf (2)) (.leaf (3))))) (.node (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)) (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)) (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)) (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (2))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (2))) (.node (.leaf (0)) (.leaf (2)) (.leaf (1)) (.leaf (3)))) (.node (.node (.leaf (1)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (2)) (.leaf (1)) (.leaf (2))) (.node (.leaf (1)) (.leaf (2)) (.leaf (1)) (.leaf (2))) (.node (.leaf (1)) (.leaf (2)) (.leaf (1)) (.leaf (2)))) (.node (.node (.leaf (1)) (.leaf (2)) (.leaf (2)) (.leaf (2))) (.node (.leaf (1)) (.leaf (3)) (.leaf (2)) (.leaf (4))) (.node (.leaf (1)) (.leaf (3)) (.leaf (2)) (.leaf (4))) (.node (.leaf (1)) (.leaf (3)) (.leaf (2)) (.leaf (4))))) (.node (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)) (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)) (.leaf (0)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)) (.leaf (0)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (2))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (2))) (.node (.leaf (0)) (.leaf (2)) (.leaf (1)) (.leaf (3)))) (.node (.node (.leaf (1)) (.leaf (2)) (.leaf (1)) (.leaf (2))) (.node (.leaf (1)) (.leaf (2)) (.leaf (1)) (.leaf (2))) (.node (.leaf (1)) (.leaf (2)) (.leaf (1)) (.leaf (2))) (.node (.leaf (1)) (.leaf (2)) (.leaf (1)) (.leaf (2)))) (.node (.node (.leaf (1)) (.leaf (2)) (.leaf (2)) (.leaf (3))) (.node (.leaf (1)) (.leaf (3)) (.leaf (2)) (.leaf (4))) (.node (.leaf (1)) (.leaf (3)) (.leaf (2)) (.leaf (4))) (.node (.leaf (1)) (.leaf (3)) (.leaf (2)) (.leaf (4)))))) (.node (.node (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (2)) (.leaf (2)) (.leaf (2)))) (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (2)) (.leaf (2)) (.leaf (2))) (.node (.leaf (1)) (.leaf (2)) (.leaf (2)) (.leaf (2))) (.node (.leaf (1)) (.leaf (2)) (.leaf (2)) (.leaf (3))))) (.node (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1)) (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (2)) (.leaf (2)) (.leaf (2))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (2)) (.leaf (2)) (.leaf (3)))) (.node (.node (.leaf (1)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (1)) (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (1)) (.leaf (2)) (.leaf (2)) (.leaf (2))) (.node (.leaf (2)) (.leaf (3)) (.leaf (3)) (.leaf (3))) (.node (.leaf (1)) (.leaf (2)) (.leaf (2)) (.leaf (3))) (.node (.leaf (2)) (.leaf (3)) (.leaf (3)) (.leaf (4))))) (.node (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)) (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (2)) (.leaf (1)) (.leaf (2)))) (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (2)) (.leaf (2)) (.leaf (2))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (2))) (.node (.leaf (1)) (.leaf (3)) (.leaf (2)) (.leaf (4)))) (.node (.node (.leaf (1)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (2)) (.leaf (1)) (.leaf (2))) (.node (.leaf (1)) (.leaf (2)) (.leaf (1)) (.leaf (2))) (.node (.leaf (1)) (.leaf (2)) (.leaf (1)) (.leaf (2)))) (.node (.node (.leaf (1)) (.leaf (2)) (.leaf (2)) (.leaf (2))) (.node (.leaf (2)) (.leaf (4)) (.leaf (3)) (.leaf (4))) (.node (.leaf (1)) (.leaf (3)) (.leaf (2)) (.leaf (4))) (.node (.leaf (2)) (.leaf (4)) (.leaf (3)) (.leaf (5))))) (.node (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (2)) (.leaf (1)) (.leaf (2))) (.node (.leaf (0)) (.leaf (1)) (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (2)) (.leaf (1)) (.leaf (2)))) (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (2)) (.leaf (2)) (.leaf (3))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (2))) (.node (.leaf (1)) (.leaf (3)) (.leaf (2)) (.leaf (4)))) (.node (.node (.leaf (1)) (.leaf (2)) (.leaf (1)) (.leaf (2))) (.node (.leaf (2)) (.leaf (3)) (.leaf (2)) (.leaf (3))) (.node (.leaf (1)) (.leaf (2)) (.leaf (1)) (.leaf (2))) (.node (.leaf (2)) (.leaf (3)) (.leaf (2)) (.leaf (3)))) (.node (.node (.leaf (1)) (.leaf (2)) (.leaf (2)) (.leaf (3))) (.node (.leaf (2)) (.leaf (4)) (.leaf (3)) (.leaf (5))) (.node (.leaf (1)) (.leaf (3)) (.leaf (2)) (.leaf (4))) (.node (.leaf (2)) (.leaf (4)) (.leaf (3)) (.leaf (5)))))) (.node (.node (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (2)) (.leaf (2)) (.leaf (2)))) (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (1)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (2)) (.leaf (2)) (.leaf (2)) (.leaf (2))) (.node (.leaf (1)) (.leaf (2)) (.leaf (2)) (.leaf (2))) (.node (.leaf (2)) (.leaf (3)) (.leaf (3)) (.leaf (3))))) (.node (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1)) (.leaf (1)) (.leaf (1)))) (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (2)) (.leaf (2)) (.leaf (2))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (1)) (.leaf (2)) (.leaf (2)) (.leaf (3)))) (.node (.node (.leaf (1)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (2)) (.leaf (2)) (.leaf (2)) (.leaf (2))) (.node (.leaf (1)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (2)) (.leaf (2)) (.leaf (2)) (.leaf (2)))) (.node (.node (.leaf (2)) (.leaf (2)) (.leaf (2)) (.leaf (2))) (.node (.leaf (3)) (.leaf (4)) (.leaf (4)) (.leaf (4))) (.node (.leaf (2)) (.leaf (3)) (.leaf (3)) (.leaf (3))) (.node (.leaf (3)) (.leaf (4)) (.leaf (4)) (.leaf (5))))) (.node (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (0)) (.leaf (1)) (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (2)) (.leaf (1)) (.leaf (2)))) (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (2)) (.leaf (2)) (.leaf (2))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (2))) (.node (.leaf (1)) (.leaf (3)) (.leaf (2)) (.leaf (4)))) (.node (.node (.leaf (1)) (.leaf (1)) (.leaf (1)) (.leaf (1))) (.node (.leaf (2)) (.leaf (2)) (.leaf (2)) (.leaf (2))) (.node (.leaf (1)) (.leaf (2)) (.leaf (1)) (.leaf (2))) (.node (.leaf (2)) (.leaf (3)) (.leaf (2)) (.leaf (3)))) (.node (.node (.leaf (2)) (.leaf (2)) (.leaf (2)) (.leaf (2))) (.node (.leaf (3)) (.leaf (4)) (.leaf (4)) (.leaf (4))) (.node (.leaf (2)) (.leaf (3)) (.leaf (3)) (.leaf (4))) (.node (.leaf (3)) (.leaf (5)) (.leaf (4)) (.leaf (6))))) (.node (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (2)) (.leaf (1)) (.leaf (2))) (.node (.leaf (0)) (.leaf (1)) (.leaf (0)) (.leaf (1))) (.node (.leaf (1)) (.leaf (2)) (.leaf (1)) (.leaf (2)))) (.node (.node (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (1)) (.leaf (2)) (.leaf (2)) (.leaf (3))) (.node (.leaf (0)) (.leaf (1)) (.leaf (1)) (.leaf (2))) (.node (.leaf (1)) (.leaf (3)) (.leaf (2)) (.leaf (4)))) (.node (.node (.leaf (2)) (.leaf (2)) (.leaf (2)) (.leaf (2))) (.node (.leaf (3)) (.leaf (4)) (.leaf (3)) (.leaf (4))) (.node (.leaf (2)) (.leaf (3)) (.leaf (2)) (.leaf (3))) (.node (.leaf (3)) (.leaf (4)) (.leaf (3)) (.leaf (4)))) (.node (.node (.leaf (2)) (.leaf (3)) (.leaf (3)) (.leaf (3))) (.node (.leaf (3)) (.leaf (5)) (.leaf (4)) (.leaf (6))) (.node (.leaf (2)) (.leaf (4)) (.leaf (3)) (.leaf (5))) (.node (.leaf (3)) (.leaf (5)) (.leaf (4)) (.leaf (6))))))

def t10FasDP (m : Mask10) : ℕ :=
  t10FasDPTree.getMask10 m

/-- Number of vertices `u ∈ m` beaten by `v` in `T10` (new backward arcs when placing `v` after `m`). -/
def t10InBackCount (m : Mask10) (v : Fin 10) : ℕ :=
  (if m.b0 && t10Adj v 0 then 1 else 0) +
  (if m.b1 && t10Adj v 1 then 1 else 0) +
  (if m.b2 && t10Adj v 2 then 1 else 0) +
  (if m.b3 && t10Adj v 3 then 1 else 0) +
  (if m.b4 && t10Adj v 4 then 1 else 0) +
  (if m.b5 && t10Adj v 5 then 1 else 0) +
  (if m.b6 && t10Adj v 6 then 1 else 0) +
  (if m.b7 && t10Adj v 7 then 1 else 0) +
  (if m.b8 && t10Adj v 8 then 1 else 0) +
  (if m.b9 && t10Adj v 9 then 1 else 0)

private def allBool (f : Bool → Bool) : Bool :=
  f false && f true

private def allMask10 (f : Mask10 → Bool) : Bool :=
  allBool fun b0 => allBool fun b1 => allBool fun b2 => allBool fun b3 => allBool fun b4 =>
  allBool fun b5 => allBool fun b6 => allBool fun b7 => allBool fun b8 => allBool fun b9 =>
    f ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩

private def allFin10 (g : Fin 10 → Bool) : Bool :=
  g 0 && g 1 && g 2 && g 3 && g 4 && g 5 && g 6 && g 7 && g 8 && g 9

private lemma allBool_eq_true {f : Bool → Bool} (h : allBool f = true) (b : Bool) : f b = true := by
  simp only [allBool, Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

private lemma allMask10_eq_true {f : Mask10 → Bool} (h : allMask10 f = true) (m : Mask10) :
    f m = true := by
  rcases m with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩
  exact allBool_eq_true (allBool_eq_true (allBool_eq_true (allBool_eq_true (allBool_eq_true
    (allBool_eq_true (allBool_eq_true (allBool_eq_true (allBool_eq_true
    (allBool_eq_true h b0) b1) b2) b3) b4) b5) b6) b7) b8) b9

private lemma allFin10_eq_true {g : Fin 10 → Bool} (h : allFin10 g = true) (v : Fin 10) :
    g v = true := by
  simp only [allFin10, Bool.and_eq_true] at h
  fin_cases v <;> simp [h]

private lemma t10FasDP_empty : t10FasDP Mask10.empty = 0 := by
  decide +kernel

private lemma t10FasDP_full : t10FasDP Mask10.full = 6 := by
  decide +kernel

private lemma t10FasDP_step_check :
    allMask10 (fun m =>
      allFin10 fun v =>
        m.mem v || decide (t10FasDP (m.set v) ≤ t10FasDP m + t10InBackCount m v)) = true := by
  decide +kernel

private lemma t10FasDP_step_le (m : Mask10) (v : Fin 10) (hv : m.mem v = false) :
    t10FasDP (m.set v) ≤ t10FasDP m + t10InBackCount m v := by
  have h := allFin10_eq_true (allMask10_eq_true t10FasDP_step_check m) v
  simp only [hv, Bool.false_or, decide_eq_true_eq] at h
  exact h

private def maskOfFinset (S : Finset (Fin 10)) : Mask10 :=
  ⟨decide (0 ∈ S), decide (1 ∈ S), decide (2 ∈ S), decide (3 ∈ S), decide (4 ∈ S),
   decide (5 ∈ S), decide (6 ∈ S), decide (7 ∈ S), decide (8 ∈ S), decide (9 ∈ S)⟩

private lemma maskOfFinset_empty : maskOfFinset (∅ : Finset (Fin 10)) = Mask10.empty := by
  rfl

private lemma maskOfFinset_univ : maskOfFinset (Finset.univ : Finset (Fin 10)) = Mask10.full := by
  rfl

private lemma maskOfFinset_mem (S : Finset (Fin 10)) (v : Fin 10) :
    (maskOfFinset S).mem v = decide (v ∈ S) := by
  fin_cases v <;> rfl

private lemma maskOfFinset_insert (S : Finset (Fin 10)) (w : Fin 10) :
    maskOfFinset (insert w S) = (maskOfFinset S).set w := by
  fin_cases w <;> simp [maskOfFinset, Mask10.set]

private lemma t10InBackCount_maskOfFinset (S : Finset (Fin 10)) (v : Fin 10) :
    t10InBackCount (maskOfFinset S) v = (S.filter (fun u => T10.edge v u)).card := by
  have hsum : (S.filter (fun u => T10.edge v u)).card =
      ∑ u : Fin 10, if u ∈ S ∧ T10.edge v u then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1
    ext u
    simp
  rw [hsum]
  have heq : ∀ i : Fin 10,
      (if (decide (i ∈ S) && t10Adj v i) = true then (1 : ℕ) else 0) =
      (if i ∈ S ∧ T10.edge v i then 1 else 0) := by
    intro i
    by_cases h1 : i ∈ S <;> by_cases h2 : t10Adj v i = true <;>
      simp [h1, h2, T10, Tournament.ofBool]
  dsimp only [t10InBackCount, maskOfFinset]
  rw [heq 0, heq 1, heq 2, heq 3, heq 4, heq 5, heq 6, heq 7, heq 8, heq 9]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.reduceSucc]
  ring

/-- Unconditional pure-kernel lower bound: every vertex ordering of `T10` has at least `6`
backward arcs. -/
theorem T10_fas_lower (π : Fin 10 ≃ Fin 10) : 6 ≤ backArcCount T10 π := by
  let S : ℕ → Finset (Fin 10) := fun k => Finset.univ.filter (fun u => (π u).val < k)
  let B : ℕ → Finset (Fin 10 × Fin 10) := fun k =>
    Finset.univ.filter (fun p => (π p.1).val < k ∧ (π p.2).val < (π p.1).val ∧ T10.edge p.1 p.2)
  have hstep : ∀ (k : ℕ) (hk : k < 10),
      (B (k + 1)).card = (B k).card + ((S k).filter (fun u => T10.edge (π.symm ⟨k, hk⟩) u)).card := by
    intro k hk
    let w : Fin 10 := π.symm ⟨k, hk⟩
    have hπw : (π w).val = k := by simp [w]
    let Bnew : Finset (Fin 10 × Fin 10) :=
      Finset.univ.filter (fun p => (π p.1).val = k ∧ (π p.2).val < k ∧ T10.edge p.1 p.2)
    have hunion : B (k + 1) = B k ∪ Bnew := by
      ext ⟨u, v⟩
      simp only [B, Bnew, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2, h3⟩
        by_cases hlt : (π u).val < k
        · exact Or.inl ⟨hlt, h2, h3⟩
        · have heq : (π u).val = k := by omega
          exact Or.inr ⟨heq, by omega, h3⟩
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · exact ⟨by omega, h2, h3⟩
        · exact ⟨by omega, by omega, h3⟩
    have hdisj : Disjoint (B k) Bnew := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [B, Bnew, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      omega
    have hcard_new : Bnew.card = ((S k).filter (fun u => T10.edge w u)).card := by
      apply Finset.card_bij (fun p _ => p.2)
      · intro ⟨u, v⟩ hp
        simp only [Bnew, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rcases hp with ⟨hu, hv, hed⟩
        have huw : u = w := by
          apply π.injective
          apply Fin.ext
          rw [hu, hπw]
        subst huw
        exact ⟨hv, hed⟩
      · intro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ hv_eq
        simp only [Bnew, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        have hu1 : u₁ = w := π.injective (Fin.ext (hp₁.1.trans hπw.symm))
        have hu2 : u₂ = w := π.injective (Fin.ext (hp₂.1.trans hπw.symm))
        exact Prod.ext (hu1.trans hu2.symm) hv_eq
      · intro v hv
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨(w, v), ?_, rfl⟩
        simp only [Bnew, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hπw, hv.1, hv.2⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_new]
  have hind : ∀ k, k ≤ 10 → t10FasDP (maskOfFinset (S k)) ≤ (B k).card := by
    intro k hk
    induction k with
    | zero =>
      have hS0 : S 0 = ∅ := by
        ext u; simp [S]
      rw [hS0, maskOfFinset_empty, t10FasDP_empty]
      exact Nat.zero_le _
    | succ m ih =>
      have hm : m < 10 := by omega
      let w : Fin 10 := π.symm ⟨m, hm⟩
      have hπw : (π w).val = m := by simp [w]
      have hS_succ : S (m + 1) = insert w (S m) := by
        ext u
        simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hlt
          by_cases hltm : (π u).val < m
          · exact Or.inr hltm
          · left
            apply π.injective
            apply Fin.ext
            rw [hπw]
            omega
        · rintro (rfl | hltm)
          · rw [hπw]; omega
          · omega
      have hw_not : w ∉ S m := by
        simp [S, hπw]
      have hmem_false : (maskOfFinset (S m)).mem w = false := by
        rw [maskOfFinset_mem]
        simp [hw_not]
      rw [hS_succ, maskOfFinset_insert, hstep m hm]
      have hdp := t10FasDP_step_le (maskOfFinset (S m)) w hmem_false
      rw [t10InBackCount_maskOfFinset] at hdp
      have hih := ih (by omega)
      exact le_trans hdp (Nat.add_le_add_right hih _)
  have h10 := hind 10 (le_refl 10)
  have hS10 : S 10 = Finset.univ := by
    ext u; simp [S]
  have hB10 : (B 10).card = backArcCount T10 π := by
    unfold backArcCount
    congr 1
    ext ⟨u, v⟩
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, (π u).isLt, Fin.lt_def]
    rfl
  rw [hS10, maskOfFinset_univ, t10FasDP_full, hB10] at h10
  exact h10

/-- Exact minimum feedback arc set of `T10` is `6`. -/
theorem T10_minFas_eq_six :
    IsLeast {m : ℕ | ∃ π : Fin 10 ≃ Fin 10, backArcCount T10 π = m} 6 := by
  refine ⟨⟨Equiv.refl (Fin 10), T10_backArcCount_refl⟩, ?_⟩
  rintro m ⟨π, rfl⟩
  exact T10_fas_lower π

end InversionCriticalM3
