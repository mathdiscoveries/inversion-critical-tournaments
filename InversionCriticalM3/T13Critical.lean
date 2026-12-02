/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import InversionCriticalM3.R22JoinLowerBound

import Mathlib.Tactic

/-!
# `T13`: Unconditional Pure-Kernel Refutation of `R22-2-2` and `3 * k + 1 ≤ m_k` for All `k ≥ 4`

100% unconditional pure-kernel formalization of the non-overfull 13-vertex 4-inversion-critical
tournament `T13` (`docs/shadow/round22/R22-2/falsify/crit13.txt` line 1, `ERRATA.md`, `review/review.md`):

1. **`T13 : Tournament (Fin 13)`:**
   - Exact adjacency matching `crit13.txt` line 1 (`T13_hex_masks`: exact hex out-set masks
     `1fde, 1f9c, 13f8, 16f0, 14e0, 17c3, 1782, 1f00, 218, 10, 1b04, 137c, 300`).
   - Induced subtournament on `0..9` is isomorphic to `T10` (`T13_sub_T10_iso`).
2. **Exact Inversion Number & Rank (`invNum T13 = 4`, `tmr T13 = 4`):**
   - `hasInvLe_T13_four`: explicit 4-set witness `[0xf, 0xf, 3, 3, 3, 5, 5, 5, 0, 0, 5, 3, 0xe]`.
   - `not_hasInvLe_T13_three`: 100% unconditional pure-kernel refutation via `S_3`-canonicalized
     3-cycle-pruned branch-and-bound `Cert13_3` trees checked by `decide +kernel` (ZERO
     `native_decide`, ZERO `set_option`).
   - `tmr_T13 : tmr T13 = 4` (from `not_hasInvLe_T13_three` and alternating rank parity).
3. **4-Inversion-Criticality & Exact Deletions (`∀ v, invNum (T13.delete v) = 3`):**
   - `hasInvLe_T13_delete_three`: 13 explicit `Lab3` deletion witnesses checked by `decide +kernel`.
   - `not_hasInvLe_T13_delete_two`: `T10` embedding for `v ∈ {10, 11, 12}` and 3 compact
     `Cert13_2` refutation trees covering `v ∈ {0..9}`.
   - Concludes `IsInvCritical 4 T13`, `IsBound 3 T13`, **`13 ≤ maxInvCriticalOrder 4`**, and
     **`13 ≤ maxBoundOrder 3`**.
4. **Refutation of `R22-2-2` (`T13` is NOT Overfull):**
   - `invNum_join_C3_T13 : invNum (join C3 T13) = 5` (via `tmr_add_one_le_tmr_join_left`).
   - `not_isOverfull_T13 : ¬ IsOverfull T13` and `refute_R22_2_2`.
5. **All-`k ≥ 4` Lower Bound `3 * k + 1 ≤ maxInvCriticalOrder k`:**
   - Via `[T13, C_3, ..., C_3]` = `join T13 (dijoinC3 (k - 4))` on `3 * k + 1` vertices:
     `invNum_join_T13_dijoinC3`, `isInvCritical_join_T13_dijoinC3`, and
     **`three_mul_add_one_le_maxInvCriticalOrder`**.
-/

@[expose] public section

namespace InversionCriticalM3

open Finset

/-! ## 1. `Lab3` (Three-Bit GF(2) Labels with `S_3` Symmetry) and `T13` Definition -/

/-- Three-bit GF(2) label for fast division-free kernel reduction (`k = 3`). -/
inductive Lab3 where
  | c0 | c1 | c2 | c3 | c4 | c5 | c6 | c7
  deriving DecidableEq

/-- GF(2) dot product on `Lab3` (bits 0, 1, 2). -/
def Lab3.dot : Lab3 → Lab3 → Bool
  | .c0, _ => false | _, .c0 => false
  | .c1, .c1 => true  | .c1, .c2 => false | .c1, .c3 => true  | .c1, .c4 => false | .c1, .c5 => true  | .c1, .c6 => false | .c1, .c7 => true
  | .c2, .c1 => false | .c2, .c2 => true  | .c2, .c3 => true  | .c2, .c4 => false | .c2, .c5 => false | .c2, .c6 => true  | .c2, .c7 => true
  | .c3, .c1 => true  | .c3, .c2 => true  | .c3, .c3 => false | .c3, .c4 => false | .c3, .c5 => true  | .c3, .c6 => true  | .c3, .c7 => false
  | .c4, .c1 => false | .c4, .c2 => false | .c4, .c3 => false | .c4, .c4 => true  | .c4, .c5 => true  | .c4, .c6 => true  | .c4, .c7 => true
  | .c5, .c1 => true  | .c5, .c2 => false | .c5, .c3 => true  | .c5, .c4 => true  | .c5, .c5 => false | .c5, .c6 => true  | .c5, .c7 => false
  | .c6, .c1 => false | .c6, .c2 => true  | .c6, .c3 => true  | .c6, .c4 => true  | .c6, .c5 => true  | .c6, .c6 => false | .c6, .c7 => false
  | .c7, .c1 => true  | .c7, .c2 => true  | .c7, .c3 => false | .c7, .c4 => true  | .c7, .c5 => false | .c7, .c6 => false | .c7, .c7 => true

/-- Conversion from `Lab3` to `Vec 3 = Fin 3 → Bool`. -/
def Lab3.toVec : Lab3 → Vec 3
  | .c0 => fun _ => false
  | .c1 => fun i => i.val == 0
  | .c2 => fun i => i.val == 1
  | .c3 => fun i => i.val == 0 || i.val == 1
  | .c4 => fun i => i.val == 2
  | .c5 => fun i => i.val == 0 || i.val == 2
  | .c6 => fun i => i.val == 1 || i.val == 2
  | .c7 => fun _ => true

/-- Conversion from `Vec 3` to `Lab3`. -/
def Lab3.ofVec (v : Vec 3) : Lab3 :=
  match v 0, v 1, v 2 with
  | false, false, false => .c0
  | true,  false, false => .c1
  | false, true,  false => .c2
  | true,  true,  false => .c3
  | false, false, true  => .c4
  | true,  false, true  => .c5
  | false, true,  true  => .c6
  | true,  true,  true  => .c7

theorem Lab3.dot_eq_gf2Dot (a b : Lab3) : a.dot b = gf2Dot a.toVec b.toVec := by
  cases a <;> cases b <;> rfl

theorem Lab3.toVec_ofVec (v : Vec 3) : (Lab3.ofVec v).toVec = v := by
  funext i
  fin_cases i <;>
    cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
      simp [Lab3.ofVec, Lab3.toVec, h0, h1, h2]

theorem Lab3.dot_ofVec (u v : Vec 3) : (Lab3.ofVec u).dot (Lab3.ofVec v) = gf2Dot u v := by
  rw [Lab3.dot_eq_gf2Dot, Lab3.toVec_ofVec, Lab3.toVec_ofVec]

/-- Coordinate swap `(0 ↔ 1)` on `Lab3` (preserves `Lab3.dot`). -/
def Lab3.swap01 : Lab3 → Lab3
  | .c0 => .c0 | .c1 => .c2 | .c2 => .c1 | .c3 => .c3
  | .c4 => .c4 | .c5 => .c6 | .c6 => .c5 | .c7 => .c7

/-- Coordinate swap `(1 ↔ 2)` on `Lab3` (preserves `Lab3.dot`). -/
def Lab3.swap12 : Lab3 → Lab3
  | .c0 => .c0 | .c1 => .c1 | .c2 => .c4 | .c3 => .c5
  | .c4 => .c2 | .c5 => .c3 | .c6 => .c6 | .c7 => .c7

theorem Lab3.dot_swap01 (a b : Lab3) : a.swap01.dot b.swap01 = a.dot b := by
  cases a <;> cases b <;> rfl

theorem Lab3.dot_swap12 (a b : Lab3) : a.swap12.dot b.swap12 = a.dot b := by
  cases a <;> cases b <;> rfl

/-- Compact Boolean adjacency predicate of the non-overfull 13-vertex 4-inversion-critical
tournament `T13` (`docs/shadow/round22/R22-2/falsify/crit13.txt` line 1): forward (`i < j`)
except the 18 backward arcs `5→0, 5→1, 6→1, 10→2, 11→2, 8→3, 11→3, 8→4, 9→4, 11→4, 11→5,
11→6, 10→8, 11→8, 12→8, 10→9, 11→9, 12→9`. -/
def t13Adj (u v : Fin 13) : Bool :=
  match u.val with
  | 0  => v.val != 0 && v.val != 5
  | 1  => 1 < v.val && v.val != 5 && v.val != 6
  | 2  => 2 < v.val && v.val != 10 && v.val != 11
  | 3  => 3 < v.val && v.val != 8 && v.val != 11
  | 4  => 4 < v.val && v.val != 8 && v.val != 9 && v.val != 11
  | 5  => (5 < v.val && v.val != 11) || v.val == 0 || v.val == 1
  | 6  => (6 < v.val && v.val != 11) || v.val == 1
  | 7  => 7 < v.val
  | 8  => v.val == 9 || v.val == 3 || v.val == 4
  | 9  => v.val == 4
  | 10 => v.val == 11 || v.val == 12 || v.val == 2 || v.val == 8 || v.val == 9
  | 11 => v.val == 12 || (2 ≤ v.val && v.val ≤ 6) || v.val == 8 || v.val == 9
  | _  => v.val == 8 || v.val == 9

/-- The 13-vertex 4-inversion-critical tournament `T13`. -/
def T13 : Tournament (Fin 13) :=
  Tournament.ofBool t13Adj
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

instance : DecidableRel T13.edge :=
  fun u v => inferInstanceAs (Decidable (t13Adj u v = true))

/-- Exact out-set bitmask of vertex `u` in `T13`. -/
def t13OutMask (u : Fin 13) : ℕ :=
  (List.finRange 13).foldl (fun acc v => if t13Adj u v then acc + 2 ^ v.val else acc) 0

/-- `T13` matches `docs/shadow/round22/R22-2/falsify/crit13.txt` line 1 bit-for-bit. -/
theorem T13_hex_masks :
    (List.finRange 13).map t13OutMask =
      [0x1fde, 0x1f9c, 0x13f8, 0x16f0, 0x14e0, 0x17c3, 0x1782, 0x1f00, 0x218, 0x10, 0x1b04, 0x137c, 0x300] := by
  decide +kernel

/-- Embedding of `Fin 10` (`0..9`) into `Fin 13`. -/
def t13SubT10Emb (i : Fin 10) : Fin 13 := ⟨i.val, by omega⟩

theorem t13SubT10Emb_injective : Function.Injective t13SubT10Emb := by
  intro a b h
  exact Fin.ext (by simpa [t13SubT10Emb] using congrArg Fin.val h)

/-- `T13` restricted to vertices `0..9` is isomorphic to `T10`. -/
theorem T13_sub_T10_iso :
    Nonempty (Iso (T13.comap t13SubT10Emb t13SubT10Emb_injective) T10) := by
  refine ⟨⟨Equiv.refl (Fin 10), ?_⟩⟩
  have h : ∀ u v : Fin 10, t13Adj (t13SubT10Emb u) (t13SubT10Emb v) = t10Adj u v := by
    decide +kernel
  intro u v
  simp [Tournament.comap, T13, T10, Tournament.ofBool, h]

/-! ## 2. Upper Bound: `HasInvLe T13 4` -/

private def t13Wit4Code : Fin 13 → ℕ
  | ⟨0, _⟩  => 0xf | ⟨1, _⟩  => 0xf | ⟨2, _⟩  => 3 | ⟨3, _⟩  => 3 | ⟨4, _⟩  => 3
  | ⟨5, _⟩  => 5   | ⟨6, _⟩  => 5   | ⟨7, _⟩  => 5 | ⟨8, _⟩  => 0 | ⟨9, _⟩  => 0
  | ⟨10, _⟩ => 5   | ⟨11, _⟩ => 3   | ⟨12, _⟩ => 0xe

private def t13Wit4 (u : Fin 13) : Vec 4 :=
  fun i => ((t13Wit4Code u / 2 ^ i.val) % 2 == 1)

private def t13Flip4 (u v : Fin 13) : Bool :=
  if gf2Dot (t13Wit4 u) (t13Wit4 v) then t13Adj v u else t13Adj u v

private lemma t13Wit4_no3Cycle :
    ∀ u v w : Fin 13, !(t13Flip4 u v && t13Flip4 v w && t13Flip4 w u) = true := by
  decide +kernel

theorem hasInvLe_T13_four : HasInvLe T13 4 := by
  rw [hasInvLe_iff_labels_no3Cycle]
  refine ⟨t13Wit4, ?_⟩
  intro u v w ⟨h1, h2, h3⟩
  have hcheck := t13Wit4_no3Cycle u v w
  have hf : ∀ a b : Fin 13, (invertByLabels T13 t13Wit4).edge a b ↔ t13Flip4 a b = true := by
    intro a b
    simp only [invertByLabels, T13, Tournament.ofBool, t13Flip4]
    cases gf2Dot (t13Wit4 a) (t13Wit4 b) <;> simp
  rw [hf] at h1 h2 h3
  simp [h1, h2, h3] at hcheck

/-! ## 3. 100% Unconditional Pure-Kernel Lower Bound `¬ HasInvLe T13 3` & `tmr T13 = 4` -/

/-- Flat partial assignment of `Lab3` labels to the `13` vertices of `T13`. -/
structure Assign13_3 where
  a0 : Option Lab3
  a1 : Option Lab3
  a2 : Option Lab3
  a3 : Option Lab3
  a4 : Option Lab3
  a5 : Option Lab3
  a6 : Option Lab3
  a7 : Option Lab3
  a8 : Option Lab3
  a9 : Option Lab3
  a10 : Option Lab3
  a11 : Option Lab3
  a12 : Option Lab3

def Assign13_3.empty : Assign13_3 :=
  ⟨none, none, none, none, none, none, none, none, none, none, none, none, none⟩

def Assign13_3.get (st : Assign13_3) (v : Fin 13) : Option Lab3 :=
  match v.val with
  | 0 => st.a0 | 1 => st.a1 | 2 => st.a2 | 3 => st.a3 | 4 => st.a4
  | 5 => st.a5 | 6 => st.a6 | 7 => st.a7 | 8 => st.a8 | 9 => st.a9
  | 10 => st.a10 | 11 => st.a11 | _ => st.a12

def Assign13_3.set (st : Assign13_3) (v : Fin 13) (c : Lab3) : Assign13_3 :=
  match v.val with
  | 0 => { st with a0 := some c }   | 1 => { st with a1 := some c }
  | 2 => { st with a2 := some c }   | 3 => { st with a3 := some c }
  | 4 => { st with a4 := some c }   | 5 => { st with a5 := some c }
  | 6 => { st with a6 := some c }   | 7 => { st with a7 := some c }
  | 8 => { st with a8 := some c }   | 9 => { st with a9 := some c }
  | 10 => { st with a10 := some c } | 11 => { st with a11 := some c }
  | _ => { st with a12 := some c }

private lemma Assign13_3.get_set (st : Assign13_3) (v i : Fin 13) (c : Lab3) :
    (st.set v c).get i = if i = v then some c else st.get i := by
  fin_cases v <;> fin_cases i <;> simp [Assign13_3.set, Assign13_3.get]

/-- Refutation tree certificate for `T13` at `k = 3`. -/
inductive Cert13_3 where
  | l (u v w : Fin 13)
  | b (v : Fin 13) (c0 c1 c2 c3 c4 c5 c6 c7 : Cert13_3)

def t13FlipEdge3 (u v : Fin 13) (lu lv : Lab3) : Bool :=
  if lu.dot lv then t13Adj v u else t13Adj u v

def Cert13_3.check (st : Assign13_3) : Cert13_3 → Bool
  | .l u v w =>
    match st.get u, st.get v, st.get w with
    | some lu, some lv, some lw =>
      t13FlipEdge3 u v lu lv && t13FlipEdge3 v w lv lw && t13FlipEdge3 w u lw lu
    | _, _, _ => false
  | .b v c0 c1 c2 c3 c4 c5 c6 c7 =>
    c0.check (st.set v .c0) && c1.check (st.set v .c1) &&
    c2.check (st.set v .c2) && c3.check (st.set v .c3) &&
    c4.check (st.set v .c4) && c5.check (st.set v .c5) &&
    c6.check (st.set v .c6) && c7.check (st.set v .c7)

/-- Soundness of `Cert13_3.check`: any valid refutation tree rules out all compatible acyclic
`Lab3` labellings of `T13`. -/
theorem Cert13_3.sound (t : Cert13_3) (st : Assign13_3) (y : Fin 13 → Lab3)
    (hmatch : ∀ i c, st.get i = some c → y i = c)
    (hcheck : t.check st = true) :
    ¬ HasNo3Cycle (invertByLabels T13 (fun u => (y u).toVec)) := by
  induction t generalizing st with
  | l u v w =>
    simp only [Cert13_3.check] at hcheck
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
          have hedge : ∀ a b : Fin 13, t13FlipEdge3 a b (y a) (y b) = true →
              (invertByLabels T13 (fun x => (y x).toVec)).edge a b := by
            intro a b hab
            simp only [invertByLabels, T13, Tournament.ofBool, ← Lab3.dot_eq_gf2Dot]
            simpa [t13FlipEdge3] using hab
          rw [← hyu, ← hyv] at h1
          rw [← hyv, ← hyw] at h2
          rw [← hyw, ← hyu] at h3
          exact hno u v w ⟨hedge u v h1, hedge v w h2, hedge w u h3⟩
  | b v c0 c1 c2 c3 c4 c5 c6 c7 ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    simp only [Cert13_3.check, Bool.and_eq_true] at hcheck
    rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    have hstep : ∀ (c : Lab3), y v = c → ∀ i d, (st.set v c).get i = some d → y i = d := by
      intro c hyc i d hget
      rw [Assign13_3.get_set] at hget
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
    · exact ih4 (st.set v .c4) (hstep .c4 hv) h4
    · exact ih5 (st.set v .c5) (hstep .c5 hv) h5
    · exact ih6 (st.set v .c6) (hstep .c6 hv) h6
    · exact ih7 (st.set v .c7) (hstep .c7 hv) h7

private def t13Cert3_0_0 : Cert13_3 :=
  .b 4 (.l 4 12 9) (.l 4 12 9) (.l 4 12 9) (.l 4 12 9) (.l 4 12 9) (.l 4 12 9) (.l 4 12 9) (.l 4 12 9)

private lemma t13Cert3_0_0_valid :
    t13Cert3_0_0.check ((Assign13_3.empty.set 12 .c0).set 9 .c0) = true := by
  decide +kernel

private def t13Cert3_0_1 : Cert13_3 :=
  .b 0 (.b 1 (.b 2 (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 0 2) (.l 5 12 9) (.l 5 0 2) (.l 5 12 9) (.l 5 0 2) (.l 5 12 9)) (.l 2 12 9) (.b 5 (.l 5 0 2) (.l 5 12 9) (.b 6 (.l 6 1 2) (.l 6 12 9) (.l 6 5 0) (.l 6 12 9) (.l 6 1 2) (.l 6 12 9) (.l 6 5 0) (.l 6 12 9)) (.l 5 12 9) (.l 5 0 2) (.l 5 12 9) (.b 6 (.l 6 1 2) (.l 6 12 9) (.l 6 5 0) (.l 6 12 9) (.l 6 1 2) (.l 6 12 9) (.b 3 (.l 3 5 0) (.l 3 12 9) (.b 8 (.l 8 3 12) (.l 8 3 12) (.l 8 2 12) (.l 8 2 12) (.l 8 5 12) (.l 8 5 12) (.l 8 2 12) (.l 8 2 12)) (.l 3 12 9) (.b 8 (.l 8 3 12) (.l 8 3 12) (.l 8 2 12) (.l 8 2 12) (.l 8 5 12) (.l 8 5 12) (.l 8 2 12) (.l 8 2 12)) (.l 3 12 9) (.l 3 5 0) (.l 3 12 9)) (.l 6 12 9)) (.l 5 12 9)) (.l 2 12 9) (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 0 2) (.l 5 12 9) (.b 6 (.l 6 1 2) (.l 6 12 9) (.l 6 1 2) (.l 6 12 9) (.l 6 5 0) (.l 6 12 9) (.l 6 5 0) (.l 6 12 9)) (.l 5 12 9) (.b 6 (.l 6 1 2) (.l 6 12 9) (.l 6 1 2) (.l 6 12 9) (.l 6 5 0) (.l 6 12 9) (.b 3 (.l 3 5 0) (.l 3 12 9) (.b 8 (.l 8 3 12) (.l 8 3 12) (.l 8 5 12) (.l 8 5 12) (.l 8 2 12) (.l 8 2 12) (.l 8 2 12) (.l 8 2 12)) (.l 3 12 9) (.b 8 (.l 8 3 12) (.l 8 3 12) (.l 8 5 12) (.l 8 5 12) (.l 8 2 12) (.l 8 2 12) (.l 8 2 12) (.l 8 2 12)) (.l 3 12 9) (.l 3 5 0) (.l 3 12 9)) (.l 6 12 9)) (.l 5 12 9)) (.l 2 12 9) (.b 5 (.l 5 0 2) (.l 5 12 9) (.b 6 (.l 6 1 2) (.l 6 12 9) (.l 6 5 0) (.l 6 12 9) (.b 3 (.l 3 5 0) (.l 3 12 9) (.l 3 6 1) (.l 3 12 9) (.l 3 5 0) (.l 3 12 9) (.b 8 (.l 8 3 12) (.l 8 3 12) (.l 8 2 12) (.l 8 2 12) (.l 8 2 12) (.l 8 2 12) (.l 8 5 12) (.l 8 5 12)) (.l 3 12 9)) (.l 6 12 9) (.l 6 1 2) (.l 6 12 9)) (.l 5 12 9) (.b 6 (.l 6 1 2) (.l 6 12 9) (.b 3 (.l 3 5 0) (.l 3 12 9) (.l 3 5 0) (.l 3 12 9) (.l 3 6 1) (.l 3 12 9) (.b 8 (.l 8 3 12) (.l 8 3 12) (.l 8 2 12) (.l 8 2 12) (.l 8 2 12) (.l 8 2 12) (.l 8 5 12) (.l 8 5 12)) (.l 3 12 9)) (.l 6 12 9) (.l 6 5 0) (.l 6 12 9) (.l 6 1 2) (.l 6 12 9)) (.l 5 12 9) (.l 5 0 2) (.l 5 12 9)) (.l 2 12 9)) (.l 1 12 9) (.b 5 (.b 2 (.l 2 5 0) (.l 2 12 9) (.l 2 5 0) (.l 2 12 9) (.l 2 5 0) (.l 2 12 9) (.l 2 5 0) (.l 2 12 9)) (.l 5 12 9) (.l 5 0 1) (.l 5 12 9) (.b 2 (.l 2 5 0) (.l 2 12 9) (.l 2 5 0) (.l 2 12 9) (.b 6 (.l 6 1 2) (.l 6 12 9) (.b 3 (.l 3 5 0) (.l 3 12 9) (.l 3 1 2) (.l 3 12 9) (.b 8 (.l 8 3 12) (.l 8 3 12) (.l 8 1 12) (.l 8 1 12) (.l 8 5 12) (.l 8 5 12) (.l 8 1 12) (.l 8 1 12)) (.l 3 12 9) (.l 3 1 6) (.l 3 12 9)) (.l 6 12 9) (.l 6 5 0) (.l 6 12 9) (.l 6 5 0) (.l 6 12 9)) (.l 2 12 9) (.b 3 (.l 3 5 0) (.l 3 12 9) (.l 3 5 0) (.l 3 12 9) (.l 3 2 1) (.l 3 12 9) (.b 8 (.l 8 3 12) (.l 8 3 12) (.l 8 1 12) (.l 8 1 12) (.l 8 5 12) (.l 8 5 12) (.l 8 1 12) (.l 8 1 12)) (.l 3 12 9)) (.l 2 12 9)) (.l 5 12 9) (.l 5 0 1) (.l 5 12 9)) (.l 1 12 9) (.b 5 (.b 2 (.l 2 5 0) (.l 2 12 9) (.l 2 5 0) (.l 2 12 9) (.l 2 5 0) (.l 2 12 9) (.l 2 5 0) (.l 2 12 9)) (.l 5 12 9) (.b 2 (.l 2 5 0) (.l 2 12 9) (.b 6 (.l 6 1 2) (.l 6 12 9) (.l 6 5 0) (.l 6 12 9) (.b 3 (.l 3 5 0) (.l 3 12 9) (.b 8 (.l 8 3 12) (.l 8 3 12) (.l 8 5 12) (.l 8 5 12) (.l 8 1 12) (.l 8 1 12) (.l 8 1 12) (.l 8 1 12)) (.l 3 12 9) (.l 3 1 2) (.l 3 12 9) (.l 3 1 6) (.l 3 12 9)) (.l 6 12 9) (.l 6 5 0) (.l 6 12 9)) (.l 2 12 9) (.l 2 5 0) (.l 2 12 9) (.b 3 (.l 3 5 0) (.l 3 12 9) (.l 3 2 1) (.l 3 12 9) (.l 3 5 0) (.l 3 12 9) (.b 8 (.l 8 3 12) (.l 8 3 12) (.l 8 5 12) (.l 8 5 12) (.l 8 1 12) (.l 8 1 12) (.l 8 1 12) (.l 8 1 12)) (.l 3 12 9)) (.l 2 12 9)) (.l 5 12 9) (.l 5 0 1) (.l 5 12 9) (.l 5 0 1) (.l 5 12 9)) (.l 1 12 9) (.b 5 (.b 2 (.l 2 5 0) (.l 2 12 9) (.l 2 5 0) (.l 2 12 9) (.l 2 5 0) (.l 2 12 9) (.l 2 5 0) (.l 2 12 9)) (.l 5 12 9) (.l 5 0 1) (.l 5 12 9) (.l 5 0 1) (.l 5 12 9) (.b 2 (.l 2 5 0) (.l 2 12 9) (.b 7 (.b 11 (.l 11 5 0) (.l 11 12 9) (.l 11 1 7) (.l 11 12 9) (.l 11 1 7) (.l 11 12 9) (.l 11 5 0) (.l 11 12 9)) (.l 7 12 9) (.l 7 5 0) (.l 7 12 9) (.l 7 5 0) (.l 7 12 9) (.l 7 2 1) (.l 7 12 9)) (.l 2 12 9) (.b 7 (.b 11 (.l 11 5 0) (.l 11 12 9) (.l 11 1 7) (.l 11 12 9) (.l 11 1 7) (.l 11 12 9) (.l 11 5 0) (.l 11 12 9)) (.l 7 12 9) (.l 7 5 0) (.l 7 12 9) (.l 7 5 0) (.l 7 12 9) (.l 7 2 1) (.l 7 12 9)) (.l 2 12 9) (.l 2 5 0) (.l 2 12 9)) (.l 5 12 9)) (.l 1 12 9)) (.l 0 12 9) (.b 1 (.b 2 (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 1 2) (.l 5 12 9) (.l 5 0 2) (.l 5 12 9) (.l 5 1 2) (.l 5 12 9)) (.l 2 12 9) (.l 2 0 1) (.l 2 12 9) (.b 3 (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 1 2) (.l 5 12 9) (.l 5 0 3) (.l 5 12 9) (.l 5 1 3) (.l 5 12 9)) (.l 3 12 9) (.l 3 0 1) (.l 3 12 9) (.b 8 (.l 8 3 12) (.l 8 3 12) (.l 8 0 12) (.l 8 0 12) (.l 8 2 12) (.l 8 2 12) (.l 8 0 12) (.l 8 0 12)) (.l 3 12 9) (.l 3 0 1) (.l 3 12 9)) (.l 2 12 9) (.l 2 0 1) (.l 2 12 9)) (.l 1 12 9) (.b 6 (.l 6 1 0) (.l 6 12 9) (.b 2 (.l 2 6 0) (.l 2 12 9) (.l 2 1 6) (.l 2 12 9) (.l 2 6 0) (.l 2 12 9) (.l 2 1 6) (.l 2 12 9)) (.l 6 12 9) (.l 6 1 0) (.l 6 12 9) (.b 2 (.l 2 6 0) (.l 2 12 9) (.l 2 1 6) (.l 2 12 9) (.b 5 (.l 5 0 2) (.l 5 12 9) (.b 3 (.l 3 6 0) (.l 3 12 9) (.l 3 0 2) (.l 3 12 9) (.b 8 (.l 8 3 12) (.l 8 3 12) (.l 8 0 12) (.l 8 0 12) (.l 8 6 12) (.l 8 6 12) (.l 8 0 12) (.l 8 0 12)) (.l 3 12 9) (.l 3 0 5) (.l 3 12 9)) (.l 5 12 9) (.l 5 1 6) (.l 5 12 9) (.l 5 6 0) (.l 5 12 9)) (.l 2 12 9) (.b 3 (.l 3 6 0) (.l 3 12 9) (.l 3 1 6) (.l 3 12 9) (.l 3 2 0) (.l 3 12 9) (.b 8 (.l 8 3 12) (.l 8 3 12) (.l 8 0 12) (.l 8 0 12) (.l 8 6 12) (.l 8 6 12) (.l 8 0 12) (.l 8 0 12)) (.l 3 12 9)) (.l 2 12 9)) (.l 6 12 9)) (.l 1 12 9) (.b 8 (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9)) (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9)) (.l 8 0 12) (.l 8 0 12) (.l 8 1 12) (.l 8 1 12) (.l 8 0 12) (.l 8 0 12)) (.l 1 12 9) (.b 8 (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9)) (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9)) (.l 8 0 12) (.l 8 0 12) (.l 8 1 12) (.l 8 1 12) (.l 8 0 12) (.l 8 0 12)) (.l 1 12 9)) (.l 0 12 9) (.b 1 (.b 2 (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 0 2) (.l 5 12 9) (.l 5 1 2) (.l 5 12 9) (.l 5 1 2) (.l 5 12 9)) (.l 2 12 9) (.b 3 (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 0 3) (.l 5 12 9) (.l 5 1 2) (.l 5 12 9) (.l 5 1 3) (.l 5 12 9)) (.l 3 12 9) (.b 8 (.l 8 3 12) (.l 8 3 12) (.l 8 2 12) (.l 8 2 12) (.l 8 0 12) (.l 8 0 12) (.l 8 0 12) (.l 8 0 12)) (.l 3 12 9) (.l 3 0 1) (.l 3 12 9) (.l 3 0 1) (.l 3 12 9)) (.l 2 12 9) (.l 2 0 1) (.l 2 12 9) (.l 2 0 1) (.l 2 12 9)) (.l 1 12 9) (.b 8 (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9)) (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9)) (.l 8 1 12) (.l 8 1 12) (.l 8 0 12) (.l 8 0 12) (.l 8 0 12) (.l 8 0 12)) (.l 1 12 9) (.b 6 (.l 6 1 0) (.l 6 12 9) (.l 6 1 0) (.l 6 12 9) (.b 2 (.l 2 6 0) (.l 2 12 9) (.l 2 6 0) (.l 2 12 9) (.l 2 1 6) (.l 2 12 9) (.l 2 1 6) (.l 2 12 9)) (.l 6 12 9) (.b 2 (.l 2 6 0) (.l 2 12 9) (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 1 6) (.l 5 12 9) (.b 3 (.l 3 6 0) (.l 3 12 9) (.b 8 (.l 8 3 12) (.l 8 3 12) (.l 8 6 12) (.l 8 6 12) (.l 8 0 12) (.l 8 0 12) (.l 8 0 12) (.l 8 0 12)) (.l 3 12 9) (.l 3 0 2) (.l 3 12 9) (.l 3 0 5) (.l 3 12 9)) (.l 5 12 9) (.l 5 6 0) (.l 5 12 9)) (.l 2 12 9) (.l 2 1 6) (.l 2 12 9) (.b 3 (.l 3 6 0) (.l 3 12 9) (.l 3 2 0) (.l 3 12 9) (.l 3 1 6) (.l 3 12 9) (.b 8 (.l 8 3 12) (.l 8 3 12) (.l 8 6 12) (.l 8 6 12) (.l 8 0 12) (.l 8 0 12) (.l 8 0 12) (.l 8 0 12)) (.l 3 12 9)) (.l 2 12 9)) (.l 6 12 9)) (.l 1 12 9) (.b 8 (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9)) (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9)) (.l 8 1 12) (.l 8 1 12) (.l 8 0 12) (.l 8 0 12) (.l 8 0 12) (.l 8 0 12)) (.l 1 12 9)) (.l 0 12 9) (.b 1 (.b 2 (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 1 2) (.l 5 12 9) (.l 5 1 2) (.l 5 12 9) (.l 5 0 2) (.l 5 12 9)) (.l 2 12 9) (.l 2 0 1) (.l 2 12 9) (.l 2 0 1) (.l 2 12 9) (.b 3 (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 1 3) (.l 5 12 9) (.l 5 1 3) (.l 5 12 9) (.l 5 0 2) (.l 5 12 9)) (.l 3 12 9) (.l 3 0 1) (.l 3 12 9) (.l 3 0 1) (.l 3 12 9) (.b 8 (.l 8 3 12) (.l 8 3 12) (.l 8 0 12) (.l 8 0 12) (.l 8 0 12) (.l 8 0 12) (.l 8 3 12) (.l 8 3 12)) (.l 3 12 9)) (.l 2 12 9)) (.l 1 12 9) (.b 8 (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9)) (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9)) (.l 8 0 12) (.l 8 0 12) (.l 8 0 12) (.l 8 0 12) (.l 8 1 12) (.l 8 1 12)) (.l 1 12 9) (.b 8 (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9)) (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9)) (.l 8 0 12) (.l 8 0 12) (.l 8 0 12) (.l 8 0 12) (.l 8 1 12) (.l 8 1 12)) (.l 1 12 9) (.b 6 (.b 2 (.l 2 6 1) (.l 2 12 9) (.b 7 (.b 11 (.l 11 6 1) (.l 11 12 9) (.l 11 0 7) (.l 11 12 9) (.l 11 0 7) (.l 11 12 9) (.l 11 6 1) (.l 11 12 9)) (.l 7 12 9) (.l 7 0 6) (.l 7 12 9) (.l 7 0 6) (.l 7 12 9) (.l 7 2 0) (.l 7 12 9)) (.l 2 12 9) (.b 7 (.b 11 (.l 11 6 1) (.l 11 12 9) (.l 11 0 7) (.l 11 12 9) (.l 11 0 7) (.l 11 12 9) (.l 11 6 1) (.l 11 12 9)) (.l 7 12 9) (.l 7 0 6) (.l 7 12 9) (.l 7 0 6) (.l 7 12 9) (.l 7 2 0) (.l 7 12 9)) (.l 2 12 9) (.l 2 6 1) (.l 2 12 9)) (.l 6 12 9) (.l 6 0 1) (.l 6 12 9) (.l 6 0 1) (.l 6 12 9) (.b 2 (.l 2 6 1) (.l 2 12 9) (.l 2 0 6) (.l 2 12 9) (.l 2 0 6) (.l 2 12 9) (.l 2 6 1) (.l 2 12 9)) (.l 6 12 9)) (.l 1 12 9)) (.l 0 12 9)

private lemma t13Cert3_0_1_valid :
    t13Cert3_0_1.check ((Assign13_3.empty.set 12 .c0).set 9 .c1) = true := by
  decide +kernel

private def t13Cert3_0_3 : Cert13_3 :=
  .b 0 (.b 1 (.b 2 (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 0 2) (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 0 2)) (.l 2 12 9) (.l 2 12 9) (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 0 2) (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 0 2)) (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 0 2) (.b 6 (.l 6 1 2) (.l 6 12 9) (.l 6 12 9) (.l 6 1 2) (.l 6 5 0) (.l 6 12 9) (.l 6 12 9) (.l 6 5 0)) (.l 5 12 9) (.l 5 12 9) (.b 6 (.l 6 1 2) (.l 6 12 9) (.l 6 12 9) (.l 6 1 2) (.l 6 5 0) (.l 6 12 9) (.l 6 12 9) (.l 6 5 0))) (.l 2 12 9) (.l 2 12 9) (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 0 2) (.b 6 (.l 6 1 2) (.l 6 12 9) (.l 6 12 9) (.l 6 1 2) (.l 6 5 0) (.l 6 12 9) (.l 6 12 9) (.l 6 5 0)) (.l 5 12 9) (.l 5 12 9) (.b 6 (.l 6 1 2) (.l 6 12 9) (.l 6 12 9) (.l 6 1 2) (.l 6 5 0) (.l 6 12 9) (.l 6 12 9) (.l 6 5 0)))) (.l 1 12 9) (.l 1 12 9) (.b 2 (.b 4 (.l 4 12 9) (.l 4 1 2) (.l 4 1 2) (.l 4 12 9) (.l 4 12 9) (.l 4 1 2) (.l 4 1 2) (.l 4 12 9)) (.l 2 12 9) (.l 2 12 9) (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 0 2) (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 0 2)) (.b 4 (.l 4 12 9) (.l 4 1 2) (.l 4 1 2) (.l 4 12 9) (.l 4 12 9) (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 0 2) (.b 6 (.l 6 1 2) (.l 6 12 9) (.l 6 12 9) (.l 6 1 2) (.l 6 5 0) (.l 6 12 9) (.l 6 12 9) (.l 6 5 0)) (.l 5 12 9) (.l 5 12 9) (.l 5 0 4)) (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 0 2) (.b 6 (.l 6 1 2) (.l 6 12 9) (.l 6 12 9) (.l 6 1 2) (.l 6 5 0) (.l 6 12 9) (.l 6 12 9) (.l 6 5 0)) (.l 5 12 9) (.l 5 12 9) (.l 5 0 4)) (.l 4 12 9)) (.l 2 12 9) (.l 2 12 9) (.b 4 (.l 4 12 9) (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 0 2) (.l 5 0 4) (.l 5 12 9) (.l 5 12 9) (.b 6 (.l 6 1 2) (.l 6 12 9) (.l 6 12 9) (.l 6 1 2) (.l 6 5 0) (.l 6 12 9) (.l 6 12 9) (.l 6 5 0))) (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 0 2) (.l 5 0 4) (.l 5 12 9) (.l 5 12 9) (.b 6 (.l 6 1 2) (.l 6 12 9) (.l 6 12 9) (.l 6 1 2) (.l 6 5 0) (.l 6 12 9) (.l 6 12 9) (.l 6 5 0))) (.l 4 12 9) (.l 4 12 9) (.l 4 1 2) (.l 4 1 2) (.l 4 12 9))) (.b 5 (.b 2 (.l 2 5 0) (.l 2 12 9) (.l 2 12 9) (.l 2 5 0) (.l 2 5 0) (.l 2 12 9) (.l 2 12 9) (.l 2 5 0)) (.l 5 12 9) (.l 5 12 9) (.b 2 (.l 2 5 0) (.l 2 12 9) (.l 2 12 9) (.l 2 5 0) (.l 2 5 0) (.l 2 12 9) (.l 2 12 9) (.l 2 5 0)) (.l 5 0 1) (.l 5 12 9) (.l 5 12 9) (.l 5 0 1)) (.l 1 12 9) (.l 1 12 9) (.b 5 (.b 2 (.l 2 5 0) (.l 2 12 9) (.l 2 12 9) (.l 2 5 0) (.l 2 5 0) (.l 2 12 9) (.l 2 12 9) (.l 2 5 0)) (.l 5 12 9) (.l 5 12 9) (.b 2 (.l 2 5 0) (.l 2 12 9) (.l 2 12 9) (.l 2 5 0) (.l 2 5 0) (.l 2 12 9) (.l 2 12 9) (.l 2 5 0)) (.l 5 0 1) (.l 5 12 9) (.l 5 12 9) (.l 5 0 1))) (.l 0 12 9) (.l 0 12 9) (.b 1 (.b 4 (.l 4 12 9) (.l 4 0 1) (.l 4 0 1) (.l 4 12 9) (.l 4 12 9) (.l 4 0 1) (.l 4 0 1) (.l 4 12 9)) (.l 1 12 9) (.l 1 12 9) (.b 2 (.b 4 (.l 4 12 9) (.l 4 0 2) (.l 4 0 2) (.l 4 12 9) (.l 4 12 9) (.l 4 0 2) (.l 4 0 2) (.l 4 12 9)) (.l 2 12 9) (.l 2 12 9) (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 0 2) (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 0 2)) (.b 4 (.l 4 12 9) (.l 4 0 2) (.l 4 0 2) (.l 4 12 9) (.l 4 12 9) (.b 6 (.l 6 1 2) (.l 6 12 9) (.l 6 12 9) (.l 6 1 2) (.l 6 4 0) (.l 6 12 9) (.l 6 12 9) (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 0 2) (.l 5 0 6) (.l 5 12 9) (.l 5 12 9) (.l 5 0 6))) (.b 6 (.l 6 1 2) (.l 6 12 9) (.l 6 12 9) (.l 6 1 2) (.l 6 4 0) (.l 6 12 9) (.l 6 12 9) (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 0 2) (.l 5 0 6) (.l 5 12 9) (.l 5 12 9) (.l 5 0 6))) (.l 4 12 9)) (.l 2 12 9) (.l 2 12 9) (.b 4 (.l 4 12 9) (.b 6 (.l 6 1 2) (.l 6 12 9) (.l 6 12 9) (.l 6 1 2) (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 0 2) (.l 5 0 6) (.l 5 12 9) (.l 5 12 9) (.l 5 0 6)) (.l 6 12 9) (.l 6 12 9) (.l 6 4 0)) (.b 6 (.l 6 1 2) (.l 6 12 9) (.l 6 12 9) (.l 6 1 2) (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 0 2) (.l 5 0 6) (.l 5 12 9) (.l 5 12 9) (.l 5 0 6)) (.l 6 12 9) (.l 6 12 9) (.l 6 4 0)) (.l 4 12 9) (.l 4 12 9) (.l 4 0 2) (.l 4 0 2) (.l 4 12 9))) (.b 4 (.l 4 12 9) (.l 4 0 1) (.l 4 0 1) (.l 4 12 9) (.l 4 12 9) (.b 8 (.l 8 4 12) (.l 8 0 12) (.l 8 0 12) (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 9) (.l 3 12 8) (.l 3 12 8) (.l 3 12 9) (.l 3 12 9) (.l 3 12 8)) (.l 8 1 12) (.l 8 0 12) (.l 8 0 12) (.l 8 1 12)) (.b 8 (.l 8 4 12) (.l 8 0 12) (.l 8 0 12) (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 9) (.l 3 12 8) (.l 3 12 8) (.l 3 12 9) (.l 3 12 9) (.l 3 12 8)) (.l 8 1 12) (.l 8 0 12) (.l 8 0 12) (.l 8 1 12)) (.l 4 12 9)) (.l 1 12 9) (.l 1 12 9) (.b 4 (.l 4 12 9) (.b 8 (.l 8 4 12) (.l 8 0 12) (.l 8 0 12) (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 9) (.l 3 12 8) (.l 3 12 8) (.l 3 12 9) (.l 3 12 9) (.l 3 12 8)) (.l 8 1 12) (.l 8 0 12) (.l 8 0 12) (.l 8 1 12)) (.b 8 (.l 8 4 12) (.l 8 0 12) (.l 8 0 12) (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 9) (.l 3 12 8) (.l 3 12 8) (.l 3 12 9) (.l 3 12 9) (.l 3 12 8)) (.l 8 1 12) (.l 8 0 12) (.l 8 0 12) (.l 8 1 12)) (.l 4 12 9) (.l 4 12 9) (.l 4 0 1) (.l 4 0 1) (.l 4 12 9))) (.b 1 (.b 2 (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 0 2) (.l 5 1 2) (.l 5 12 9) (.l 5 12 9) (.l 5 1 2)) (.l 2 12 9) (.l 2 12 9) (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 0 2) (.l 5 1 2) (.l 5 12 9) (.l 5 12 9) (.l 5 1 2)) (.l 2 0 1) (.l 2 12 9) (.l 2 12 9) (.l 2 0 1)) (.l 1 12 9) (.l 1 12 9) (.b 2 (.b 4 (.l 4 12 9) (.l 4 1 2) (.l 4 1 2) (.l 4 12 9) (.l 4 12 9) (.l 4 0 2) (.l 4 0 2) (.l 4 12 9)) (.l 2 12 9) (.l 2 12 9) (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 0 2) (.l 5 1 2) (.l 5 12 9) (.l 5 12 9) (.l 5 1 2)) (.l 2 0 1) (.l 2 12 9) (.l 2 12 9) (.l 2 0 1)) (.b 6 (.l 6 1 0) (.l 6 12 9) (.l 6 12 9) (.l 6 1 0) (.b 2 (.l 2 6 0) (.l 2 12 9) (.l 2 12 9) (.l 2 6 0) (.l 2 1 6) (.l 2 12 9) (.l 2 12 9) (.l 2 1 6)) (.l 6 12 9) (.l 6 12 9) (.b 2 (.l 2 6 0) (.l 2 12 9) (.l 2 12 9) (.l 2 6 0) (.l 2 1 6) (.l 2 12 9) (.l 2 12 9) (.l 2 1 6))) (.l 1 12 9) (.l 1 12 9) (.b 4 (.l 4 12 9) (.l 4 1 0) (.l 4 1 0) (.l 4 12 9) (.l 4 12 9) (.b 8 (.l 8 4 12) (.l 8 1 12) (.l 8 1 12) (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 9) (.l 3 12 8) (.l 3 12 8) (.l 3 12 9) (.l 3 12 9) (.l 3 12 8)) (.l 8 0 12) (.l 8 0 12) (.l 8 0 12) (.l 8 0 12)) (.b 8 (.l 8 4 12) (.l 8 1 12) (.l 8 1 12) (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 9) (.l 3 12 8) (.l 3 12 8) (.l 3 12 9) (.l 3 12 9) (.l 3 12 8)) (.l 8 0 12) (.l 8 0 12) (.l 8 0 12) (.l 8 0 12)) (.l 4 12 9))) (.l 0 12 9) (.l 0 12 9) (.b 1 (.b 2 (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 0 2) (.l 5 1 2) (.l 5 12 9) (.l 5 12 9) (.l 5 1 2)) (.l 2 12 9) (.l 2 12 9) (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 0 2) (.l 5 1 2) (.l 5 12 9) (.l 5 12 9) (.l 5 1 2)) (.l 2 0 1) (.l 2 12 9) (.l 2 12 9) (.l 2 0 1)) (.l 1 12 9) (.l 1 12 9) (.b 2 (.b 4 (.l 4 12 9) (.l 4 0 2) (.l 4 0 2) (.l 4 12 9) (.l 4 12 9) (.l 4 1 2) (.l 4 1 2) (.l 4 12 9)) (.l 2 12 9) (.l 2 12 9) (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 0 2) (.l 5 1 2) (.l 5 12 9) (.l 5 12 9) (.l 5 1 2)) (.l 2 0 1) (.l 2 12 9) (.l 2 12 9) (.l 2 0 1)) (.b 4 (.l 4 12 9) (.b 8 (.l 8 4 12) (.l 8 0 12) (.l 8 0 12) (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 9) (.l 3 12 8) (.l 3 12 8) (.l 3 12 9) (.l 3 12 9) (.l 3 12 8)) (.l 8 0 12) (.l 8 1 12) (.l 8 1 12) (.l 8 0 12)) (.b 8 (.l 8 4 12) (.l 8 0 12) (.l 8 0 12) (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 9) (.l 3 12 8) (.l 3 12 8) (.l 3 12 9) (.l 3 12 9) (.l 3 12 8)) (.l 8 0 12) (.l 8 1 12) (.l 8 1 12) (.l 8 0 12)) (.l 4 12 9) (.l 4 12 9) (.l 4 1 0) (.l 4 1 0) (.l 4 12 9)) (.l 1 12 9) (.l 1 12 9) (.b 6 (.l 6 1 0) (.l 6 12 9) (.l 6 12 9) (.l 6 1 0) (.b 2 (.l 2 6 0) (.l 2 12 9) (.l 2 12 9) (.l 2 6 0) (.l 2 1 6) (.l 2 12 9) (.l 2 12 9) (.l 2 1 6)) (.l 6 12 9) (.l 6 12 9) (.b 2 (.l 2 6 0) (.l 2 12 9) (.l 2 12 9) (.l 2 6 0) (.l 2 1 6) (.l 2 12 9) (.l 2 12 9) (.l 2 1 6))))

private lemma t13Cert3_0_3_valid :
    t13Cert3_0_3.check ((Assign13_3.empty.set 12 .c0).set 9 .c3) = true := by
  decide +kernel

private def t13Cert3_0_7 : Cert13_3 :=
  .b 0 (.b 1 (.b 2 (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 0 2) (.l 5 12 9) (.l 5 0 2) (.l 5 0 2) (.l 5 12 9)) (.l 2 12 9) (.l 2 12 9) (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 0 2) (.l 5 12 9) (.b 6 (.l 6 1 2) (.l 6 12 9) (.l 6 12 9) (.l 6 1 2) (.l 6 12 9) (.b 3 (.l 3 5 0) (.l 3 12 9) (.l 3 12 9) (.b 8 (.l 8 3 12) (.l 8 2 12) (.l 8 2 12) (.l 8 5 12) (.l 8 5 12) (.l 8 2 12) (.l 8 2 12) (.l 8 3 12)) (.l 3 12 9) (.l 3 5 0) (.b 8 (.l 8 3 12) (.l 8 2 12) (.l 8 2 12) (.l 8 5 12) (.l 8 5 12) (.l 8 2 12) (.l 8 2 12) (.l 8 3 12)) (.l 3 12 9)) (.l 6 5 0) (.l 6 12 9)) (.b 6 (.l 6 1 2) (.l 6 12 9) (.l 6 12 9) (.l 6 1 2) (.l 6 12 9) (.l 6 5 0) (.b 3 (.l 3 5 0) (.l 3 12 9) (.l 3 12 9) (.b 8 (.l 8 3 12) (.l 8 2 12) (.l 8 2 12) (.l 8 5 12) (.l 8 5 12) (.l 8 2 12) (.l 8 2 12) (.l 8 3 12)) (.l 3 12 9) (.b 8 (.l 8 3 12) (.l 8 2 12) (.l 8 2 12) (.l 8 5 12) (.l 8 5 12) (.l 8 2 12) (.l 8 2 12) (.l 8 3 12)) (.l 3 5 0) (.l 3 12 9)) (.l 6 12 9)) (.l 5 12 9)) (.l 2 12 9) (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.b 6 (.l 6 1 2) (.l 6 12 9) (.l 6 12 9) (.b 3 (.l 3 5 0) (.l 3 12 9) (.l 3 12 9) (.l 3 5 0) (.l 3 12 9) (.b 8 (.l 8 3 12) (.l 8 2 12) (.l 8 5 12) (.l 8 2 12) (.l 8 2 12) (.l 8 5 12) (.l 8 2 12) (.l 8 3 12)) (.b 8 (.l 8 3 12) (.l 8 2 12) (.l 8 5 12) (.l 8 2 12) (.l 8 2 12) (.l 8 5 12) (.l 8 2 12) (.l 8 3 12)) (.l 3 12 9)) (.l 6 12 9) (.l 6 1 2) (.l 6 5 0) (.l 6 12 9)) (.l 5 12 9) (.l 5 0 2) (.b 6 (.l 6 1 2) (.l 6 12 9) (.l 6 12 9) (.l 6 5 0) (.l 6 12 9) (.l 6 1 2) (.b 3 (.l 3 5 0) (.l 3 12 9) (.l 3 12 9) (.b 8 (.l 8 3 12) (.l 8 2 12) (.l 8 5 12) (.l 8 2 12) (.l 8 2 12) (.l 8 5 12) (.l 8 2 12) (.l 8 3 12)) (.l 3 12 9) (.b 8 (.l 8 3 12) (.l 8 2 12) (.l 8 5 12) (.l 8 2 12) (.l 8 2 12) (.l 8 5 12) (.l 8 2 12) (.l 8 3 12)) (.l 3 5 0) (.l 3 12 9)) (.l 6 12 9)) (.l 5 12 9)) (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.b 6 (.l 6 1 2) (.l 6 12 9) (.l 6 12 9) (.b 3 (.l 3 5 0) (.l 3 12 9) (.l 3 12 9) (.l 3 5 0) (.l 3 12 9) (.b 8 (.l 8 3 12) (.l 8 5 12) (.l 8 2 12) (.l 8 2 12) (.l 8 2 12) (.l 8 2 12) (.l 8 5 12) (.l 8 3 12)) (.b 8 (.l 8 3 12) (.l 8 5 12) (.l 8 2 12) (.l 8 2 12) (.l 8 2 12) (.l 8 2 12) (.l 8 5 12) (.l 8 3 12)) (.l 3 12 9)) (.l 6 12 9) (.l 6 5 0) (.l 6 1 2) (.l 6 12 9)) (.l 5 12 9) (.b 6 (.l 6 1 2) (.l 6 12 9) (.l 6 12 9) (.l 6 5 0) (.l 6 12 9) (.b 3 (.l 3 5 0) (.l 3 12 9) (.l 3 12 9) (.b 8 (.l 8 3 12) (.l 8 5 12) (.l 8 2 12) (.l 8 2 12) (.l 8 2 12) (.l 8 2 12) (.l 8 5 12) (.l 8 3 12)) (.l 3 12 9) (.l 3 5 0) (.b 8 (.l 8 3 12) (.l 8 5 12) (.l 8 2 12) (.l 8 2 12) (.l 8 2 12) (.l 8 2 12) (.l 8 5 12) (.l 8 3 12)) (.l 3 12 9)) (.l 6 1 2) (.l 6 12 9)) (.l 5 0 2) (.l 5 12 9)) (.l 2 12 9)) (.l 1 12 9) (.l 1 12 9) (.b 5 (.b 2 (.l 2 5 0) (.l 2 12 9) (.l 2 12 9) (.l 2 5 0) (.l 2 12 9) (.l 2 5 0) (.l 2 5 0) (.l 2 12 9)) (.l 5 12 9) (.l 5 12 9) (.b 2 (.l 2 5 0) (.l 2 12 9) (.l 2 12 9) (.l 2 5 0) (.l 2 12 9) (.b 7 (.b 11 (.l 11 5 0) (.l 11 12 9) (.l 11 12 9) (.l 11 5 0) (.l 11 12 9) (.l 11 1 7) (.l 11 1 7) (.l 11 12 9)) (.l 7 12 9) (.l 7 12 9) (.l 7 2 1) (.l 7 12 9) (.l 7 5 0) (.l 7 5 0) (.l 7 12 9)) (.b 7 (.b 11 (.l 11 5 0) (.l 11 12 9) (.l 11 12 9) (.l 11 5 0) (.l 11 12 9) (.l 11 1 7) (.l 11 1 7) (.l 11 12 9)) (.l 7 12 9) (.l 7 12 9) (.l 7 2 1) (.l 7 12 9) (.l 7 5 0) (.l 7 5 0) (.l 7 12 9)) (.l 2 12 9)) (.l 5 12 9) (.l 5 0 1) (.l 5 0 1) (.l 5 12 9)) (.l 1 12 9) (.b 5 (.b 2 (.l 2 5 0) (.l 2 12 9) (.l 2 12 9) (.l 2 5 0) (.l 2 12 9) (.l 2 5 0) (.l 2 5 0) (.l 2 12 9)) (.l 5 12 9) (.l 5 12 9) (.l 5 0 1) (.l 5 12 9) (.b 2 (.l 2 5 0) (.l 2 12 9) (.l 2 12 9) (.b 7 (.b 11 (.l 11 5 0) (.l 11 12 9) (.l 11 12 9) (.l 11 1 7) (.l 11 12 9) (.l 11 5 0) (.l 11 1 7) (.l 11 12 9)) (.l 7 12 9) (.l 7 12 9) (.l 7 5 0) (.l 7 12 9) (.l 7 2 1) (.l 7 5 0) (.l 7 12 9)) (.l 2 12 9) (.l 2 5 0) (.b 7 (.b 11 (.l 11 5 0) (.l 11 12 9) (.l 11 12 9) (.l 11 1 7) (.l 11 12 9) (.l 11 5 0) (.l 11 1 7) (.l 11 12 9)) (.l 7 12 9) (.l 7 12 9) (.l 7 5 0) (.l 7 12 9) (.l 7 2 1) (.l 7 5 0) (.l 7 12 9)) (.l 2 12 9)) (.l 5 0 1) (.l 5 12 9)) (.b 5 (.b 2 (.l 2 5 0) (.l 2 12 9) (.l 2 12 9) (.l 2 5 0) (.l 2 12 9) (.l 2 5 0) (.l 2 5 0) (.l 2 12 9)) (.l 5 12 9) (.l 5 12 9) (.l 5 0 1) (.l 5 12 9) (.l 5 0 1) (.b 2 (.l 2 5 0) (.l 2 12 9) (.l 2 12 9) (.b 7 (.b 11 (.l 11 5 0) (.l 11 12 9) (.l 11 12 9) (.l 11 1 7) (.l 11 12 9) (.l 11 1 7) (.l 11 5 0) (.l 11 12 9)) (.l 7 12 9) (.l 7 12 9) (.l 7 5 0) (.l 7 12 9) (.l 7 5 0) (.l 7 2 1) (.l 7 12 9)) (.l 2 12 9) (.b 7 (.b 11 (.l 11 5 0) (.l 11 12 9) (.l 11 12 9) (.l 11 1 7) (.l 11 12 9) (.l 11 1 7) (.l 11 5 0) (.l 11 12 9)) (.l 7 12 9) (.l 7 12 9) (.l 7 5 0) (.l 7 12 9) (.l 7 5 0) (.l 7 2 1) (.l 7 12 9)) (.l 2 5 0) (.l 2 12 9)) (.l 5 12 9)) (.l 1 12 9)) (.l 0 12 9) (.l 0 12 9) (.b 1 (.b 2 (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 0 2) (.l 5 12 9) (.l 5 1 2) (.l 5 1 2) (.l 5 12 9)) (.l 2 12 9) (.l 2 12 9) (.b 3 (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 0 2) (.l 5 12 9) (.l 5 1 3) (.l 5 1 3) (.l 5 12 9)) (.l 3 12 9) (.l 3 12 9) (.b 8 (.l 8 3 12) (.l 8 0 12) (.l 8 0 12) (.l 8 3 12) (.l 8 3 12) (.l 8 0 12) (.l 8 0 12) (.l 8 3 12)) (.l 3 12 9) (.l 3 0 1) (.l 3 0 1) (.l 3 12 9)) (.l 2 12 9) (.l 2 0 1) (.l 2 0 1) (.l 2 12 9)) (.l 1 12 9) (.l 1 12 9) (.b 6 (.b 2 (.l 2 6 1) (.l 2 12 9) (.l 2 12 9) (.l 2 6 1) (.l 2 12 9) (.b 7 (.b 11 (.l 11 6 1) (.l 11 12 9) (.l 11 12 9) (.l 11 6 1) (.l 11 12 9) (.l 11 0 7) (.l 11 0 7) (.l 11 12 9)) (.l 7 12 9) (.l 7 12 9) (.l 7 2 0) (.l 7 12 9) (.l 7 0 6) (.l 7 0 6) (.l 7 12 9)) (.b 7 (.b 11 (.l 11 6 1) (.l 11 12 9) (.l 11 12 9) (.l 11 6 1) (.l 11 12 9) (.l 11 0 7) (.l 11 0 7) (.l 11 12 9)) (.l 7 12 9) (.l 7 12 9) (.l 7 2 0) (.l 7 12 9) (.l 7 0 6) (.l 7 0 6) (.l 7 12 9)) (.l 2 12 9)) (.l 6 12 9) (.l 6 12 9) (.b 2 (.l 2 6 1) (.l 2 12 9) (.l 2 12 9) (.l 2 6 1) (.l 2 12 9) (.l 2 0 6) (.l 2 0 6) (.l 2 12 9)) (.l 6 12 9) (.l 6 0 1) (.l 6 0 1) (.l 6 12 9)) (.l 1 12 9) (.b 8 (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 8) (.l 3 12 9)) (.l 8 0 12) (.l 8 0 12) (.l 8 1 12) (.l 8 1 12) (.l 8 0 12) (.l 8 0 12) (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 8) (.l 3 12 9))) (.b 8 (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 8) (.l 3 12 9)) (.l 8 0 12) (.l 8 0 12) (.l 8 1 12) (.l 8 1 12) (.l 8 0 12) (.l 8 0 12) (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 8) (.l 3 12 9))) (.l 1 12 9)) (.l 0 12 9) (.b 1 (.b 2 (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 1 2) (.l 5 12 9) (.l 5 0 2) (.l 5 1 2) (.l 5 12 9)) (.l 2 12 9) (.l 2 12 9) (.l 2 0 1) (.l 2 12 9) (.b 3 (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 1 3) (.l 5 12 9) (.l 5 0 2) (.l 5 1 3) (.l 5 12 9)) (.l 3 12 9) (.l 3 12 9) (.l 3 0 1) (.l 3 12 9) (.b 8 (.l 8 3 12) (.l 8 0 12) (.l 8 3 12) (.l 8 0 12) (.l 8 0 12) (.l 8 3 12) (.l 8 0 12) (.l 8 3 12)) (.l 3 0 1) (.l 3 12 9)) (.l 2 0 1) (.l 2 12 9)) (.l 1 12 9) (.l 1 12 9) (.b 8 (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 8) (.l 3 12 9)) (.l 8 0 12) (.l 8 1 12) (.l 8 0 12) (.l 8 0 12) (.l 8 1 12) (.l 8 0 12) (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 8) (.l 3 12 9))) (.l 1 12 9) (.b 6 (.b 2 (.l 2 6 1) (.l 2 12 9) (.l 2 12 9) (.b 7 (.b 11 (.l 11 6 1) (.l 11 12 9) (.l 11 12 9) (.l 11 0 7) (.l 11 12 9) (.l 11 6 1) (.l 11 0 7) (.l 11 12 9)) (.l 7 12 9) (.l 7 12 9) (.l 7 0 6) (.l 7 12 9) (.l 7 2 0) (.l 7 0 6) (.l 7 12 9)) (.l 2 12 9) (.l 2 6 1) (.b 7 (.b 11 (.l 11 6 1) (.l 11 12 9) (.l 11 12 9) (.l 11 0 7) (.l 11 12 9) (.l 11 6 1) (.l 11 0 7) (.l 11 12 9)) (.l 7 12 9) (.l 7 12 9) (.l 7 0 6) (.l 7 12 9) (.l 7 2 0) (.l 7 0 6) (.l 7 12 9)) (.l 2 12 9)) (.l 6 12 9) (.l 6 12 9) (.l 6 0 1) (.l 6 12 9) (.b 2 (.l 2 6 1) (.l 2 12 9) (.l 2 12 9) (.l 2 0 6) (.l 2 12 9) (.l 2 6 1) (.l 2 0 6) (.l 2 12 9)) (.l 6 0 1) (.l 6 12 9)) (.b 8 (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 8) (.l 3 12 9)) (.l 8 0 12) (.l 8 1 12) (.l 8 0 12) (.l 8 0 12) (.l 8 1 12) (.l 8 0 12) (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 8) (.l 3 12 9))) (.l 1 12 9)) (.b 1 (.b 2 (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 1 2) (.l 5 12 9) (.l 5 1 2) (.l 5 0 2) (.l 5 12 9)) (.l 2 12 9) (.l 2 12 9) (.l 2 0 1) (.l 2 12 9) (.l 2 0 1) (.b 3 (.b 5 (.l 5 0 2) (.l 5 12 9) (.l 5 12 9) (.l 5 1 3) (.l 5 12 9) (.l 5 1 3) (.l 5 0 2) (.l 5 12 9)) (.l 3 12 9) (.l 3 12 9) (.l 3 0 1) (.l 3 12 9) (.l 3 0 1) (.b 8 (.l 8 3 12) (.l 8 3 12) (.l 8 0 12) (.l 8 0 12) (.l 8 0 12) (.l 8 0 12) (.l 8 3 12) (.l 8 3 12)) (.l 3 12 9)) (.l 2 12 9)) (.l 1 12 9) (.l 1 12 9) (.b 8 (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 8) (.l 3 12 9)) (.l 8 1 12) (.l 8 0 12) (.l 8 0 12) (.l 8 0 12) (.l 8 0 12) (.l 8 1 12) (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 8) (.l 3 12 9))) (.l 1 12 9) (.b 8 (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 8) (.l 3 12 9)) (.l 8 1 12) (.l 8 0 12) (.l 8 0 12) (.l 8 0 12) (.l 8 0 12) (.l 8 1 12) (.b 3 (.l 3 12 8) (.l 3 12 9) (.l 3 12 9) (.l 3 12 8) (.l 3 12 9) (.l 3 12 8) (.l 3 12 8) (.l 3 12 9))) (.b 6 (.b 2 (.l 2 6 1) (.l 2 12 9) (.l 2 12 9) (.b 7 (.b 11 (.l 11 6 1) (.l 11 12 9) (.l 11 12 9) (.l 11 0 7) (.l 11 12 9) (.l 11 0 7) (.l 11 6 1) (.l 11 12 9)) (.l 7 12 9) (.l 7 12 9) (.l 7 0 6) (.l 7 12 9) (.l 7 0 6) (.l 7 2 0) (.l 7 12 9)) (.l 2 12 9) (.b 7 (.b 11 (.l 11 6 1) (.l 11 12 9) (.l 11 12 9) (.l 11 0 7) (.l 11 12 9) (.l 11 0 7) (.l 11 6 1) (.l 11 12 9)) (.l 7 12 9) (.l 7 12 9) (.l 7 0 6) (.l 7 12 9) (.l 7 0 6) (.l 7 2 0) (.l 7 12 9)) (.l 2 6 1) (.l 2 12 9)) (.l 6 12 9) (.l 6 12 9) (.l 6 0 1) (.l 6 12 9) (.l 6 0 1) (.b 2 (.l 2 6 1) (.l 2 12 9) (.l 2 12 9) (.l 2 0 6) (.l 2 12 9) (.l 2 0 6) (.l 2 6 1) (.l 2 12 9)) (.l 6 12 9)) (.l 1 12 9)) (.l 0 12 9)

private lemma t13Cert3_0_7_valid :
    t13Cert3_0_7.check ((Assign13_3.empty.set 12 .c0).set 9 .c7) = true := by
  decide +kernel

private def t13Cert3_1_0 : Cert13_3 :=
  .b 0 (.b 5 (.l 5 0 3) (.l 5 0 12) (.l 5 0 3) (.l 5 0 12) (.l 5 0 3) (.l 5 0 12) (.l 5 0 3) (.l 5 0 12)) (.l 0 3 12) (.b 1 (.b 5 (.l 5 0 3) (.l 5 0 12) (.l 5 1 3) (.l 5 1 12) (.l 5 0 3) (.l 5 0 12) (.l 5 1 3) (.l 5 1 12)) (.l 1 3 12) (.b 6 (.l 6 1 3) (.l 6 1 12) (.l 6 0 3) (.l 6 0 12) (.l 6 1 3) (.l 6 1 12) (.l 6 0 3) (.l 6 0 12)) (.l 1 3 12) (.b 4 (.b 9 (.l 9 4 12) (.b 8 (.l 8 3 12) (.l 8 3 9) (.l 8 3 12) (.l 8 3 9) (.l 8 3 12) (.l 8 3 9) (.l 8 3 12) (.l 8 3 9)) (.l 9 0 12) (.l 9 0 3) (.l 9 1 12) (.l 9 1 3) (.l 9 0 12) (.l 9 0 3)) (.b 8 (.l 8 3 12) (.l 8 12 4) (.l 8 3 12) (.l 8 12 4) (.l 8 3 12) (.l 8 12 4) (.l 8 3 12) (.l 8 12 4)) (.l 4 0 3) (.l 4 0 12) (.l 4 1 3) (.l 4 1 12) (.l 4 0 3) (.l 4 0 12)) (.l 1 3 12) (.b 4 (.b 9 (.l 9 4 12) (.b 8 (.l 8 3 12) (.l 8 3 9) (.l 8 3 12) (.l 8 3 9) (.l 8 3 12) (.l 8 3 9) (.l 8 3 12) (.l 8 3 9)) (.l 9 0 12) (.l 9 0 3) (.l 9 1 12) (.l 9 1 3) (.l 9 0 12) (.l 9 0 3)) (.b 8 (.l 8 3 12) (.l 8 12 4) (.l 8 3 12) (.l 8 12 4) (.l 8 3 12) (.l 8 12 4) (.l 8 3 12) (.l 8 12 4)) (.l 4 0 3) (.l 4 0 12) (.l 4 1 3) (.l 4 1 12) (.l 4 0 3) (.l 4 0 12)) (.l 1 3 12)) (.l 0 3 12) (.b 1 (.b 5 (.l 5 0 3) (.l 5 0 12) (.l 5 0 3) (.l 5 0 12) (.l 5 1 3) (.l 5 1 12) (.l 5 1 3) (.l 5 1 12)) (.l 1 3 12) (.b 4 (.b 9 (.l 9 4 12) (.b 8 (.l 8 3 12) (.l 8 3 9) (.l 8 3 12) (.l 8 3 9) (.l 8 3 12) (.l 8 3 9) (.l 8 3 12) (.l 8 3 9)) (.l 9 1 12) (.l 9 1 3) (.l 9 0 12) (.l 9 0 3) (.l 9 0 12) (.l 9 0 3)) (.b 8 (.l 8 3 12) (.l 8 12 4) (.l 8 3 12) (.l 8 12 4) (.l 8 3 12) (.l 8 12 4) (.l 8 3 12) (.l 8 12 4)) (.l 4 1 3) (.l 4 1 12) (.l 4 0 3) (.l 4 0 12) (.l 4 0 3) (.l 4 0 12)) (.l 1 3 12) (.b 6 (.l 6 1 3) (.l 6 1 12) (.l 6 1 3) (.l 6 1 12) (.l 6 0 3) (.l 6 0 12) (.l 6 0 3) (.l 6 0 12)) (.l 1 3 12) (.b 4 (.b 9 (.l 9 4 12) (.b 8 (.l 8 3 12) (.l 8 3 9) (.l 8 3 12) (.l 8 3 9) (.l 8 3 12) (.l 8 3 9) (.l 8 3 12) (.l 8 3 9)) (.l 9 1 12) (.l 9 1 3) (.l 9 0 12) (.l 9 0 3) (.l 9 0 12) (.l 9 0 3)) (.b 8 (.l 8 3 12) (.l 8 12 4) (.l 8 3 12) (.l 8 12 4) (.l 8 3 12) (.l 8 12 4) (.l 8 3 12) (.l 8 12 4)) (.l 4 1 3) (.l 4 1 12) (.l 4 0 3) (.l 4 0 12) (.l 4 0 3) (.l 4 0 12)) (.l 1 3 12)) (.l 0 3 12) (.b 1 (.b 5 (.l 5 0 3) (.l 5 0 12) (.l 5 1 3) (.l 5 1 12) (.l 5 1 3) (.l 5 1 12) (.l 5 0 3) (.l 5 0 12)) (.l 1 3 12) (.b 4 (.b 9 (.l 9 4 12) (.b 8 (.l 8 3 12) (.l 8 3 9) (.l 8 3 12) (.l 8 3 9) (.l 8 3 12) (.l 8 3 9) (.l 8 3 12) (.l 8 3 9)) (.l 9 0 12) (.l 9 0 3) (.l 9 0 12) (.l 9 0 3) (.l 9 1 12) (.l 9 1 3)) (.b 8 (.l 8 3 12) (.l 8 12 4) (.l 8 3 12) (.l 8 12 4) (.l 8 3 12) (.l 8 12 4) (.l 8 3 12) (.l 8 12 4)) (.l 4 0 3) (.l 4 0 12) (.l 4 0 3) (.l 4 0 12) (.l 4 1 3) (.l 4 1 12)) (.l 1 3 12) (.b 4 (.b 9 (.l 9 4 12) (.b 8 (.l 8 3 12) (.l 8 3 9) (.l 8 3 12) (.l 8 3 9) (.l 8 3 12) (.l 8 3 9) (.l 8 3 12) (.l 8 3 9)) (.l 9 0 12) (.l 9 0 3) (.l 9 0 12) (.l 9 0 3) (.l 9 1 12) (.l 9 1 3)) (.b 8 (.l 8 3 12) (.l 8 12 4) (.l 8 3 12) (.l 8 12 4) (.l 8 3 12) (.l 8 12 4) (.l 8 3 12) (.l 8 12 4)) (.l 4 0 3) (.l 4 0 12) (.l 4 0 3) (.l 4 0 12) (.l 4 1 3) (.l 4 1 12)) (.l 1 3 12) (.b 6 (.l 6 1 3) (.l 6 1 12) (.l 6 0 3) (.l 6 0 12) (.l 6 0 3) (.l 6 0 12) (.l 6 1 3) (.l 6 1 12)) (.l 1 3 12)) (.l 0 3 12)

private lemma t13Cert3_1_0_valid :
    t13Cert3_1_0.check ((Assign13_3.empty.set 12 .c1).set 3 .c0) = true := by
  decide +kernel

private def t13Cert3_1_1 : Cert13_3 :=
  .b 4 (.l 4 12 3) (.b 9 (.l 9 4 3) (.l 9 12 4) (.l 9 4 3) (.l 9 12 4) (.l 9 4 3) (.l 9 12 4) (.l 9 4 3) (.l 9 12 4)) (.l 4 12 3) (.b 0 (.b 5 (.l 5 12 3) (.l 5 0 12) (.l 5 12 3) (.l 5 0 12) (.l 5 12 3) (.l 5 0 12) (.l 5 12 3) (.l 5 0 12)) (.b 5 (.l 5 12 3) (.l 5 3 0) (.l 5 12 3) (.l 5 3 0) (.l 5 12 3) (.l 5 3 0) (.l 5 12 3) (.l 5 3 0)) (.l 0 12 4) (.l 0 4 3) (.b 5 (.l 5 12 3) (.l 5 0 12) (.l 5 12 3) (.l 5 0 12) (.l 5 12 3) (.b 1 (.l 1 12 5) (.l 1 5 3) (.l 1 12 4) (.l 1 4 3) (.b 6 (.l 6 12 3) (.l 6 1 12) (.l 6 12 3) (.l 6 5 4) (.l 6 12 3) (.l 6 0 12) (.l 6 12 3) (.l 6 0 12)) (.l 1 0 12) (.l 1 12 4) (.l 1 4 3)) (.l 5 12 3) (.b 1 (.l 1 12 5) (.l 1 5 3) (.l 1 12 4) (.l 1 4 3) (.b 6 (.l 6 12 3) (.l 6 1 12) (.l 6 12 3) (.l 6 1 12) (.l 6 12 3) (.l 6 4 5) (.l 6 12 3) (.l 6 0 12)) (.l 1 0 12) (.l 1 12 4) (.l 1 4 3))) (.b 5 (.l 5 12 3) (.l 5 3 0) (.l 5 12 3) (.l 5 3 0) (.l 5 12 3) (.b 2 (.l 2 12 0) (.b 8 (.l 8 3 0) (.l 8 12 3) (.l 8 3 0) (.l 8 12 3) (.l 8 3 2) (.l 8 12 3) (.l 8 3 2) (.l 8 12 3)) (.l 2 12 4) (.l 2 4 3) (.l 2 12 5) (.l 2 5 3) (.l 2 12 4) (.l 2 4 3)) (.l 5 12 3) (.b 2 (.l 2 12 0) (.b 8 (.l 8 3 0) (.l 8 12 3) (.l 8 3 0) (.l 8 12 3) (.l 8 3 2) (.l 8 12 3) (.l 8 3 2) (.l 8 12 3)) (.l 2 12 4) (.l 2 4 3) (.l 2 12 5) (.l 2 5 3) (.l 2 12 4) (.l 2 4 3))) (.l 0 12 4) (.l 0 4 3)) (.l 4 12 3) (.b 0 (.b 5 (.l 5 12 3) (.l 5 0 12) (.l 5 12 3) (.l 5 0 12) (.l 5 12 3) (.l 5 0 12) (.l 5 12 3) (.l 5 0 12)) (.b 5 (.l 5 12 3) (.l 5 3 0) (.l 5 12 3) (.l 5 3 0) (.l 5 12 3) (.l 5 3 0) (.l 5 12 3) (.l 5 3 0)) (.b 5 (.l 5 12 3) (.l 5 0 12) (.l 5 12 3) (.b 1 (.l 1 12 5) (.l 1 5 3) (.b 6 (.l 6 12 3) (.l 6 1 12) (.l 6 12 3) (.l 6 0 12) (.l 6 12 3) (.l 6 5 4) (.l 6 12 3) (.l 6 0 12)) (.l 1 0 12) (.l 1 12 4) (.l 1 4 3) (.l 1 12 4) (.l 1 4 3)) (.l 5 12 3) (.l 5 0 12) (.l 5 12 3) (.b 1 (.l 1 12 5) (.l 1 5 3) (.b 6 (.l 6 12 3) (.l 6 1 12) (.l 6 12 3) (.l 6 4 5) (.l 6 12 3) (.l 6 1 12) (.l 6 12 3) (.l 6 0 12)) (.l 1 0 12) (.l 1 12 4) (.l 1 4 3) (.l 1 12 4) (.l 1 4 3))) (.b 5 (.l 5 12 3) (.l 5 3 0) (.l 5 12 3) (.b 2 (.l 2 12 0) (.b 8 (.l 8 3 0) (.l 8 12 3) (.l 8 3 2) (.l 8 12 3) (.l 8 3 0) (.l 8 12 3) (.l 8 3 2) (.l 8 12 3)) (.l 2 12 5) (.l 2 5 3) (.l 2 12 4) (.l 2 4 3) (.l 2 12 4) (.l 2 4 3)) (.l 5 12 3) (.l 5 3 0) (.l 5 12 3) (.b 2 (.l 2 12 0) (.b 8 (.l 8 3 0) (.l 8 12 3) (.l 8 3 2) (.l 8 12 3) (.l 8 3 0) (.l 8 12 3) (.l 8 3 2) (.l 8 12 3)) (.l 2 12 5) (.l 2 5 3) (.l 2 12 4) (.l 2 4 3) (.l 2 12 4) (.l 2 4 3))) (.l 0 12 4) (.l 0 4 3) (.l 0 12 4) (.l 0 4 3)) (.l 4 12 3) (.b 0 (.b 5 (.l 5 12 3) (.l 5 0 12) (.l 5 12 3) (.l 5 0 12) (.l 5 12 3) (.l 5 0 12) (.l 5 12 3) (.l 5 0 12)) (.b 5 (.l 5 12 3) (.l 5 3 0) (.l 5 12 3) (.l 5 3 0) (.l 5 12 3) (.l 5 3 0) (.l 5 12 3) (.l 5 3 0)) (.l 0 12 4) (.l 0 4 3) (.l 0 12 4) (.l 0 4 3) (.b 5 (.l 5 12 3) (.l 5 0 12) (.l 5 12 3) (.b 6 (.l 6 12 3) (.b 1 (.l 1 12 5) (.l 1 5 3) (.l 1 12 4) (.l 1 4 3) (.l 1 12 4) (.l 1 4 3) (.l 1 12 6) (.l 1 6 3)) (.l 6 12 3) (.l 6 0 12) (.l 6 12 3) (.l 6 0 12) (.l 6 12 3) (.l 6 4 5)) (.l 5 12 3) (.b 6 (.l 6 12 3) (.b 1 (.l 1 12 5) (.l 1 5 3) (.l 1 12 4) (.l 1 4 3) (.l 1 12 4) (.l 1 4 3) (.l 1 12 6) (.l 1 6 3)) (.l 6 12 3) (.l 6 0 12) (.l 6 12 3) (.l 6 0 12) (.l 6 12 3) (.l 6 4 5)) (.l 5 12 3) (.l 5 0 12)) (.b 1 (.l 1 12 0) (.b 5 (.l 5 12 3) (.l 5 3 0) (.l 5 12 3) (.l 5 3 1) (.l 5 12 3) (.l 5 3 1) (.l 5 12 3) (.l 5 3 0)) (.l 1 12 4) (.l 1 4 3) (.l 1 12 4) (.l 1 4 3) (.l 1 12 0) (.b 6 (.l 6 12 3) (.l 6 3 1) (.l 6 12 3) (.l 6 3 0) (.l 6 12 3) (.l 6 3 0) (.l 6 12 3) (.l 6 3 1))))

private lemma t13Cert3_1_1_valid :
    t13Cert3_1_1.check ((Assign13_3.empty.set 12 .c1).set 3 .c1) = true := by
  decide +kernel

private def t13Cert3_1_2 : Cert13_3 :=
  .b 0 (.b 5 (.l 5 0 3) (.l 5 0 12) (.b 1 (.b 6 (.l 6 1 3) (.l 6 1 12) (.l 6 5 0) (.l 6 3 12) (.l 6 1 3) (.l 6 1 12) (.l 6 5 0) (.l 6 3 12)) (.l 1 3 12) (.l 1 5 3) (.l 1 5 12) (.b 2 (.l 2 5 0) (.l 2 3 12) (.b 8 (.l 8 3 12) (.l 8 3 2) (.l 8 5 12) (.l 8 5 3) (.l 8 3 12) (.l 8 3 2) (.l 8 5 12) (.l 8 5 3)) (.b 6 (.l 6 12 2) (.l 6 1 12) (.l 6 5 0) (.l 6 3 12) (.l 6 12 2) (.b 10 (.l 10 12 6) (.l 10 6 2) (.l 10 12 2) (.l 10 3 12) (.l 10 1 3) (.l 10 1 12) (.l 10 12 2) (.l 10 3 12)) (.l 6 5 0) (.l 6 3 12)) (.l 2 5 0) (.l 2 3 12) (.l 2 1 3) (.l 2 1 12)) (.l 1 3 12) (.l 1 5 3) (.l 1 5 12)) (.l 5 3 12) (.l 5 0 3) (.l 5 0 12) (.b 1 (.b 6 (.l 6 1 3) (.l 6 1 12) (.l 6 5 0) (.l 6 3 12) (.l 6 5 3) (.l 6 5 12) (.b 2 (.l 2 5 0) (.l 2 3 12) (.b 8 (.l 8 3 12) (.l 8 3 2) (.l 8 5 12) (.l 8 5 3) (.l 8 3 12) (.l 8 3 2) (.l 8 2 12) (.b 10 (.b 4 (.l 4 5 3) (.l 4 5 12) (.b 9 (.l 9 4 12) (.l 9 8 2) (.l 9 3 12) (.l 9 3 8) (.l 9 5 12) (.l 9 5 3) (.l 9 3 12) (.l 9 3 10)) (.l 4 3 12) (.l 4 8 2) (.l 4 10 12) (.l 4 3 8) (.l 4 3 12)) (.l 10 2 12) (.l 10 3 2) (.l 10 3 12) (.l 10 5 3) (.l 10 5 12) (.l 10 3 2) (.l 10 3 12))) (.b 4 (.l 4 12 2) (.l 4 5 12) (.b 9 (.l 9 4 12) (.l 9 4 3) (.l 9 3 12) (.l 9 12 2) (.l 9 5 12) (.l 9 5 3) (.l 9 3 12) (.l 9 12 2)) (.l 4 3 12) (.l 4 12 2) (.b 9 (.l 9 4 2) (.l 9 12 4) (.l 9 3 12) (.l 9 12 2) (.l 9 5 12) (.l 9 5 3) (.l 9 3 12) (.l 9 12 2)) (.l 4 5 0) (.l 4 3 12)) (.b 4 (.l 4 5 3) (.l 4 5 12) (.b 9 (.l 9 4 12) (.l 9 4 3) (.l 9 3 12) (.l 9 5 0) (.l 9 5 12) (.l 9 5 3) (.l 9 3 12) (.l 9 2 4)) (.l 4 3 12) (.l 4 2 3) (.l 4 2 12) (.l 4 5 0) (.l 4 3 12)) (.l 2 3 12) (.l 2 5 3) (.l 2 5 12)) (.l 6 3 12)) (.l 1 3 12) (.l 1 5 3) (.l 1 5 12) (.l 1 5 0) (.l 1 3 12) (.b 2 (.l 2 3 1) (.l 2 3 12) (.b 8 (.l 8 3 12) (.l 8 3 1) (.l 8 5 12) (.l 8 5 3) (.l 8 3 12) (.l 8 3 2) (.l 8 2 12) (.l 8 2 1)) (.l 2 1 12) (.b 8 (.l 8 3 12) (.l 8 3 1) (.l 8 5 12) (.l 8 5 3) (.l 8 3 12) (.l 8 5 0) (.l 8 2 12) (.l 8 2 3)) (.l 2 3 12) (.l 2 5 3) (.l 2 5 12)) (.b 7 (.l 7 12 1) (.b 11 (.l 11 12 1) (.l 11 3 12) (.l 11 12 7) (.l 11 7 1) (.l 11 12 7) (.l 11 3 12) (.l 11 12 1) (.l 11 5 12)) (.l 7 5 0) (.l 7 3 12) (.l 7 5 3) (.l 7 5 12) (.l 7 12 1) (.l 7 3 12))) (.l 5 3 12)) (.l 0 3 12) (.b 1 (.l 1 3 0) (.l 1 3 12) (.b 6 (.l 6 1 0) (.l 6 1 12) (.l 6 3 1) (.l 6 3 12) (.l 6 1 0) (.l 6 1 12) (.l 6 3 1) (.l 6 3 12)) (.l 1 0 12) (.l 1 3 0) (.l 1 3 12) (.b 2 (.l 2 3 0) (.l 2 3 12) (.b 10 (.l 10 2 0) (.l 10 2 12) (.l 10 3 2) (.l 10 3 12) (.l 10 1 0) (.l 10 1 12) (.l 10 3 1) (.l 10 3 12)) (.l 2 0 12) (.l 2 3 0) (.l 2 3 12) (.b 6 (.l 6 1 0) (.l 6 1 12) (.l 6 3 1) (.l 6 3 12) (.l 6 2 0) (.l 6 2 12) (.l 6 3 2) (.l 6 3 12)) (.l 2 0 12)) (.l 1 0 12)) (.b 1 (.l 1 12 0) (.l 1 3 12) (.b 6 (.l 6 12 0) (.l 6 1 12) (.l 6 3 1) (.l 6 3 12) (.l 6 12 0) (.l 6 1 12) (.l 6 3 1) (.l 6 3 12)) (.b 6 (.l 6 12 0) (.l 6 0 1) (.l 6 12 1) (.l 6 3 12) (.l 6 12 0) (.l 6 0 1) (.l 6 12 1) (.l 6 3 12)) (.l 1 12 0) (.l 1 3 12) (.b 4 (.l 4 12 0) (.b 5 (.l 5 12 4) (.l 5 1 12) (.l 5 12 0) (.l 5 3 12) (.l 5 12 4) (.l 5 4 0) (.l 5 12 0) (.l 5 3 12)) (.b 9 (.l 9 4 12) (.l 9 4 3) (.l 9 3 12) (.l 9 12 0) (.l 9 1 12) (.l 9 4 3) (.l 9 3 12) (.l 9 12 0)) (.l 4 3 12) (.l 4 12 0) (.l 4 1 12) (.l 4 3 1) (.l 4 3 12)) (.b 4 (.l 4 12 0) (.b 5 (.l 5 12 4) (.l 5 4 0) (.l 5 12 0) (.l 5 3 12) (.l 5 12 1) (.l 5 4 0) (.l 5 12 0) (.l 5 3 12)) (.b 9 (.l 9 4 12) (.l 9 4 3) (.l 9 3 12) (.l 9 12 0) (.l 9 4 12) (.l 9 12 1) (.l 9 3 12) (.l 9 12 0)) (.l 4 3 12) (.l 4 12 0) (.l 4 0 1) (.l 4 12 1) (.l 4 3 12))) (.b 1 (.b 5 (.l 5 0 3) (.l 5 0 12) (.b 4 (.l 4 5 3) (.l 4 5 12) (.b 9 (.l 9 4 12) (.l 9 4 3) (.l 9 3 12) (.l 9 5 0) (.l 9 0 12) (.l 9 0 3) (.l 9 3 12) (.l 9 0 1)) (.l 4 3 12) (.l 4 0 3) (.l 4 0 12) (.l 4 0 1) (.l 4 3 12)) (.l 5 3 12) (.l 5 1 3) (.l 5 1 12) (.b 4 (.l 4 5 3) (.l 4 5 12) (.b 9 (.l 9 4 12) (.l 9 4 3) (.l 9 3 12) (.l 9 5 1) (.l 9 0 12) (.l 9 0 3) (.l 9 3 12) (.l 9 0 1)) (.l 4 3 12) (.l 4 0 3) (.l 4 0 12) (.l 4 0 1) (.l 4 3 12)) (.l 5 3 12)) (.l 1 3 12) (.b 2 (.l 2 3 1) (.l 2 3 12) (.b 10 (.l 10 2 1) (.l 10 2 12) (.l 10 3 2) (.l 10 3 12) (.l 10 0 3) (.l 10 0 12) (.l 10 3 2) (.l 10 3 12)) (.l 2 1 12) (.l 2 3 1) (.l 2 3 12) (.l 2 0 3) (.l 2 0 12)) (.b 2 (.l 2 12 1) (.l 2 3 12) (.b 8 (.l 8 3 12) (.l 8 3 2) (.l 8 2 12) (.l 8 12 1) (.l 8 3 12) (.l 8 3 2) (.l 8 0 12) (.l 8 12 1)) (.b 10 (.l 10 12 1) (.l 10 1 2) (.l 10 12 2) (.l 10 3 12) (.l 10 12 1) (.l 10 0 12) (.l 10 12 2) (.l 10 3 12)) (.l 2 12 1) (.l 2 3 12) (.l 2 0 3) (.l 2 0 12)) (.b 6 (.l 6 1 3) (.l 6 1 12) (.l 6 1 0) (.l 6 3 12) (.l 6 0 3) (.l 6 0 12) (.b 2 (.l 2 6 0) (.l 2 3 12) (.b 8 (.l 8 3 12) (.l 8 3 2) (.l 8 6 12) (.l 8 6 3) (.l 8 3 12) (.l 8 3 2) (.l 8 0 12) (.l 8 0 3)) (.b 5 (.l 5 12 2) (.l 5 0 12) (.l 5 1 6) (.l 5 3 12) (.l 5 12 2) (.b 10 (.l 10 12 5) (.l 10 5 2) (.l 10 12 2) (.l 10 3 12) (.l 10 0 3) (.l 10 0 12) (.l 10 12 2) (.l 10 3 12)) (.l 5 6 0) (.l 5 3 12)) (.l 2 1 6) (.l 2 3 12) (.l 2 0 3) (.l 2 0 12)) (.l 6 3 12)) (.l 1 3 12) (.l 1 0 3) (.l 1 0 12)) (.l 0 3 12) (.b 1 (.l 1 3 0) (.l 1 3 12) (.b 2 (.l 2 3 0) (.l 2 3 12) (.b 10 (.l 10 2 0) (.l 10 2 12) (.l 10 3 2) (.l 10 3 12) (.l 10 2 1) (.l 10 0 12) (.l 10 3 0) (.l 10 3 12)) (.l 2 0 12) (.l 2 3 1) (.l 2 3 12) (.l 2 1 0) (.l 2 1 12)) (.l 1 0 12) (.b 2 (.l 2 3 0) (.l 2 3 12) (.b 10 (.l 10 2 0) (.l 10 2 12) (.l 10 3 2) (.l 10 3 12) (.l 10 1 3) (.l 10 0 12) (.l 10 3 0) (.l 10 3 12)) (.l 2 0 12) (.b 5 (.l 5 1 3) (.l 5 0 12) (.l 5 3 0) (.l 5 3 12) (.l 5 2 3) (.l 5 2 12) (.l 5 2 1) (.l 5 3 12)) (.l 2 3 12) (.l 2 1 3) (.l 2 1 12)) (.l 1 3 12) (.b 6 (.b 2 (.l 2 3 0) (.l 2 3 12) (.b 8 (.l 8 3 12) (.l 8 3 0) (.l 8 0 12) (.l 8 0 6) (.l 8 3 12) (.l 8 3 6) (.l 8 2 12) (.l 8 2 0)) (.l 2 0 12) (.b 8 (.l 8 3 12) (.l 8 3 0) (.l 8 0 12) (.l 8 0 6) (.l 8 3 12) (.l 8 3 6) (.l 8 2 12) (.l 8 2 3)) (.l 2 3 12) (.l 2 6 1) (.l 2 6 12)) (.l 6 1 12) (.l 6 3 1) (.l 6 3 12) (.l 6 0 1) (.l 6 0 12) (.l 6 3 0) (.l 6 3 12)) (.b 6 (.b 7 (.l 7 12 1) (.b 11 (.l 11 12 1) (.l 11 3 12) (.l 11 12 7) (.l 11 0 12) (.l 11 12 7) (.l 11 3 12) (.l 11 12 1) (.l 11 6 12)) (.l 7 3 6) (.l 7 3 12) (.l 7 0 6) (.l 7 0 12) (.l 7 12 1) (.l 7 3 12)) (.b 7 (.l 7 12 1) (.b 11 (.l 11 12 1) (.l 11 3 12) (.l 11 12 7) (.l 11 0 12) (.l 11 12 7) (.l 11 3 12) (.l 11 12 1) (.l 11 1 6)) (.l 7 12 6) (.l 7 3 12) (.l 7 12 6) (.l 7 0 12) (.l 7 12 1) (.l 7 3 12)) (.l 6 12 1) (.l 6 3 12) (.l 6 12 1) (.l 6 0 12) (.l 6 3 0) (.l 6 3 12))) (.b 1 (.l 1 12 0) (.l 1 3 12) (.b 2 (.l 2 12 0) (.l 2 3 12) (.b 10 (.l 10 12 0) (.l 10 2 12) (.l 10 3 2) (.l 10 3 12) (.l 10 2 1) (.l 10 2 12) (.l 10 12 0) (.l 10 3 12)) (.l 2 1 12) (.l 2 3 1) (.l 2 3 12) (.l 2 12 0) (.l 2 1 12)) (.b 2 (.l 2 12 0) (.l 2 3 12) (.b 8 (.l 8 3 12) (.l 8 3 2) (.l 8 2 12) (.l 8 12 0) (.l 8 3 12) (.l 8 12 0) (.l 8 2 12) (.l 8 12 1)) (.b 10 (.l 10 12 0) (.l 10 0 2) (.l 10 12 2) (.l 10 3 12) (.l 10 12 1) (.l 10 1 2) (.l 10 12 0) (.l 10 3 12)) (.l 2 12 1) (.l 2 3 12) (.l 2 12 0) (.l 2 0 1)) (.b 4 (.l 4 12 0) (.b 6 (.l 6 12 0) (.l 6 1 12) (.l 6 12 4) (.l 6 3 12) (.l 6 12 4) (.l 6 4 0) (.l 6 12 0) (.l 6 3 12)) (.b 9 (.l 9 4 12) (.l 9 4 3) (.l 9 3 12) (.l 9 12 0) (.l 9 1 12) (.l 9 12 0) (.l 9 3 12) (.l 9 1 4)) (.l 4 3 12) (.l 4 1 3) (.l 4 1 12) (.l 4 12 0) (.l 4 3 12)) (.l 1 3 12) (.l 1 12 0) (.b 6 (.l 6 12 0) (.b 7 (.l 7 12 0) (.b 11 (.l 11 12 0) (.l 11 3 12) (.l 11 12 7) (.l 11 7 0) (.l 11 12 7) (.l 11 3 12) (.l 11 12 0) (.l 11 1 6)) (.l 7 12 6) (.l 7 3 12) (.l 7 12 6) (.l 7 6 0) (.l 7 12 0) (.l 7 3 12)) (.l 6 12 1) (.l 6 3 12) (.l 6 12 1) (.l 6 1 0) (.l 6 12 0) (.l 6 3 12)))

private lemma t13Cert3_1_2_valid :
    t13Cert3_1_2.check ((Assign13_3.empty.set 12 .c1).set 3 .c2) = true := by
  decide +kernel

private def t13Cert3_1_3 : Cert13_3 :=
  .b 0 (.b 5 (.l 5 12 3) (.l 5 0 12) (.b 2 (.l 2 5 0) (.l 2 5 12) (.l 2 12 3) (.b 6 (.l 6 12 3) (.b 1 (.l 1 12 6) (.l 1 6 3) (.l 1 12 3) (.l 1 5 12) (.l 1 12 6) (.l 1 6 3) (.l 1 12 3) (.l 1 5 12)) (.l 6 5 0) (.l 6 5 12) (.l 6 12 3) (.b 8 (.b 1 (.l 1 12 6) (.l 1 6 3) (.l 1 12 3) (.l 1 5 12) (.b 10 (.l 10 12 3) (.l 10 6 2) (.l 10 12 2) (.l 10 5 12) (.l 10 12 3) (.l 10 1 12) (.l 10 12 2) (.l 10 5 12)) (.l 1 8 3) (.l 1 12 3) (.l 1 5 12)) (.l 8 12 3) (.l 8 5 12) (.l 8 12 2) (.l 8 6 2) (.l 8 12 3) (.l 8 5 12) (.l 8 12 2)) (.l 6 5 0) (.l 6 5 12)) (.l 2 5 0) (.l 2 5 12) (.l 2 12 3) (.b 1 (.b 6 (.l 6 12 3) (.l 6 1 12) (.l 6 5 0) (.l 6 5 12) (.l 6 12 3) (.l 6 1 12) (.l 6 12 2) (.l 6 5 12)) (.b 6 (.l 6 12 3) (.l 6 3 1) (.l 6 5 0) (.l 6 5 12) (.l 6 12 3) (.l 6 3 1) (.l 6 12 2) (.l 6 5 12)) (.l 1 12 3) (.l 1 5 12) (.l 1 12 2) (.l 1 2 3) (.l 1 12 3) (.l 1 5 12))) (.l 5 0 12) (.l 5 12 3) (.l 5 0 12) (.b 1 (.b 6 (.l 6 12 3) (.l 6 1 12) (.l 6 5 0) (.l 6 5 12) (.l 6 12 3) (.l 6 5 12) (.b 2 (.l 2 5 0) (.l 2 5 12) (.l 2 12 3) (.b 8 (.b 4 (.l 4 12 3) (.l 4 5 12) (.l 4 12 8) (.b 9 (.b 10 (.l 10 12 3) (.b 7 (.l 7 12 3) (.l 7 2 10) (.l 7 5 0) (.l 7 5 12) (.l 7 12 3) (.l 7 5 12) (.b 11 (.l 11 12 10) (.l 11 5 12) (.l 11 12 3) (.l 11 7 12) (.l 11 12 10) (.l 11 8 3) (.l 11 12 3) (.l 11 5 12)) (.l 7 8 3)) (.l 10 12 2) (.l 10 5 12) (.l 10 12 3) (.l 10 5 12) (.l 10 12 2) (.l 10 2 3)) (.l 9 12 8) (.l 9 3 4) (.l 9 12 3) (.l 9 5 12) (.l 9 12 8) (.l 9 3 4) (.l 9 12 3)) (.l 4 12 3) (.l 4 2 8) (.l 4 12 8) (.l 4 5 12)) (.l 8 12 3) (.l 8 5 12) (.l 8 12 2) (.l 8 5 12) (.l 8 12 3) (.l 8 2 3) (.l 8 12 2)) (.b 4 (.l 4 12 3) (.l 4 5 12) (.b 8 (.l 8 4 12) (.l 8 12 3) (.l 8 5 12) (.l 8 5 0) (.l 8 5 12) (.l 8 12 3) (.l 8 2 12) (.l 8 2 4)) (.b 9 (.b 10 (.l 10 12 3) (.l 10 2 12) (.l 10 5 0) (.l 10 5 12) (.l 10 12 3) (.l 10 5 12) (.b 7 (.l 7 12 3) (.l 7 10 12) (.l 7 5 0) (.l 7 5 12) (.l 7 12 3) (.l 7 5 12) (.b 11 (.l 11 5 0) (.l 11 5 12) (.l 11 12 3) (.l 11 2 12) (.l 11 7 2) (.l 11 9 4) (.l 11 12 3) (.l 11 5 12)) (.l 7 2 12)) (.l 10 9 4)) (.l 9 12 4) (.l 9 3 4) (.l 9 12 3) (.l 9 5 12) (.l 9 12 4) (.l 9 3 4) (.l 9 12 3)) (.l 4 12 3) (.l 4 2 12) (.l 4 5 0) (.l 4 5 12)) (.b 4 (.l 4 12 3) (.l 4 5 12) (.l 4 12 2) (.b 9 (.l 9 4 2) (.l 9 12 4) (.l 9 3 2) (.l 9 12 3) (.l 9 5 12) (.l 9 12 2) (.l 9 3 4) (.l 9 12 3)) (.l 4 12 3) (.l 4 3 2) (.l 4 5 0) (.l 4 5 12)) (.l 2 12 3) (.l 2 5 12)) (.l 6 1 12)) (.b 2 (.l 2 12 1) (.l 2 5 12) (.l 2 12 3) (.b 8 (.l 8 3 1) (.l 8 12 3) (.l 8 5 12) (.l 8 12 2) (.l 8 3 1) (.l 8 12 3) (.l 8 2 3) (.l 8 12 2)) (.l 2 12 1) (.b 8 (.l 8 3 1) (.l 8 12 3) (.l 8 5 12) (.l 8 5 0) (.l 8 3 1) (.l 8 12 3) (.l 8 2 1) (.l 8 12 2)) (.l 2 12 3) (.l 2 5 12)) (.l 1 12 3) (.l 1 5 12) (.l 1 5 0) (.l 1 5 12) (.l 1 12 3) (.b 7 (.l 7 12 3) (.b 11 (.l 11 12 1) (.l 11 5 12) (.l 11 12 3) (.l 11 7 1) (.l 11 12 7) (.l 11 7 3) (.l 11 12 3) (.l 11 5 12)) (.l 7 5 0) (.l 7 5 12) (.l 7 12 3) (.l 7 5 12) (.l 7 12 1) (.l 7 1 3))) (.l 5 0 12)) (.b 1 (.l 1 12 0) (.b 6 (.l 6 12 3) (.l 6 3 1) (.l 6 12 0) (.b 5 (.l 5 12 3) (.l 5 3 0) (.l 5 12 6) (.l 5 6 0) (.l 5 12 3) (.l 5 3 0) (.l 5 12 6) (.l 5 6 0)) (.l 6 12 3) (.l 6 3 1) (.l 6 12 0) (.b 2 (.l 2 12 0) (.l 2 1 6) (.l 2 12 3) (.b 8 (.l 8 3 0) (.l 8 12 3) (.l 8 6 0) (.l 8 12 6) (.l 8 3 0) (.l 8 12 3) (.l 8 2 3) (.l 8 12 2)) (.l 2 12 0) (.b 8 (.l 8 3 0) (.l 8 12 3) (.l 8 6 0) (.l 8 12 6) (.l 8 3 0) (.l 8 12 3) (.l 8 2 0) (.l 8 12 2)) (.l 2 12 3) (.l 2 3 6))) (.l 1 12 3) (.b 5 (.l 5 12 3) (.l 5 3 0) (.l 5 12 1) (.l 5 1 3) (.l 5 12 3) (.l 5 3 0) (.l 5 12 1) (.l 5 1 3)) (.l 1 12 0) (.b 5 (.l 5 12 3) (.l 5 3 0) (.b 2 (.l 2 12 0) (.l 2 5 12) (.l 2 12 3) (.b 8 (.l 8 3 0) (.l 8 12 3) (.l 8 5 12) (.l 8 12 2) (.l 8 3 0) (.l 8 12 3) (.l 8 1 0) (.l 8 12 1)) (.l 2 12 0) (.l 2 5 12) (.l 2 12 3) (.l 2 3 1)) (.b 2 (.l 2 12 0) (.l 2 0 5) (.l 2 12 3) (.b 8 (.l 8 3 0) (.l 8 12 3) (.l 8 2 3) (.l 8 12 5) (.l 8 3 0) (.l 8 12 3) (.l 8 1 0) (.l 8 12 1)) (.l 2 12 0) (.l 2 0 5) (.l 2 12 3) (.l 2 3 1)) (.l 5 12 3) (.l 5 3 0) (.l 5 12 1) (.l 5 1 0)) (.l 1 12 3) (.b 5 (.l 5 12 3) (.l 5 3 0) (.l 5 12 1) (.l 5 1 3) (.l 5 12 3) (.l 5 3 0) (.b 7 (.l 7 12 3) (.b 11 (.l 11 12 0) (.l 11 1 3) (.l 11 12 3) (.l 11 7 1) (.l 11 12 0) (.l 11 7 3) (.l 11 12 3) (.l 11 5 12)) (.l 7 12 0) (.l 7 5 12) (.l 7 12 3) (.l 7 5 12) (.l 7 12 0) (.l 7 1 3)) (.b 7 (.l 7 12 3) (.b 11 (.l 11 12 0) (.l 11 0 5) (.l 11 12 3) (.l 11 7 1) (.l 11 12 0) (.l 11 7 3) (.l 11 12 3) (.l 11 3 5)) (.l 7 12 0) (.l 7 0 5) (.l 7 12 3) (.l 7 3 5) (.l 7 12 0) (.l 7 1 3)))) (.l 0 12 3) (.b 1 (.l 1 12 0) (.l 1 0 3) (.l 1 12 3) (.b 6 (.l 6 12 3) (.l 6 0 1) (.l 6 12 1) (.l 6 1 3) (.l 6 12 3) (.l 6 0 1) (.l 6 12 1) (.l 6 1 3)) (.l 1 12 0) (.l 1 0 3) (.l 1 12 3) (.b 2 (.l 2 12 0) (.l 2 0 3) (.l 2 12 3) (.b 10 (.l 10 12 3) (.l 10 0 2) (.l 10 12 2) (.l 10 2 3) (.l 10 12 3) (.l 10 0 1) (.l 10 12 1) (.l 10 1 3)) (.l 2 12 0) (.l 2 0 3) (.l 2 12 3) (.b 6 (.l 6 12 3) (.l 6 0 1) (.l 6 12 1) (.l 6 1 3) (.l 6 12 3) (.l 6 0 2) (.l 6 12 2) (.l 6 2 3)))) (.b 1 (.b 5 (.l 5 12 3) (.l 5 0 12) (.b 2 (.l 2 5 0) (.l 2 5 12) (.l 2 12 3) (.b 6 (.l 6 12 3) (.l 6 1 12) (.l 6 5 0) (.l 6 1 12) (.l 6 12 3) (.l 6 0 12) (.b 7 (.l 7 12 3) (.b 10 (.l 10 12 3) (.l 10 7 2) (.l 10 12 2) (.l 10 5 12) (.l 10 12 3) (.l 10 0 12) (.l 10 12 2) (.l 10 0 12)) (.l 7 5 0) (.l 7 5 12) (.l 7 12 3) (.l 7 0 12) (.l 7 0 1) (.l 7 0 12)) (.l 6 0 12)) (.l 2 0 1) (.l 2 0 12) (.l 2 12 3) (.l 2 0 12)) (.l 5 0 12) (.l 5 12 3) (.l 5 1 12) (.b 2 (.l 2 5 1) (.l 2 5 12) (.l 2 12 3) (.b 6 (.l 6 12 3) (.l 6 1 12) (.b 7 (.l 7 12 3) (.b 10 (.l 10 12 3) (.l 10 7 2) (.l 10 12 2) (.l 10 5 12) (.l 10 12 3) (.l 10 0 12) (.l 10 12 2) (.l 10 0 12)) (.l 7 5 1) (.l 7 5 12) (.l 7 12 3) (.l 7 0 12) (.l 7 0 1) (.l 7 0 12)) (.l 6 1 12) (.l 6 12 3) (.l 6 0 12) (.l 6 0 5) (.l 6 0 12)) (.l 2 0 1) (.l 2 0 12) (.l 2 12 3) (.l 2 0 12)) (.l 5 1 12)) (.b 2 (.l 2 12 1) (.b 5 (.l 5 12 3) (.l 5 3 1) (.l 5 12 2) (.l 5 0 12) (.l 5 12 3) (.l 5 3 1) (.l 5 12 2) (.l 5 2 1)) (.l 2 12 3) (.b 8 (.l 8 3 1) (.l 8 12 3) (.l 8 2 3) (.l 8 12 2) (.l 8 3 1) (.l 8 12 3) (.l 8 0 12) (.l 8 12 2)) (.l 2 12 1) (.l 2 0 12) (.l 2 12 3) (.l 2 0 12)) (.l 1 12 3) (.b 2 (.l 2 12 1) (.l 2 1 3) (.l 2 12 3) (.b 10 (.l 10 12 3) (.l 10 1 2) (.l 10 12 2) (.l 10 2 3) (.l 10 12 3) (.l 10 0 12) (.l 10 12 2) (.l 10 0 12)) (.l 2 12 1) (.l 2 0 12) (.l 2 12 3) (.l 2 0 12)) (.b 6 (.l 6 12 3) (.l 6 1 12) (.l 6 1 0) (.l 6 1 12) (.l 6 12 3) (.l 6 0 12) (.b 2 (.l 2 6 0) (.l 2 6 12) (.l 2 12 3) (.b 5 (.l 5 12 3) (.l 5 0 12) (.l 5 1 6) (.l 5 0 12) (.l 5 12 3) (.b 10 (.l 10 12 3) (.l 10 5 2) (.l 10 12 2) (.l 10 6 12) (.l 10 12 3) (.l 10 0 12) (.l 10 12 2) (.l 10 0 12)) (.l 5 6 0) (.l 5 6 12)) (.l 2 1 6) (.l 2 0 12) (.l 2 12 3) (.l 2 0 12)) (.l 6 0 12)) (.l 1 0 12) (.l 1 12 3) (.l 1 0 12)) (.b 1 (.l 1 12 0) (.b 2 (.l 2 12 0) (.b 5 (.l 5 12 3) (.l 5 3 0) (.l 5 12 2) (.l 5 2 0) (.l 5 12 3) (.l 5 3 1) (.l 5 12 0) (.l 5 2 1)) (.l 2 12 3) (.b 8 (.l 8 3 0) (.l 8 12 3) (.l 8 2 3) (.l 8 12 2) (.l 8 3 1) (.l 8 12 3) (.l 8 2 3) (.l 8 12 0)) (.l 2 12 1) (.l 2 1 0) (.l 2 12 3) (.l 2 3 0)) (.l 1 12 3) (.b 2 (.l 2 12 0) (.l 2 1 3) (.l 2 12 3) (.b 10 (.l 10 12 3) (.l 10 1 2) (.l 10 12 0) (.l 10 2 3) (.l 10 12 3) (.l 10 3 0) (.l 10 12 2) (.l 10 2 3)) (.l 2 12 1) (.l 2 1 3) (.l 2 12 3) (.l 2 3 0)) (.b 6 (.l 6 12 3) (.l 6 1 12) (.l 6 12 0) (.l 6 1 12) (.l 6 12 3) (.l 6 3 0) (.b 2 (.l 2 12 0) (.l 2 6 12) (.l 2 12 3) (.b 8 (.l 8 3 0) (.l 8 12 3) (.l 8 6 12) (.l 8 12 2) (.l 8 1 12) (.l 8 12 3) (.l 8 1 12) (.l 8 12 0)) (.l 2 1 6) (.l 2 1 12) (.l 2 12 3) (.l 2 3 0)) (.b 2 (.l 2 12 0) (.l 2 0 6) (.l 2 12 3) (.b 8 (.l 8 3 0) (.l 8 12 3) (.l 8 2 3) (.l 8 12 6) (.l 8 1 12) (.l 8 12 3) (.l 8 0 6) (.l 8 12 0)) (.l 2 12 6) (.l 2 1 12) (.l 2 12 3) (.l 2 3 0))) (.b 6 (.l 6 12 3) (.l 6 3 1) (.l 6 12 0) (.l 6 0 1) (.l 6 12 3) (.l 6 3 0) (.l 6 12 1) (.b 2 (.l 2 12 0) (.l 2 0 6) (.l 2 12 3) (.b 5 (.l 5 12 3) (.l 5 3 0) (.l 5 12 6) (.l 5 6 1) (.l 5 12 3) (.b 8 (.l 8 3 0) (.l 8 12 3) (.l 8 6 1) (.l 8 12 6) (.l 8 5 2) (.l 8 12 3) (.l 8 0 6) (.l 8 12 0)) (.l 5 12 0) (.l 5 0 6)) (.l 2 12 6) (.l 2 6 1) (.l 2 12 3) (.l 2 3 0))) (.l 1 12 3) (.l 1 3 0)) (.l 0 12 3) (.b 1 (.l 1 12 0) (.l 1 0 3) (.l 1 12 3) (.b 2 (.l 2 12 0) (.l 2 0 3) (.l 2 12 3) (.b 10 (.l 10 12 3) (.l 10 0 2) (.l 10 12 2) (.l 10 2 3) (.l 10 12 3) (.l 10 1 2) (.l 10 12 0) (.l 10 0 3)) (.l 2 12 1) (.l 2 1 3) (.l 2 12 3) (.l 2 0 1)) (.b 2 (.l 2 12 0) (.l 2 0 3) (.l 2 12 3) (.b 10 (.l 10 12 3) (.l 10 0 2) (.l 10 12 2) (.l 10 2 3) (.l 10 12 3) (.l 10 1 12) (.l 10 12 0) (.l 10 0 3)) (.b 5 (.l 5 12 3) (.l 5 1 12) (.l 5 12 0) (.l 5 0 3) (.l 5 12 3) (.l 5 2 12) (.l 5 2 1) (.l 5 2 12)) (.l 2 1 12) (.l 2 12 3) (.l 2 1 12)) (.b 4 (.l 4 12 3) (.b 6 (.l 6 12 3) (.l 6 3 1) (.l 6 12 4) (.l 6 4 3) (.l 6 12 3) (.l 6 4 0) (.l 6 12 0) (.l 6 0 3)) (.l 4 12 1) (.b 9 (.l 9 4 1) (.l 9 12 4) (.l 9 3 1) (.l 9 12 3) (.l 9 0 3) (.l 9 12 0) (.l 9 3 4) (.l 9 12 3)) (.l 4 12 3) (.l 4 3 1) (.l 4 12 0) (.l 4 0 3)) (.l 1 12 3) (.b 6 (.l 6 12 3) (.b 7 (.l 7 12 3) (.b 11 (.l 11 12 0) (.l 11 0 3) (.l 11 12 3) (.l 11 7 0) (.l 11 12 7) (.l 11 7 3) (.l 11 12 3) (.l 11 1 6)) (.l 7 12 6) (.l 7 6 3) (.l 7 12 3) (.l 7 6 0) (.l 7 12 0) (.l 7 0 3)) (.l 6 12 1) (.l 6 1 3) (.l 6 12 3) (.l 6 1 0) (.l 6 12 0) (.l 6 0 3)))

private lemma t13Cert3_1_3_valid :
    t13Cert3_1_3.check ((Assign13_3.empty.set 12 .c1).set 3 .c3) = true := by
  decide +kernel

private def t13Cert3_1_6 : Cert13_3 :=
  .b 0 (.b 5 (.l 5 0 3) (.l 5 0 12) (.b 1 (.b 6 (.l 6 1 3) (.l 6 1 12) (.l 6 5 0) (.l 6 3 12) (.b 2 (.l 2 5 0) (.l 2 3 12) (.l 2 6 3) (.l 2 6 12) (.l 2 5 3) (.l 2 5 12) (.b 10 (.l 10 2 3) (.l 10 2 12) (.l 10 5 0) (.l 10 3 12) (.l 10 6 1) (.l 10 3 12) (.l 10 5 3) (.l 10 5 12)) (.l 2 3 12)) (.l 6 3 12) (.l 6 5 3) (.l 6 5 12)) (.l 1 3 12) (.l 1 5 3) (.l 1 5 12) (.b 4 (.l 4 5 3) (.l 4 5 12) (.l 4 3 1) (.l 4 3 12) (.l 4 5 0) (.l 4 3 12) (.b 9 (.l 9 4 12) (.l 9 4 1) (.l 9 3 12) (.l 9 3 1) (.l 9 3 12) (.l 9 3 4) (.l 9 5 12) (.l 9 5 3)) (.l 4 1 12)) (.b 2 (.l 2 12 1) (.l 2 3 12) (.l 2 12 1) (.b 6 (.l 6 12 2) (.l 6 2 1) (.l 6 5 0) (.l 6 3 12) (.l 6 12 1) (.l 6 3 12) (.l 6 12 1) (.l 6 5 12)) (.l 2 5 3) (.l 2 5 12) (.b 8 (.l 8 3 12) (.b 4 (.l 4 12 1) (.l 4 5 12) (.l 4 12 1) (.l 4 3 12) (.l 4 5 0) (.l 4 3 12) (.b 9 (.l 9 4 12) (.l 9 8 3) (.l 9 3 12) (.l 9 3 4) (.l 9 3 12) (.l 9 12 1) (.l 9 5 12) (.l 9 12 1)) (.l 4 8 12)) (.l 8 5 12) (.l 8 5 3) (.l 8 2 12) (.l 8 12 1) (.l 8 3 12) (.l 8 12 1)) (.l 2 3 12)) (.l 1 5 0) (.l 1 3 12)) (.l 5 3 12) (.b 1 (.b 6 (.l 6 1 3) (.l 6 1 12) (.b 2 (.l 2 5 0) (.l 2 3 12) (.l 2 5 3) (.l 2 5 12) (.l 2 6 3) (.l 2 6 12) (.b 10 (.l 10 2 3) (.l 10 2 12) (.l 10 6 1) (.l 10 3 12) (.l 10 5 0) (.l 10 3 12) (.l 10 5 3) (.l 10 5 12)) (.l 2 3 12)) (.l 6 3 12) (.l 6 5 0) (.l 6 3 12) (.l 6 5 3) (.l 6 5 12)) (.l 1 3 12) (.b 4 (.l 4 5 3) (.l 4 5 12) (.l 4 5 0) (.l 4 3 12) (.l 4 3 1) (.l 4 3 12) (.b 9 (.l 9 4 12) (.l 9 4 1) (.l 9 3 12) (.l 9 3 4) (.l 9 3 12) (.l 9 3 1) (.l 9 5 12) (.l 9 5 3)) (.l 4 1 12)) (.b 2 (.l 2 12 1) (.l 2 3 12) (.l 2 5 3) (.l 2 5 12) (.l 2 12 1) (.b 6 (.l 6 12 2) (.l 6 2 1) (.l 6 12 1) (.l 6 3 12) (.l 6 5 0) (.l 6 3 12) (.l 6 12 1) (.l 6 5 12)) (.b 8 (.l 8 3 12) (.b 4 (.l 4 12 1) (.l 4 5 12) (.l 4 5 0) (.l 4 3 12) (.l 4 12 1) (.l 4 3 12) (.b 9 (.l 9 4 12) (.l 9 8 3) (.l 9 3 12) (.l 9 12 1) (.l 9 3 12) (.l 9 3 4) (.l 9 5 12) (.l 9 12 1)) (.l 4 8 12)) (.l 8 2 12) (.l 8 12 1) (.l 8 5 12) (.l 8 5 3) (.l 8 3 12) (.l 8 12 1)) (.l 2 3 12)) (.l 1 5 3) (.l 1 5 12) (.l 1 5 0) (.l 1 3 12)) (.l 5 3 12) (.l 5 0 3) (.l 5 0 12)) (.l 0 3 12) (.b 1 (.l 1 3 0) (.l 1 3 12) (.b 6 (.l 6 1 0) (.l 6 1 12) (.l 6 3 1) (.l 6 3 12) (.l 6 3 0) (.l 6 3 12) (.b 4 (.l 4 6 0) (.l 4 6 12) (.l 4 3 6) (.l 4 3 12) (.l 4 3 0) (.l 4 3 12) (.b 9 (.l 9 4 12) (.l 9 4 0) (.l 9 3 12) (.l 9 3 4) (.l 9 3 12) (.l 9 3 0) (.l 9 0 12) (.l 9 1 6)) (.l 4 0 12)) (.l 6 0 12)) (.l 1 0 12) (.b 2 (.l 2 3 0) (.l 2 3 12) (.l 2 0 1) (.l 2 0 12) (.b 5 (.l 5 0 2) (.l 5 0 12) (.l 5 3 0) (.l 5 3 12) (.l 5 3 1) (.l 5 3 12) (.l 5 2 1) (.l 5 2 12)) (.l 2 1 12) (.b 10 (.l 10 2 3) (.l 10 2 12) (.l 10 3 1) (.l 10 3 12) (.l 10 3 0) (.l 10 3 12) (.l 10 2 3) (.l 10 0 12)) (.l 2 3 12)) (.b 4 (.l 4 12 1) (.b 6 (.l 6 12 4) (.l 6 4 1) (.l 6 12 4) (.l 6 3 12) (.l 6 12 1) (.l 6 3 12) (.l 6 12 1) (.l 6 0 12)) (.l 4 12 1) (.l 4 3 12) (.l 4 3 0) (.l 4 3 12) (.b 9 (.l 9 4 12) (.l 9 4 0) (.l 9 3 12) (.l 9 3 4) (.l 9 3 12) (.l 9 12 1) (.l 9 0 12) (.l 9 12 1)) (.l 4 0 12)) (.b 2 (.l 2 3 0) (.l 2 3 12) (.l 2 1 3) (.l 2 0 12) (.l 2 1 3) (.l 2 1 12) (.b 10 (.l 10 2 3) (.l 10 2 12) (.l 10 1 2) (.l 10 3 12) (.l 10 3 0) (.l 10 3 12) (.l 10 2 3) (.l 10 0 12)) (.l 2 3 12)) (.l 1 3 12)) (.b 1 (.l 1 12 0) (.l 1 3 12) (.b 6 (.l 6 12 0) (.l 6 1 12) (.l 6 3 1) (.l 6 3 12) (.l 6 12 0) (.l 6 3 12) (.b 4 (.l 4 12 0) (.l 4 6 12) (.l 4 3 6) (.l 4 3 12) (.l 4 12 0) (.l 4 3 12) (.b 9 (.l 9 4 12) (.l 9 4 1) (.l 9 3 12) (.l 9 12 0) (.l 9 3 12) (.l 9 3 1) (.l 9 1 12) (.l 9 12 0)) (.l 4 1 12)) (.b 4 (.l 4 12 0) (.l 4 0 6) (.l 4 12 6) (.l 4 3 12) (.l 4 12 0) (.l 4 3 12) (.b 9 (.l 9 4 12) (.l 9 4 1) (.l 9 3 12) (.l 9 12 0) (.l 9 3 12) (.l 9 12 6) (.l 9 0 6) (.l 9 12 0)) (.l 4 1 12))) (.b 6 (.l 6 12 0) (.l 6 0 1) (.l 6 12 1) (.l 6 3 12) (.l 6 12 0) (.l 6 3 12) (.l 6 12 1) (.b 2 (.l 2 12 0) (.l 2 3 12) (.l 2 12 6) (.l 2 6 1) (.l 2 12 0) (.b 5 (.l 5 12 2) (.l 5 2 0) (.l 5 12 0) (.l 5 3 12) (.l 5 12 6) (.l 5 3 12) (.l 5 12 0) (.l 5 0 6)) (.b 8 (.l 8 3 12) (.b 4 (.l 4 12 0) (.l 4 0 6) (.l 4 12 6) (.l 4 3 12) (.l 4 12 0) (.l 4 3 12) (.b 9 (.l 9 4 12) (.l 9 8 3) (.l 9 3 12) (.l 9 12 0) (.l 9 3 12) (.l 9 12 6) (.l 9 0 6) (.l 9 12 0)) (.l 4 8 12)) (.l 8 2 12) (.l 8 12 0) (.l 8 6 1) (.l 8 12 6) (.l 8 3 12) (.l 8 12 0)) (.l 2 3 12))) (.l 1 12 0) (.b 2 (.l 2 12 0) (.l 2 3 12) (.l 2 12 1) (.l 2 1 0) (.l 2 12 0) (.b 5 (.l 5 12 2) (.l 5 2 0) (.l 5 12 0) (.l 5 3 12) (.l 5 12 1) (.l 5 3 12) (.l 5 12 0) (.l 5 1 2)) (.b 10 (.l 10 12 0) (.l 10 2 12) (.l 10 12 1) (.l 10 3 12) (.l 10 12 0) (.l 10 3 12) (.l 10 2 3) (.l 10 2 12)) (.l 2 3 12)) (.b 2 (.l 2 12 0) (.l 2 3 12) (.l 2 1 3) (.l 2 1 12) (.l 2 12 0) (.l 2 1 12) (.b 10 (.l 10 12 0) (.l 10 2 12) (.l 10 1 2) (.l 10 3 12) (.l 10 12 0) (.l 10 3 12) (.l 10 2 3) (.l 10 2 12)) (.l 2 3 12)) (.l 1 3 12)) (.b 1 (.l 1 3 0) (.l 1 3 12) (.b 2 (.l 2 3 0) (.l 2 3 12) (.b 5 (.l 5 0 2) (.l 5 0 12) (.l 5 3 1) (.l 5 3 12) (.l 5 3 0) (.l 5 3 12) (.l 5 2 1) (.l 5 2 12)) (.l 2 1 12) (.l 2 0 1) (.l 2 0 12) (.b 10 (.l 10 2 3) (.l 10 2 12) (.l 10 3 0) (.l 10 3 12) (.l 10 3 1) (.l 10 3 12) (.l 10 2 3) (.l 10 0 12)) (.l 2 3 12)) (.b 4 (.l 4 12 1) (.b 6 (.l 6 12 4) (.l 6 4 1) (.l 6 12 1) (.l 6 3 12) (.l 6 12 4) (.l 6 3 12) (.l 6 12 1) (.l 6 0 12)) (.l 4 3 0) (.l 4 3 12) (.l 4 12 1) (.l 4 3 12) (.b 9 (.l 9 4 12) (.l 9 4 0) (.l 9 3 12) (.l 9 12 1) (.l 9 3 12) (.l 9 3 4) (.l 9 0 12) (.l 9 12 1)) (.l 4 0 12)) (.b 6 (.l 6 1 0) (.l 6 1 12) (.l 6 3 0) (.l 6 3 12) (.l 6 3 1) (.l 6 3 12) (.b 4 (.l 4 6 0) (.l 4 6 12) (.l 4 3 0) (.l 4 3 12) (.l 4 3 6) (.l 4 3 12) (.b 9 (.l 9 4 12) (.l 9 4 0) (.l 9 3 12) (.l 9 3 0) (.l 9 3 12) (.l 9 3 4) (.l 9 0 12) (.l 9 1 6)) (.l 4 0 12)) (.l 6 0 12)) (.l 1 0 12) (.b 2 (.l 2 3 0) (.l 2 3 12) (.l 2 1 3) (.l 2 1 12) (.l 2 1 3) (.l 2 0 12) (.b 10 (.l 10 2 3) (.l 10 2 12) (.l 10 3 0) (.l 10 3 12) (.l 10 1 2) (.l 10 3 12) (.l 10 2 3) (.l 10 0 12)) (.l 2 3 12)) (.l 1 3 12)) (.b 1 (.l 1 12 0) (.l 1 3 12) (.l 1 12 0) (.b 2 (.l 2 12 0) (.l 2 3 12) (.l 2 12 0) (.b 5 (.l 5 12 2) (.l 5 2 0) (.l 5 12 1) (.l 5 3 12) (.l 5 12 0) (.l 5 3 12) (.l 5 12 0) (.l 5 1 2)) (.l 2 12 1) (.l 2 1 0) (.b 10 (.l 10 12 0) (.l 10 2 12) (.l 10 12 0) (.l 10 3 12) (.l 10 12 1) (.l 10 3 12) (.l 10 2 3) (.l 10 2 12)) (.l 2 3 12)) (.b 6 (.l 6 12 0) (.l 6 1 12) (.l 6 12 0) (.l 6 3 12) (.l 6 3 1) (.l 6 3 12) (.b 4 (.l 4 12 0) (.l 4 6 12) (.l 4 12 0) (.l 4 3 12) (.l 4 3 6) (.l 4 3 12) (.b 9 (.l 9 4 12) (.l 9 4 1) (.l 9 3 12) (.l 9 3 1) (.l 9 3 12) (.l 9 12 0) (.l 9 1 12) (.l 9 12 0)) (.l 4 1 12)) (.b 4 (.l 4 12 0) (.l 4 0 6) (.l 4 12 0) (.l 4 3 12) (.l 4 12 6) (.l 4 3 12) (.b 9 (.l 9 4 12) (.l 9 4 1) (.l 9 3 12) (.l 9 12 6) (.l 9 3 12) (.l 9 12 0) (.l 9 0 6) (.l 9 12 0)) (.l 4 1 12))) (.b 6 (.l 6 12 0) (.l 6 0 1) (.l 6 12 0) (.l 6 3 12) (.l 6 12 1) (.l 6 3 12) (.l 6 12 1) (.b 2 (.l 2 12 0) (.l 2 3 12) (.l 2 12 0) (.b 5 (.l 5 12 2) (.l 5 2 0) (.l 5 12 6) (.l 5 3 12) (.l 5 12 0) (.l 5 3 12) (.l 5 12 0) (.l 5 0 6)) (.l 2 12 6) (.l 2 6 1) (.b 8 (.l 8 3 12) (.b 4 (.l 4 12 0) (.l 4 0 6) (.l 4 12 0) (.l 4 3 12) (.l 4 12 6) (.l 4 3 12) (.b 9 (.l 9 4 12) (.l 9 8 3) (.l 9 3 12) (.l 9 12 6) (.l 9 3 12) (.l 9 12 0) (.l 9 0 6) (.l 9 12 0)) (.l 4 8 12)) (.l 8 6 1) (.l 8 12 6) (.l 8 2 12) (.l 8 12 0) (.l 8 3 12) (.l 8 12 0)) (.l 2 3 12))) (.b 2 (.l 2 12 0) (.l 2 3 12) (.l 2 12 0) (.l 2 1 12) (.l 2 1 3) (.l 2 1 12) (.b 10 (.l 10 12 0) (.l 10 2 12) (.l 10 12 0) (.l 10 3 12) (.l 10 1 2) (.l 10 3 12) (.l 10 2 3) (.l 10 2 12)) (.l 2 3 12)) (.l 1 3 12)) (.b 1 (.b 2 (.b 5 (.l 5 0 3) (.l 5 0 12) (.l 5 1 2) (.l 5 3 12) (.l 5 1 2) (.l 5 3 12) (.l 5 0 3) (.l 5 0 12)) (.l 2 3 12) (.l 2 0 3) (.l 2 0 12) (.l 2 0 3) (.l 2 0 12) (.b 10 (.l 10 2 3) (.l 10 2 12) (.l 10 0 1) (.l 10 3 12) (.l 10 0 1) (.l 10 3 12) (.l 10 2 3) (.l 10 2 12)) (.l 2 3 12)) (.l 1 3 12) (.l 1 0 3) (.l 1 0 12) (.l 1 0 3) (.l 1 0 12) (.b 6 (.l 6 1 3) (.l 6 1 12) (.l 6 0 1) (.l 6 3 12) (.l 6 0 1) (.l 6 3 12) (.l 6 1 3) (.l 6 1 12)) (.l 1 3 12)) (.l 0 3 12)

private lemma t13Cert3_1_6_valid :
    t13Cert3_1_6.check ((Assign13_3.empty.set 12 .c1).set 3 .c6) = true := by
  decide +kernel

private def t13Cert3_1_7 : Cert13_3 :=
  .b 0 (.b 5 (.l 5 12 3) (.l 5 0 12) (.b 1 (.b 6 (.l 6 12 3) (.l 6 1 12) (.l 6 5 0) (.l 6 5 12) (.b 4 (.l 4 12 3) (.l 4 5 12) (.l 4 6 1) (.l 4 6 12) (.l 4 5 0) (.l 4 5 12) (.l 4 12 3) (.b 9 (.l 9 4 3) (.l 9 12 4) (.l 9 5 12) (.l 9 12 3) (.l 9 6 12) (.l 9 12 3) (.l 9 5 12) (.l 9 12 4))) (.l 6 1 12) (.l 6 12 3) (.l 6 5 12)) (.b 2 (.l 2 12 1) (.l 2 5 12) (.l 2 12 3) (.b 6 (.l 6 12 3) (.l 6 3 1) (.l 6 5 0) (.l 6 5 12) (.l 6 12 2) (.l 6 2 3) (.l 6 12 3) (.l 6 3 1)) (.l 2 12 3) (.l 2 5 12) (.l 2 12 1) (.b 8 (.l 8 3 1) (.l 8 12 3) (.l 8 5 12) (.l 8 12 2) (.l 8 2 1) (.l 8 12 2) (.l 8 3 1) (.l 8 12 3))) (.l 1 12 3) (.l 1 5 12) (.l 1 12 3) (.b 4 (.l 4 12 3) (.l 4 5 12) (.l 4 12 1) (.l 4 1 3) (.l 4 5 0) (.l 4 5 12) (.l 4 12 3) (.b 9 (.l 9 4 3) (.l 9 12 4) (.l 9 5 12) (.l 9 12 3) (.l 9 1 4) (.l 9 12 3) (.l 9 5 12) (.l 9 12 1))) (.l 1 5 0) (.l 1 5 12)) (.l 5 0 12) (.b 1 (.b 6 (.l 6 12 3) (.l 6 1 12) (.b 4 (.l 4 12 3) (.l 4 5 12) (.l 4 5 0) (.l 4 5 12) (.l 4 6 1) (.l 4 6 12) (.l 4 12 3) (.b 9 (.l 9 4 3) (.l 9 12 4) (.l 9 6 12) (.l 9 12 3) (.l 9 5 12) (.l 9 12 3) (.l 9 5 12) (.l 9 12 4))) (.l 6 1 12) (.l 6 5 0) (.l 6 5 12) (.l 6 12 3) (.l 6 5 12)) (.b 2 (.l 2 12 1) (.l 2 5 12) (.l 2 12 3) (.l 2 5 12) (.l 2 12 3) (.b 6 (.l 6 12 3) (.l 6 3 1) (.l 6 12 2) (.l 6 2 3) (.l 6 5 0) (.l 6 5 12) (.l 6 12 3) (.l 6 3 1)) (.l 2 12 1) (.b 8 (.l 8 3 1) (.l 8 12 3) (.l 8 2 1) (.l 8 12 2) (.l 8 5 12) (.l 8 12 2) (.l 8 3 1) (.l 8 12 3))) (.l 1 12 3) (.b 4 (.l 4 12 3) (.l 4 5 12) (.l 4 5 0) (.l 4 5 12) (.l 4 12 1) (.l 4 1 3) (.l 4 12 3) (.b 9 (.l 9 4 3) (.l 9 12 4) (.l 9 1 4) (.l 9 12 3) (.l 9 5 12) (.l 9 12 3) (.l 9 5 12) (.l 9 12 1))) (.l 1 12 3) (.l 1 5 12) (.l 1 5 0) (.l 1 5 12)) (.l 5 0 12) (.l 5 12 3) (.l 5 0 12)) (.b 1 (.l 1 12 0) (.b 6 (.l 6 12 3) (.l 6 3 1) (.l 6 12 0) (.b 2 (.l 2 12 0) (.l 2 1 6) (.l 2 12 3) (.b 5 (.l 5 12 3) (.l 5 3 0) (.l 5 12 6) (.l 5 6 0) (.l 5 12 2) (.l 5 2 3) (.l 5 12 3) (.l 5 3 0)) (.l 2 12 3) (.l 2 3 6) (.l 2 12 0) (.b 8 (.l 8 3 0) (.l 8 12 3) (.l 8 6 0) (.l 8 12 6) (.l 8 2 0) (.l 8 12 2) (.l 8 3 0) (.l 8 12 3))) (.l 6 12 0) (.b 2 (.l 2 12 0) (.l 2 1 6) (.l 2 12 3) (.l 2 3 6) (.l 2 12 3) (.b 5 (.l 5 12 3) (.l 5 3 0) (.l 5 12 2) (.l 5 2 3) (.l 5 12 6) (.l 5 6 0) (.l 5 12 3) (.l 5 3 0)) (.l 2 12 0) (.b 8 (.l 8 3 0) (.l 8 12 3) (.l 8 2 0) (.l 8 12 2) (.l 8 6 0) (.l 8 12 6) (.l 8 3 0) (.l 8 12 3))) (.l 6 12 3) (.l 6 3 1)) (.l 1 12 3) (.b 5 (.l 5 12 3) (.l 5 3 0) (.l 5 12 1) (.l 5 1 3) (.b 4 (.l 4 12 3) (.l 4 5 12) (.l 4 12 0) (.l 4 5 12) (.l 4 12 0) (.l 4 1 3) (.l 4 12 3) (.b 9 (.l 9 4 3) (.l 9 12 4) (.l 9 3 0) (.l 9 12 3) (.l 9 3 0) (.l 9 12 3) (.l 9 1 3) (.l 9 12 1))) (.b 4 (.l 4 12 3) (.l 4 3 5) (.l 4 12 0) (.l 4 0 5) (.l 4 12 0) (.l 4 1 3) (.l 4 12 3) (.b 9 (.l 9 4 3) (.l 9 12 4) (.l 9 3 0) (.l 9 12 3) (.l 9 3 0) (.l 9 12 3) (.l 9 1 3) (.l 9 12 1))) (.l 5 12 3) (.l 5 3 0)) (.l 1 12 3) (.b 5 (.l 5 12 3) (.l 5 3 0) (.b 4 (.l 4 12 3) (.l 4 5 12) (.l 4 12 0) (.l 4 1 3) (.l 4 12 0) (.l 4 5 12) (.l 4 12 3) (.b 9 (.l 9 4 3) (.l 9 12 4) (.l 9 3 0) (.l 9 12 3) (.l 9 3 0) (.l 9 12 3) (.l 9 1 3) (.l 9 12 1))) (.b 4 (.l 4 12 3) (.l 4 3 5) (.l 4 12 0) (.l 4 1 3) (.l 4 12 0) (.l 4 0 5) (.l 4 12 3) (.b 9 (.l 9 4 3) (.l 9 12 4) (.l 9 3 0) (.l 9 12 3) (.l 9 3 0) (.l 9 12 3) (.l 9 1 3) (.l 9 12 1))) (.l 5 12 1) (.l 5 1 3) (.l 5 12 3) (.l 5 3 0)) (.l 1 12 0) (.b 5 (.l 5 12 3) (.l 5 3 0) (.l 5 12 1) (.l 5 1 0) (.l 5 12 1) (.l 5 1 0) (.l 5 12 3) (.l 5 3 0))) (.l 0 12 3) (.b 1 (.l 1 12 0) (.l 1 0 3) (.l 1 12 3) (.b 6 (.l 6 12 3) (.l 6 0 1) (.l 6 12 1) (.l 6 1 3) (.l 6 12 0) (.l 6 0 3) (.l 6 12 3) (.b 4 (.l 4 12 3) (.l 4 0 6) (.l 4 12 6) (.l 4 6 3) (.l 4 12 0) (.l 4 0 3) (.l 4 12 3) (.b 9 (.l 9 4 3) (.l 9 12 4) (.l 9 0 4) (.l 9 12 3) (.l 9 6 1) (.l 9 12 3) (.l 9 0 3) (.l 9 12 0)))) (.l 1 12 3) (.b 4 (.l 4 12 3) (.b 6 (.l 6 12 3) (.l 6 4 1) (.l 6 12 4) (.l 6 4 3) (.l 6 12 0) (.l 6 0 3) (.l 6 12 3) (.l 6 1 0)) (.l 4 12 1) (.l 4 1 3) (.l 4 12 0) (.l 4 0 3) (.l 4 12 3) (.b 9 (.l 9 4 3) (.l 9 12 4) (.l 9 0 4) (.l 9 12 3) (.l 9 1 0) (.l 9 12 3) (.l 9 0 3) (.l 9 12 0))) (.b 2 (.l 2 12 0) (.l 2 0 3) (.l 2 12 3) (.l 2 1 12) (.l 2 12 3) (.l 2 1 12) (.b 10 (.l 10 12 3) (.l 10 2 12) (.l 10 1 2) (.l 10 1 12) (.l 10 12 0) (.l 10 0 3) (.l 10 12 3) (.l 10 2 12)) (.b 8 (.l 8 3 2) (.l 8 12 3) (.l 8 0 3) (.l 8 12 0) (.l 8 1 12) (.l 8 12 2) (.l 8 3 2) (.l 8 12 3))) (.b 2 (.l 2 12 0) (.l 2 0 3) (.l 2 12 3) (.l 2 3 1) (.l 2 12 3) (.l 2 3 1) (.l 2 12 1) (.b 10 (.l 10 12 3) (.l 10 3 2) (.l 10 12 2) (.l 10 2 1) (.l 10 12 0) (.l 10 0 3) (.l 10 12 3) (.l 10 3 2)))) (.l 0 12 3) (.b 1 (.l 1 12 0) (.l 1 0 3) (.l 1 12 3) (.b 4 (.l 4 12 3) (.b 6 (.l 6 12 3) (.l 6 4 1) (.l 6 12 0) (.l 6 0 3) (.l 6 12 4) (.l 6 4 3) (.l 6 12 3) (.l 6 1 0)) (.l 4 12 0) (.l 4 0 3) (.l 4 12 1) (.l 4 1 3) (.l 4 12 3) (.b 9 (.l 9 4 3) (.l 9 12 4) (.l 9 1 0) (.l 9 12 3) (.l 9 0 4) (.l 9 12 3) (.l 9 0 3) (.l 9 12 0))) (.l 1 12 3) (.b 6 (.l 6 12 3) (.l 6 0 1) (.l 6 12 0) (.l 6 0 3) (.l 6 12 1) (.l 6 1 3) (.l 6 12 3) (.b 4 (.l 4 12 3) (.l 4 0 6) (.l 4 12 0) (.l 4 0 3) (.l 4 12 6) (.l 4 6 3) (.l 4 12 3) (.b 9 (.l 9 4 3) (.l 9 12 4) (.l 9 6 1) (.l 9 12 3) (.l 9 0 4) (.l 9 12 3) (.l 9 0 3) (.l 9 12 0)))) (.b 2 (.l 2 12 0) (.l 2 0 3) (.l 2 12 3) (.l 2 1 12) (.l 2 12 3) (.l 2 1 12) (.b 10 (.l 10 12 3) (.l 10 2 12) (.l 10 12 0) (.l 10 0 3) (.l 10 1 2) (.l 10 1 12) (.l 10 12 3) (.l 10 2 12)) (.b 8 (.l 8 3 2) (.l 8 12 3) (.l 8 1 12) (.l 8 12 2) (.l 8 0 3) (.l 8 12 0) (.l 8 3 2) (.l 8 12 3))) (.b 2 (.l 2 12 0) (.l 2 0 3) (.l 2 12 3) (.l 2 3 1) (.l 2 12 3) (.l 2 3 1) (.l 2 12 1) (.b 10 (.l 10 12 3) (.l 10 3 2) (.l 10 12 0) (.l 10 0 3) (.l 10 12 2) (.l 10 2 1) (.l 10 12 3) (.l 10 3 2)))) (.b 1 (.b 4 (.l 4 12 3) (.b 5 (.l 5 12 3) (.l 5 0 12) (.l 5 12 4) (.l 5 1 12) (.l 5 12 4) (.l 5 1 12) (.l 5 12 3) (.l 5 0 12)) (.l 4 0 1) (.l 4 0 12) (.l 4 0 1) (.l 4 0 12) (.l 4 12 3) (.b 9 (.l 9 4 3) (.l 9 12 4) (.l 9 0 12) (.l 9 12 3) (.l 9 0 12) (.l 9 12 3) (.l 9 4 3) (.l 9 12 4))) (.b 2 (.l 2 12 1) (.b 5 (.l 5 12 3) (.l 5 3 1) (.l 5 12 2) (.l 5 2 1) (.l 5 12 2) (.l 5 2 1) (.l 5 12 3) (.l 5 3 1)) (.l 2 12 3) (.l 2 0 12) (.l 2 12 3) (.l 2 0 12) (.l 2 12 1) (.b 8 (.l 8 3 1) (.l 8 12 3) (.l 8 0 12) (.l 8 12 2) (.l 8 0 12) (.l 8 12 2) (.l 8 3 1) (.l 8 12 3))) (.l 1 12 3) (.l 1 0 12) (.l 1 12 3) (.l 1 0 12) (.b 6 (.l 6 12 3) (.l 6 1 12) (.l 6 0 1) (.l 6 0 12) (.l 6 0 1) (.l 6 0 12) (.l 6 12 3) (.l 6 1 12)) (.b 6 (.l 6 12 3) (.l 6 3 1) (.l 6 12 1) (.l 6 0 12) (.l 6 12 1) (.l 6 0 12) (.l 6 12 3) (.l 6 3 1))) (.b 1 (.l 1 12 0) (.b 2 (.l 2 12 0) (.b 5 (.l 5 12 3) (.l 5 3 0) (.l 5 12 0) (.l 5 2 1) (.l 5 12 0) (.l 5 2 1) (.l 5 12 3) (.l 5 3 0)) (.l 2 12 3) (.l 2 3 0) (.l 2 12 3) (.l 2 3 0) (.l 2 12 0) (.b 8 (.l 8 3 0) (.l 8 12 3) (.l 8 2 1) (.l 8 12 0) (.l 8 2 1) (.l 8 12 0) (.l 8 3 0) (.l 8 12 3))) (.l 1 12 3) (.l 1 3 0) (.l 1 12 3) (.l 1 3 0) (.l 1 12 0) (.b 6 (.l 6 12 3) (.l 6 3 1) (.l 6 12 1) (.l 6 1 0) (.l 6 12 1) (.l 6 1 0) (.l 6 12 3) (.l 6 3 1)))

private lemma t13Cert3_1_7_valid :
    t13Cert3_1_7.check ((Assign13_3.empty.set 12 .c1).set 3 .c7) = true := by
  decide +kernel

private def t13Cert3_3_0 : Cert13_3 :=
  .b 0 (.b 5 (.l 5 0 3) (.l 5 0 12) (.l 5 0 12) (.l 5 0 3) (.l 5 0 3) (.l 5 0 12) (.l 5 0 12) (.l 5 0 3)) (.l 0 3 12) (.l 0 3 12) (.b 1 (.b 5 (.l 5 0 3) (.l 5 1 12) (.l 5 1 12) (.l 5 0 3) (.l 5 0 3) (.l 5 1 12) (.l 5 1 12) (.l 5 0 3)) (.l 1 3 12) (.l 1 3 12) (.b 6 (.l 6 1 3) (.l 6 0 12) (.l 6 0 12) (.l 6 1 3) (.l 6 1 3) (.l 6 0 12) (.l 6 0 12) (.l 6 1 3)) (.b 4 (.b 9 (.l 9 4 12) (.l 9 0 3) (.l 9 0 3) (.l 9 4 12) (.l 9 1 12) (.l 9 0 3) (.l 9 0 3) (.l 9 1 12)) (.l 4 0 12) (.l 4 0 12) (.b 5 (.l 5 0 3) (.l 5 1 12) (.l 5 1 12) (.l 5 0 3) (.l 5 0 3) (.l 5 4 12) (.l 5 4 12) (.l 5 0 3)) (.l 4 1 3) (.l 4 0 12) (.l 4 0 12) (.l 4 1 3)) (.l 1 3 12) (.l 1 3 12) (.b 4 (.b 9 (.l 9 4 12) (.l 9 0 3) (.l 9 0 3) (.l 9 4 12) (.l 9 1 12) (.l 9 0 3) (.l 9 0 3) (.l 9 1 12)) (.l 4 0 12) (.l 4 0 12) (.b 5 (.l 5 0 3) (.l 5 4 12) (.l 5 4 12) (.l 5 0 3) (.l 5 0 3) (.l 5 1 12) (.l 5 1 12) (.l 5 0 3)) (.l 4 1 3) (.l 4 0 12) (.l 4 0 12) (.l 4 1 3))) (.b 1 (.b 5 (.l 5 0 3) (.l 5 0 12) (.l 5 0 12) (.l 5 0 3) (.l 5 1 3) (.l 5 1 12) (.l 5 1 12) (.l 5 1 3)) (.l 1 3 12) (.l 1 3 12) (.b 2 (.b 8 (.l 8 3 12) (.l 8 1 2) (.l 8 1 2) (.l 8 3 12) (.l 8 3 12) (.l 8 0 2) (.l 8 0 2) (.l 8 3 12)) (.l 2 3 12) (.l 2 3 12) (.b 5 (.l 5 0 3) (.l 5 0 12) (.l 5 0 12) (.l 5 0 3) (.l 5 1 3) (.l 5 2 12) (.l 5 2 12) (.l 5 1 3)) (.l 2 0 1) (.l 2 3 12) (.l 2 3 12) (.l 2 0 1)) (.b 6 (.l 6 1 3) (.l 6 1 12) (.l 6 1 12) (.l 6 1 3) (.l 6 0 3) (.l 6 0 12) (.l 6 0 12) (.l 6 0 3)) (.l 1 3 12) (.l 1 3 12) (.b 4 (.b 9 (.l 9 4 12) (.l 9 1 3) (.l 9 1 3) (.l 9 4 12) (.l 9 0 12) (.l 9 0 3) (.l 9 0 3) (.l 9 0 12)) (.l 4 1 12) (.l 4 1 12) (.b 6 (.l 6 1 3) (.l 6 4 12) (.l 6 4 12) (.l 6 1 3) (.l 6 0 3) (.l 6 0 12) (.l 6 0 12) (.l 6 0 3)) (.l 4 0 3) (.l 4 0 12) (.l 4 0 12) (.l 4 0 3))) (.l 0 3 12) (.l 0 3 12) (.b 1 (.b 5 (.l 5 0 3) (.l 5 1 12) (.l 5 1 12) (.l 5 0 3) (.l 5 1 3) (.l 5 0 12) (.l 5 0 12) (.l 5 1 3)) (.l 1 3 12) (.l 1 3 12) (.b 2 (.b 8 (.l 8 3 12) (.l 8 0 2) (.l 8 0 2) (.l 8 3 12) (.l 8 3 12) (.l 8 1 2) (.l 8 1 2) (.l 8 3 12)) (.l 2 3 12) (.l 2 3 12) (.b 5 (.l 5 0 3) (.l 5 2 12) (.l 5 2 12) (.l 5 0 3) (.l 5 1 3) (.l 5 0 12) (.l 5 0 12) (.l 5 1 3)) (.l 2 0 1) (.l 2 3 12) (.l 2 3 12) (.l 2 0 1)) (.b 4 (.b 9 (.l 9 4 12) (.l 9 0 3) (.l 9 0 3) (.l 9 4 12) (.l 9 0 12) (.l 9 1 3) (.l 9 1 3) (.l 9 0 12)) (.l 4 0 12) (.l 4 0 12) (.b 6 (.l 6 1 3) (.l 6 0 12) (.l 6 0 12) (.l 6 1 3) (.l 6 0 3) (.l 6 4 12) (.l 6 4 12) (.l 6 0 3)) (.l 4 0 3) (.l 4 1 12) (.l 4 1 12) (.l 4 0 3)) (.l 1 3 12) (.l 1 3 12) (.b 6 (.l 6 1 3) (.l 6 0 12) (.l 6 0 12) (.l 6 1 3) (.l 6 0 3) (.l 6 1 12) (.l 6 1 12) (.l 6 0 3)))

private lemma t13Cert3_3_0_valid :
    t13Cert3_3_0.check ((Assign13_3.empty.set 12 .c3).set 3 .c0) = true := by
  decide +kernel

private def t13Cert3_3_1 : Cert13_3 :=
  .b 0 (.b 5 (.l 5 12 3) (.l 5 0 12) (.l 5 0 12) (.b 1 (.b 6 (.l 6 12 3) (.l 6 5 12) (.l 6 5 12) (.b 7 (.l 7 12 3) (.l 7 5 12) (.l 7 5 12) (.b 11 (.l 11 5 0) (.l 11 7 12) (.l 11 7 12) (.l 11 12 3) (.l 11 5 0) (.l 11 7 12) (.l 11 7 12) (.l 11 12 3)) (.l 7 12 3) (.l 7 5 12) (.l 7 5 12) (.b 2 (.l 2 5 0) (.b 10 (.l 10 12 3) (.l 10 3 2) (.l 10 5 12) (.l 10 12 2) (.l 10 12 3) (.l 10 3 2) (.l 10 5 12) (.l 10 12 2)) (.b 10 (.l 10 12 3) (.l 10 5 12) (.l 10 5 12) (.l 10 12 2) (.l 10 12 3) (.l 10 5 12) (.l 10 5 12) (.l 10 12 2)) (.l 2 12 3) (.l 2 5 0) (.l 2 7 12) (.l 2 7 12) (.l 2 12 3))) (.l 6 12 3) (.l 6 5 12) (.l 6 5 12) (.b 7 (.l 7 12 3) (.l 7 5 12) (.l 7 5 12) (.b 11 (.l 11 5 0) (.l 11 7 12) (.l 11 7 12) (.l 11 12 3) (.l 11 5 0) (.l 11 6 12) (.l 11 6 12) (.l 11 12 3)) (.l 7 12 3) (.l 7 5 12) (.l 7 5 12) (.l 7 6 1))) (.l 1 5 12) (.l 1 5 12) (.l 1 12 3) (.b 2 (.l 2 5 0) (.b 10 (.l 10 12 3) (.l 10 3 2) (.l 10 5 12) (.l 10 12 2) (.l 10 12 3) (.l 10 3 2) (.l 10 5 12) (.l 10 12 2)) (.b 10 (.l 10 12 3) (.l 10 5 12) (.l 10 5 12) (.l 10 12 2) (.l 10 12 3) (.l 10 5 12) (.l 10 5 12) (.l 10 12 2)) (.l 2 12 3) (.l 2 5 0) (.l 2 1 12) (.l 2 1 12) (.l 2 12 3)) (.l 1 5 12) (.l 1 5 12) (.l 1 12 3)) (.l 5 12 3) (.l 5 0 12) (.l 5 0 12) (.b 1 (.b 6 (.l 6 12 3) (.l 6 5 12) (.l 6 5 12) (.b 7 (.l 7 12 3) (.l 7 5 12) (.l 7 5 12) (.b 11 (.l 11 5 0) (.l 11 7 12) (.l 11 7 12) (.l 11 12 3) (.l 11 6 1) (.l 11 5 12) (.l 11 5 12) (.l 11 12 3)) (.l 7 12 3) (.l 7 6 12) (.l 7 6 12) (.l 7 5 0)) (.l 6 12 3) (.l 6 1 12) (.l 6 1 12) (.l 6 5 0)) (.l 1 5 12) (.l 1 5 12) (.l 1 12 3) (.l 1 5 0) (.b 2 (.l 2 12 1) (.b 8 (.l 8 3 1) (.l 8 12 3) (.l 8 12 1) (.b 4 (.l 4 12 3) (.b 9 (.l 9 4 3) (.l 9 12 4) (.l 9 12 3) (.l 9 3 8) (.l 9 5 12) (.l 9 12 1) (.l 9 12 3) (.l 9 3 1)) (.l 4 8 1) (.l 4 12 8) (.l 4 12 3) (.l 4 3 1) (.l 4 5 12) (.l 4 12 1)) (.l 8 3 2) (.l 8 12 3) (.l 8 12 2) (.l 8 5 12)) (.l 2 3 1) (.l 2 12 3) (.b 6 (.l 6 12 3) (.l 6 3 1) (.l 6 5 12) (.l 6 12 1) (.l 6 12 3) (.l 6 2 12) (.l 6 2 12) (.l 6 5 0)) (.l 2 5 12) (.l 2 5 12) (.l 2 12 3)) (.b 4 (.l 4 12 3) (.b 9 (.l 9 4 3) (.l 9 12 1) (.l 9 12 3) (.l 9 1 4) (.l 9 5 12) (.l 9 12 4) (.l 9 12 3) (.l 9 5 12)) (.l 4 1 3) (.l 4 5 0) (.l 4 12 3) (.l 4 5 12) (.l 4 5 12) (.l 4 12 1)) (.l 1 12 3))) (.b 1 (.l 1 12 0) (.b 6 (.l 6 12 3) (.l 6 3 1) (.l 6 1 0) (.l 6 12 1) (.l 6 12 3) (.l 6 3 1) (.l 6 1 0) (.l 6 12 1)) (.l 1 3 0) (.l 1 12 3) (.l 1 12 0) (.b 2 (.l 2 12 0) (.b 10 (.l 10 12 3) (.l 10 3 2) (.l 10 2 0) (.l 10 12 2) (.l 10 12 3) (.l 10 3 1) (.l 10 1 0) (.l 10 12 1)) (.l 2 3 0) (.l 2 12 3) (.l 2 12 0) (.b 6 (.l 6 12 3) (.l 6 3 1) (.l 6 1 0) (.l 6 12 1) (.l 6 12 3) (.l 6 3 2) (.l 6 2 0) (.l 6 12 2)) (.l 2 3 0) (.l 2 12 3)) (.l 1 3 0) (.l 1 12 3)) (.b 1 (.l 1 12 0) (.b 6 (.l 6 12 3) (.l 6 3 1) (.l 6 0 3) (.l 6 12 1) (.l 6 12 3) (.l 6 3 1) (.l 6 0 3) (.l 6 12 1)) (.b 6 (.l 6 12 3) (.l 6 1 0) (.l 6 0 3) (.l 6 12 1) (.l 6 12 3) (.l 6 1 0) (.l 6 0 3) (.l 6 12 1)) (.l 1 12 3) (.l 1 12 0) (.b 4 (.l 4 12 3) (.b 9 (.l 9 4 3) (.l 9 12 0) (.l 9 12 3) (.l 9 0 4) (.l 9 4 3) (.l 9 12 0) (.l 9 12 3) (.l 9 3 1)) (.l 4 0 3) (.b 5 (.l 5 12 3) (.l 5 3 1) (.l 5 4 12) (.l 5 12 0) (.l 5 12 3) (.l 5 4 12) (.l 5 4 12) (.l 5 12 0)) (.l 4 12 3) (.l 4 3 1) (.l 4 0 3) (.l 4 12 1)) (.b 4 (.l 4 12 3) (.b 9 (.l 9 4 3) (.l 9 12 0) (.l 9 12 3) (.l 9 0 4) (.l 9 1 3) (.l 9 12 0) (.l 9 12 3) (.l 9 0 4)) (.l 4 0 3) (.b 5 (.l 5 12 3) (.l 5 4 12) (.l 5 4 12) (.l 5 12 0) (.l 5 12 3) (.l 5 4 12) (.l 5 1 3) (.l 5 12 0)) (.l 4 12 3) (.l 4 1 0) (.l 4 0 3) (.l 4 12 1)) (.l 1 12 3)) (.l 0 12 3) (.b 1 (.b 5 (.l 5 12 3) (.l 5 0 12) (.l 5 0 12) (.b 7 (.l 7 12 3) (.l 7 5 12) (.l 7 5 12) (.b 11 (.l 11 5 0) (.l 11 7 12) (.l 11 7 12) (.l 11 12 3) (.l 11 0 1) (.l 11 0 12) (.l 11 0 12) (.l 11 12 3)) (.l 7 12 3) (.l 7 0 12) (.l 7 0 12) (.l 7 0 1)) (.l 5 12 3) (.l 5 1 12) (.l 5 1 12) (.b 7 (.l 7 12 3) (.l 7 5 12) (.l 7 5 12) (.b 11 (.l 11 5 1) (.l 11 7 12) (.l 11 7 12) (.l 11 12 3) (.l 11 0 1) (.l 11 0 12) (.l 11 0 12) (.l 11 12 3)) (.l 7 12 3) (.l 7 0 12) (.l 7 0 12) (.l 7 0 1))) (.b 2 (.l 2 12 1) (.b 10 (.l 10 12 3) (.l 10 3 2) (.l 10 2 1) (.l 10 12 2) (.l 10 12 3) (.l 10 3 2) (.l 10 0 12) (.l 10 12 2)) (.l 2 3 1) (.l 2 12 3) (.l 2 12 1) (.l 2 0 12) (.l 2 3 1) (.l 2 12 3)) (.b 2 (.l 2 12 1) (.b 8 (.l 8 3 2) (.l 8 12 3) (.l 8 12 2) (.l 8 1 3) (.l 8 3 2) (.l 8 12 3) (.l 8 12 2) (.l 8 0 12)) (.b 10 (.l 10 12 3) (.l 10 2 1) (.l 10 1 3) (.l 10 12 2) (.l 10 12 3) (.l 10 0 12) (.l 10 0 12) (.l 10 12 2)) (.l 2 12 3) (.l 2 12 1) (.l 2 0 12) (.l 2 0 12) (.l 2 12 3)) (.l 1 12 3) (.b 6 (.l 6 12 3) (.l 6 1 12) (.l 6 1 12) (.l 6 1 0) (.l 6 12 3) (.l 6 0 12) (.l 6 0 12) (.b 2 (.l 2 6 0) (.b 10 (.l 10 12 3) (.l 10 3 2) (.l 10 6 12) (.l 10 12 2) (.l 10 12 3) (.l 10 3 2) (.l 10 0 12) (.l 10 12 2)) (.b 10 (.l 10 12 3) (.l 10 6 12) (.l 10 6 12) (.l 10 12 2) (.l 10 12 3) (.l 10 0 12) (.l 10 0 12) (.l 10 12 2)) (.l 2 12 3) (.l 2 1 6) (.l 2 0 12) (.l 2 0 12) (.l 2 12 3))) (.l 1 0 12) (.l 1 0 12) (.l 1 12 3)) (.b 1 (.l 1 12 0) (.b 2 (.l 2 12 0) (.b 10 (.l 10 12 3) (.l 10 3 2) (.l 10 2 0) (.l 10 12 2) (.l 10 12 3) (.l 10 3 0) (.l 10 2 1) (.l 10 12 0)) (.l 2 3 0) (.l 2 12 3) (.l 2 12 1) (.l 2 1 0) (.l 2 3 1) (.l 2 12 3)) (.l 1 3 0) (.l 1 12 3) (.b 2 (.l 2 12 0) (.b 10 (.l 10 12 3) (.l 10 3 2) (.l 10 2 0) (.l 10 12 2) (.l 10 12 3) (.l 10 3 0) (.l 10 1 12) (.l 10 12 0)) (.l 2 3 0) (.l 2 12 3) (.b 5 (.l 5 12 3) (.l 5 3 0) (.l 5 1 12) (.l 5 12 0) (.l 5 12 3) (.l 5 2 12) (.l 5 2 12) (.l 5 2 1)) (.l 2 1 12) (.l 2 1 12) (.l 2 12 3)) (.b 6 (.l 6 12 3) (.l 6 3 1) (.b 2 (.l 2 12 0) (.b 8 (.l 8 3 0) (.l 8 12 3) (.l 8 12 0) (.b 4 (.l 4 12 3) (.b 9 (.l 9 4 3) (.l 9 12 6) (.l 9 12 3) (.l 9 3 8) (.l 9 0 6) (.l 9 12 0) (.l 9 12 3) (.l 9 3 0)) (.l 4 8 0) (.l 4 12 6) (.l 4 12 3) (.l 4 3 0) (.l 4 0 6) (.l 4 12 0)) (.l 8 3 6) (.l 8 12 3) (.l 8 12 2) (.l 8 6 1)) (.l 2 3 0) (.l 2 12 3) (.b 5 (.l 5 12 3) (.l 5 3 0) (.l 5 0 6) (.l 5 12 0) (.l 5 12 3) (.l 5 2 12) (.l 5 2 12) (.l 5 12 6)) (.l 2 6 1) (.l 2 3 6) (.l 2 12 3)) (.l 6 12 1) (.l 6 12 3) (.l 6 3 0) (.l 6 0 1) (.l 6 12 0)) (.b 6 (.l 6 12 3) (.b 4 (.l 4 12 3) (.b 9 (.l 9 4 3) (.l 9 12 1) (.l 9 12 3) (.l 9 1 4) (.l 9 1 3) (.l 9 12 0) (.l 9 12 3) (.l 9 3 0)) (.l 4 1 3) (.l 4 12 6) (.l 4 12 3) (.l 4 3 0) (.l 4 6 3) (.l 4 12 0)) (.b 4 (.l 4 12 3) (.b 9 (.l 9 4 3) (.l 9 12 1) (.l 9 12 3) (.l 9 1 4) (.l 9 0 6) (.l 9 12 0) (.l 9 12 3) (.l 9 3 0)) (.l 4 1 3) (.l 4 12 6) (.l 4 12 3) (.l 4 3 0) (.l 4 0 6) (.l 4 12 0)) (.l 6 12 1) (.l 6 12 3) (.l 6 3 0) (.l 6 1 3) (.l 6 12 0)) (.l 1 12 3)) (.b 1 (.l 1 12 0) (.b 2 (.l 2 12 0) (.b 10 (.l 10 12 3) (.l 10 3 2) (.l 10 0 3) (.l 10 12 2) (.l 10 12 3) (.l 10 3 2) (.l 10 2 1) (.l 10 12 0)) (.l 2 3 1) (.l 2 12 3) (.l 2 12 1) (.l 2 0 3) (.l 2 3 1) (.l 2 12 3)) (.b 2 (.l 2 12 0) (.b 8 (.l 8 3 2) (.l 8 12 3) (.l 8 12 2) (.l 8 0 3) (.l 8 3 2) (.l 8 12 3) (.l 8 12 0) (.l 8 1 3)) (.b 10 (.l 10 12 3) (.l 10 2 0) (.l 10 0 3) (.l 10 12 2) (.l 10 12 3) (.l 10 2 1) (.l 10 1 3) (.l 10 12 0)) (.l 2 12 3) (.l 2 12 1) (.l 2 0 3) (.l 2 1 0) (.l 2 12 3)) (.l 1 12 3) (.b 4 (.l 4 12 3) (.b 9 (.l 9 4 3) (.l 9 12 0) (.l 9 12 3) (.l 9 0 4) (.l 9 0 3) (.l 9 12 4) (.l 9 12 3) (.l 9 1 12)) (.l 4 0 3) (.b 6 (.l 6 12 3) (.l 6 1 12) (.l 6 0 3) (.l 6 1 4) (.l 6 12 3) (.l 6 4 12) (.l 6 4 12) (.l 6 12 0)) (.l 4 12 3) (.l 4 1 12) (.l 4 1 12) (.l 4 12 0)) (.l 1 0 3) (.b 6 (.l 6 12 3) (.b 4 (.l 4 12 3) (.b 9 (.l 9 4 3) (.l 9 12 0) (.l 9 12 3) (.l 9 0 4) (.l 9 0 3) (.l 9 12 4) (.l 9 12 3) (.l 9 6 1)) (.l 4 0 3) (.l 4 12 6) (.l 4 12 3) (.l 4 0 6) (.l 4 6 3) (.l 4 12 0)) (.l 6 0 3) (.l 6 12 1) (.l 6 12 3) (.l 6 0 1) (.l 6 1 3) (.l 6 12 0)) (.l 1 12 3)) (.l 0 12 3)

private lemma t13Cert3_3_1_valid :
    t13Cert3_3_1.check ((Assign13_3.empty.set 12 .c3).set 3 .c1) = true := by
  decide +kernel

private def t13Cert3_3_3 : Cert13_3 :=
  .b 4 (.b 0 (.b 5 (.l 5 0 3) (.l 5 3 12) (.l 5 3 12) (.l 5 0 3) (.l 5 0 3) (.l 5 3 12) (.l 5 3 12) (.l 5 0 3)) (.l 0 4 12) (.l 0 4 12) (.b 5 (.l 5 0 3) (.l 5 3 12) (.l 5 3 12) (.l 5 0 3) (.l 5 0 3) (.l 5 3 12) (.l 5 3 12) (.l 5 0 3)) (.b 5 (.l 5 0 3) (.l 5 3 12) (.l 5 3 12) (.l 5 0 3) (.b 8 (.l 8 3 12) (.l 8 4 5) (.l 8 4 5) (.l 8 3 12) (.l 8 3 12) (.l 8 0 3) (.l 8 0 3) (.l 8 3 12)) (.l 5 3 12) (.l 5 3 12) (.b 1 (.l 1 3 5) (.l 1 4 12) (.l 1 4 12) (.l 1 3 5) (.b 6 (.l 6 1 3) (.l 6 3 12) (.l 6 3 12) (.l 6 1 3) (.l 6 0 3) (.l 6 3 12) (.l 6 3 12) (.l 6 0 3)) (.l 1 4 12) (.l 1 4 12) (.b 6 (.l 6 1 3) (.l 6 3 12) (.l 6 3 12) (.l 6 1 3) (.l 6 0 3) (.l 6 3 12) (.l 6 3 12) (.l 6 0 3)))) (.l 0 4 12) (.l 0 4 12) (.b 5 (.l 5 0 3) (.l 5 3 12) (.l 5 3 12) (.l 5 0 3) (.b 1 (.l 1 3 5) (.l 1 4 12) (.l 1 4 12) (.l 1 3 5) (.b 6 (.l 6 1 3) (.l 6 3 12) (.l 6 3 12) (.l 6 1 3) (.l 6 0 3) (.l 6 3 12) (.l 6 3 12) (.l 6 0 3)) (.l 1 4 12) (.l 1 4 12) (.b 6 (.l 6 1 3) (.l 6 3 12) (.l 6 3 12) (.l 6 1 3) (.l 6 0 3) (.l 6 3 12) (.l 6 3 12) (.l 6 0 3))) (.l 5 3 12) (.l 5 3 12) (.b 8 (.l 8 3 12) (.l 8 0 3) (.l 8 0 3) (.l 8 3 12) (.l 8 3 12) (.l 8 4 5) (.l 8 4 5) (.l 8 3 12)))) (.l 4 3 12) (.l 4 3 12) (.b 9 (.l 9 4 12) (.l 9 3 4) (.l 9 3 4) (.l 9 4 12) (.l 9 4 12) (.l 9 3 4) (.l 9 3 4) (.l 9 4 12)) (.b 0 (.b 5 (.l 5 0 3) (.l 5 3 12) (.l 5 3 12) (.l 5 0 3) (.l 5 0 3) (.l 5 3 12) (.l 5 3 12) (.l 5 0 3)) (.l 0 4 12) (.l 0 4 12) (.b 5 (.l 5 0 3) (.l 5 3 12) (.l 5 3 12) (.l 5 0 3) (.l 5 0 3) (.l 5 3 12) (.l 5 3 12) (.l 5 0 3)) (.l 0 3 4) (.b 5 (.b 2 (.l 2 12 0) (.l 2 4 12) (.l 2 4 12) (.b 8 (.l 8 3 12) (.l 8 4 5) (.l 8 12 0) (.l 8 3 12) (.l 8 3 12) (.l 8 12 0) (.l 8 2 3) (.l 8 3 12)) (.l 2 3 4) (.l 2 5 12) (.l 2 5 12) (.l 2 12 0)) (.l 5 3 12) (.l 5 3 12) (.l 5 12 0) (.l 5 12 0) (.l 5 3 12) (.l 5 3 12) (.b 2 (.l 2 12 0) (.l 2 4 12) (.l 2 4 12) (.b 8 (.l 8 3 12) (.l 8 2 3) (.l 8 12 0) (.l 8 3 12) (.l 8 3 12) (.l 8 12 0) (.l 8 2 3) (.l 8 3 12)) (.l 2 3 4) (.l 2 5 12) (.l 2 5 12) (.l 2 12 0))) (.b 5 (.b 2 (.l 2 12 0) (.l 2 4 12) (.l 2 4 12) (.b 8 (.l 8 3 12) (.l 8 12 0) (.l 8 4 5) (.l 8 3 12) (.l 8 3 12) (.l 8 2 3) (.l 8 12 0) (.l 8 3 12)) (.l 2 3 4) (.l 2 5 12) (.l 2 5 12) (.l 2 12 0)) (.l 5 3 12) (.l 5 3 12) (.l 5 12 0) (.l 5 12 0) (.l 5 3 12) (.l 5 3 12) (.b 2 (.l 2 12 0) (.l 2 4 12) (.l 2 4 12) (.b 8 (.l 8 3 12) (.l 8 12 0) (.l 8 2 3) (.l 8 3 12) (.l 8 3 12) (.l 8 2 3) (.l 8 12 0) (.l 8 3 12)) (.l 2 3 4) (.l 2 5 12) (.l 2 5 12) (.l 2 12 0))) (.l 0 3 4)) (.l 4 3 12) (.l 4 3 12) (.b 0 (.b 5 (.l 5 0 3) (.l 5 3 12) (.l 5 3 12) (.l 5 0 3) (.l 5 0 3) (.l 5 3 12) (.l 5 3 12) (.l 5 0 3)) (.b 5 (.b 2 (.l 2 12 0) (.l 2 5 12) (.l 2 5 12) (.b 8 (.l 8 3 12) (.l 8 2 3) (.l 8 12 0) (.l 8 3 12) (.l 8 3 12) (.l 8 4 5) (.l 8 12 0) (.l 8 3 12)) (.l 2 12 0) (.l 2 4 12) (.l 2 4 12) (.l 2 3 4)) (.l 5 3 12) (.l 5 3 12) (.l 5 12 0) (.b 2 (.l 2 12 0) (.l 2 5 12) (.l 2 5 12) (.b 8 (.l 8 3 12) (.l 8 2 3) (.l 8 12 0) (.l 8 3 12) (.l 8 3 12) (.l 8 2 3) (.l 8 12 0) (.l 8 3 12)) (.l 2 12 0) (.l 2 4 12) (.l 2 4 12) (.l 2 3 4)) (.l 5 3 12) (.l 5 3 12) (.l 5 12 0)) (.b 5 (.b 2 (.l 2 12 0) (.l 2 5 12) (.l 2 5 12) (.b 8 (.l 8 3 12) (.l 8 12 0) (.l 8 2 3) (.l 8 3 12) (.l 8 3 12) (.l 8 12 0) (.l 8 4 5) (.l 8 3 12)) (.l 2 12 0) (.l 2 4 12) (.l 2 4 12) (.l 2 3 4)) (.l 5 3 12) (.l 5 3 12) (.l 5 12 0) (.b 2 (.l 2 12 0) (.l 2 5 12) (.l 2 5 12) (.b 8 (.l 8 3 12) (.l 8 12 0) (.l 8 2 3) (.l 8 3 12) (.l 8 3 12) (.l 8 12 0) (.l 8 2 3) (.l 8 3 12)) (.l 2 12 0) (.l 2 4 12) (.l 2 4 12) (.l 2 3 4)) (.l 5 3 12) (.l 5 3 12) (.l 5 12 0)) (.b 5 (.l 5 0 3) (.l 5 3 12) (.l 5 3 12) (.l 5 0 3) (.l 5 0 3) (.l 5 3 12) (.l 5 3 12) (.l 5 0 3)) (.l 0 3 4) (.l 0 4 12) (.l 0 4 12) (.l 0 3 4))

private lemma t13Cert3_3_3_valid :
    t13Cert3_3_3.check ((Assign13_3.empty.set 12 .c3).set 3 .c3) = true := by
  decide +kernel

private def t13Cert3_3_4 : Cert13_3 :=
  .b 0 (.b 5 (.l 5 0 3) (.l 5 0 12) (.l 5 0 12) (.l 5 0 3) (.b 1 (.b 6 (.l 6 1 3) (.l 6 1 12) (.l 6 1 12) (.l 6 1 3) (.l 6 5 0) (.l 6 3 12) (.l 6 3 12) (.l 6 5 0)) (.l 1 3 12) (.l 1 3 12) (.b 2 (.l 2 5 0) (.l 2 3 12) (.l 2 3 12) (.l 2 5 0) (.b 8 (.l 8 3 12) (.l 8 3 2) (.l 8 3 2) (.l 8 3 12) (.l 8 5 12) (.l 8 5 3) (.l 8 5 3) (.l 8 5 12)) (.l 2 1 12) (.l 2 1 12) (.b 6 (.l 6 1 3) (.l 6 2 12) (.l 6 2 12) (.l 6 1 3) (.l 6 5 0) (.l 6 3 12) (.l 6 3 12) (.l 6 5 0))) (.l 1 5 3) (.l 1 5 12) (.l 1 5 12) (.l 1 5 3)) (.l 5 3 12) (.l 5 3 12) (.b 2 (.l 2 5 0) (.l 2 3 12) (.l 2 3 12) (.l 2 5 0) (.b 6 (.b 8 (.l 8 3 12) (.l 8 3 2) (.l 8 3 2) (.l 8 3 12) (.l 8 5 12) (.l 8 2 6) (.l 8 2 6) (.l 8 5 12)) (.l 6 5 12) (.l 6 5 12) (.b 1 (.l 1 3 6) (.l 1 3 12) (.l 1 3 12) (.l 1 3 6) (.l 1 5 3) (.l 1 6 12) (.l 1 6 12) (.l 1 5 3)) (.l 6 5 0) (.l 6 3 12) (.l 6 3 12) (.l 6 5 0)) (.l 2 5 12) (.l 2 5 12) (.b 1 (.b 6 (.l 6 1 3) (.l 6 5 12) (.l 6 5 12) (.l 6 1 3) (.l 6 5 0) (.l 6 3 12) (.l 6 3 12) (.l 6 5 0)) (.l 1 3 12) (.l 1 3 12) (.b 6 (.l 6 1 3) (.l 6 5 12) (.l 6 5 12) (.l 6 1 3) (.l 6 5 0) (.l 6 3 12) (.l 6 3 12) (.l 6 5 0)) (.l 1 5 3) (.l 1 2 12) (.l 1 2 12) (.l 1 5 3)))) (.l 0 3 12) (.l 0 3 12) (.b 1 (.b 5 (.l 5 0 3) (.l 5 1 12) (.l 5 1 12) (.l 5 0 3) (.b 6 (.l 6 1 3) (.l 6 0 12) (.l 6 0 12) (.l 6 1 3) (.l 6 5 0) (.l 6 3 12) (.l 6 3 12) (.l 6 5 0)) (.l 5 3 12) (.l 5 3 12) (.b 6 (.l 6 1 3) (.l 6 0 12) (.l 6 0 12) (.l 6 1 3) (.l 6 5 0) (.l 6 3 12) (.l 6 3 12) (.l 6 5 0))) (.l 1 3 12) (.l 1 3 12) (.b 6 (.l 6 1 3) (.l 6 0 12) (.l 6 0 12) (.l 6 1 3) (.b 5 (.l 5 0 3) (.l 5 6 12) (.l 5 6 12) (.l 5 0 3) (.l 5 0 6) (.l 5 3 12) (.l 5 3 12) (.l 5 0 6)) (.l 6 3 12) (.l 6 3 12) (.b 2 (.l 2 6 1) (.l 2 3 12) (.l 2 3 12) (.l 2 6 1) (.b 8 (.l 8 3 12) (.l 8 3 2) (.l 8 3 2) (.l 8 3 12) (.l 8 6 12) (.l 8 0 3) (.l 8 0 3) (.l 8 6 12)) (.l 2 0 12) (.l 2 0 12) (.b 5 (.l 5 0 3) (.l 5 2 12) (.l 5 2 12) (.l 5 0 3) (.l 5 0 6) (.l 5 3 12) (.l 5 3 12) (.l 5 0 6)))) (.b 5 (.l 5 0 3) (.l 5 1 12) (.l 5 1 12) (.l 5 0 3) (.l 5 3 1) (.l 5 3 12) (.l 5 3 12) (.l 5 3 1)) (.l 1 0 12) (.l 1 0 12) (.b 2 (.l 2 3 1) (.l 2 3 12) (.l 2 3 12) (.l 2 3 1) (.b 8 (.l 8 3 12) (.l 8 3 2) (.l 8 3 2) (.l 8 3 12) (.l 8 1 12) (.l 8 0 3) (.l 8 0 3) (.l 8 1 12)) (.l 2 0 12) (.l 2 0 12) (.b 5 (.l 5 0 3) (.l 5 2 12) (.l 5 2 12) (.l 5 0 3) (.l 5 3 1) (.l 5 3 12) (.l 5 3 12) (.l 5 3 1)))) (.b 1 (.l 1 3 0) (.l 1 3 12) (.l 1 3 12) (.l 1 3 0) (.b 6 (.l 6 1 0) (.l 6 1 12) (.l 6 1 12) (.l 6 1 0) (.l 6 3 1) (.l 6 3 12) (.l 6 3 12) (.l 6 3 1)) (.l 1 0 12) (.l 1 0 12) (.b 2 (.l 2 3 0) (.l 2 3 12) (.l 2 3 12) (.l 2 3 0) (.b 8 (.l 8 3 12) (.l 8 3 0) (.l 8 3 0) (.l 8 3 12) (.l 8 0 12) (.l 8 2 1) (.l 8 2 1) (.l 8 0 12)) (.l 2 0 12) (.l 2 0 12) (.b 6 (.l 6 1 0) (.l 6 2 12) (.l 6 2 12) (.l 6 1 0) (.l 6 3 1) (.l 6 3 12) (.l 6 3 12) (.l 6 3 1)))) (.b 1 (.l 1 12 0) (.l 1 3 12) (.l 1 3 12) (.b 2 (.l 2 12 0) (.l 2 3 12) (.l 2 3 12) (.b 5 (.l 5 1 3) (.l 5 2 12) (.l 5 2 12) (.l 5 12 0) (.l 5 12 0) (.l 5 3 12) (.l 5 3 12) (.l 5 1 2)) (.b 8 (.l 8 3 12) (.l 8 3 2) (.l 8 12 0) (.l 8 3 12) (.l 8 2 12) (.l 8 12 0) (.l 8 1 3) (.l 8 2 12)) (.l 2 1 12) (.l 2 1 12) (.l 2 12 0)) (.b 2 (.l 2 12 0) (.l 2 3 12) (.l 2 3 12) (.l 2 3 1) (.b 10 (.l 10 12 0) (.l 10 2 12) (.l 10 2 12) (.l 10 2 1) (.l 10 3 2) (.l 10 3 12) (.l 10 3 12) (.l 10 12 0)) (.l 2 1 12) (.l 2 1 12) (.l 2 12 0)) (.b 6 (.l 6 12 0) (.l 6 0 1) (.b 2 (.l 2 12 0) (.l 2 3 12) (.l 2 3 12) (.l 2 12 6) (.b 5 (.b 8 (.l 8 3 12) (.l 8 12 6) (.l 8 12 0) (.l 8 3 12) (.l 8 0 6) (.l 8 12 0) (.l 8 2 5) (.l 8 6 1)) (.l 5 6 1) (.l 5 0 6) (.l 5 12 0) (.l 5 12 0) (.l 5 3 12) (.l 5 3 12) (.l 5 12 6)) (.l 2 6 1) (.l 2 0 6) (.l 2 12 0)) (.l 6 12 1) (.l 6 12 1) (.l 6 3 12) (.l 6 3 12) (.l 6 12 0)) (.b 6 (.l 6 12 0) (.b 2 (.l 2 12 0) (.l 2 3 12) (.l 2 3 12) (.l 2 12 6) (.b 8 (.l 8 3 12) (.l 8 12 1) (.l 8 12 0) (.l 8 3 12) (.l 8 2 12) (.l 8 12 0) (.l 8 12 1) (.l 8 6 0)) (.l 2 1 0) (.l 2 6 1) (.l 2 12 0)) (.b 2 (.l 2 12 0) (.l 2 3 12) (.l 2 3 12) (.l 2 12 6) (.b 8 (.l 8 3 12) (.l 8 12 1) (.l 8 12 0) (.l 8 3 12) (.l 8 0 6) (.l 8 12 0) (.l 8 12 1) (.l 8 2 12)) (.l 2 1 0) (.l 2 0 6) (.l 2 12 0)) (.l 6 12 1) (.l 6 12 1) (.l 6 3 12) (.l 6 3 12) (.l 6 12 0)) (.l 1 12 0)) (.b 1 (.l 1 12 0) (.l 1 3 12) (.l 1 3 12) (.b 2 (.l 2 12 0) (.l 2 3 12) (.l 2 3 12) (.b 5 (.l 5 1 3) (.l 5 2 12) (.l 5 2 12) (.l 5 12 0) (.l 5 12 0) (.l 5 3 12) (.l 5 3 12) (.l 5 1 2)) (.b 8 (.l 8 3 12) (.l 8 12 0) (.l 8 3 2) (.l 8 3 12) (.l 8 2 12) (.l 8 1 3) (.l 8 12 0) (.l 8 2 12)) (.l 2 1 12) (.l 2 1 12) (.l 2 12 0)) (.b 2 (.l 2 12 0) (.l 2 3 12) (.l 2 3 12) (.l 2 3 1) (.b 10 (.l 10 12 0) (.l 10 2 12) (.l 10 2 12) (.l 10 2 1) (.l 10 3 2) (.l 10 3 12) (.l 10 3 12) (.l 10 12 0)) (.l 2 1 12) (.l 2 1 12) (.l 2 12 0)) (.b 6 (.l 6 12 0) (.b 2 (.l 2 12 0) (.l 2 3 12) (.l 2 3 12) (.l 2 12 6) (.b 8 (.l 8 3 12) (.l 8 12 0) (.l 8 12 1) (.l 8 3 12) (.l 8 0 6) (.l 8 12 1) (.l 8 12 0) (.l 8 2 12)) (.l 2 0 6) (.l 2 1 0) (.l 2 12 0)) (.b 2 (.l 2 12 0) (.l 2 3 12) (.l 2 3 12) (.l 2 12 6) (.b 8 (.l 8 3 12) (.l 8 12 0) (.l 8 12 1) (.l 8 3 12) (.l 8 2 12) (.l 8 12 1) (.l 8 12 0) (.l 8 6 0)) (.l 2 6 1) (.l 2 1 0) (.l 2 12 0)) (.l 6 12 1) (.l 6 12 1) (.l 6 3 12) (.l 6 3 12) (.l 6 12 0)) (.b 6 (.l 6 12 0) (.b 2 (.l 2 12 0) (.l 2 3 12) (.l 2 3 12) (.l 2 12 6) (.b 5 (.b 8 (.l 8 3 12) (.l 8 12 0) (.l 8 12 6) (.l 8 3 12) (.l 8 0 6) (.l 8 2 5) (.l 8 12 0) (.l 8 6 1)) (.l 5 0 6) (.l 5 6 1) (.l 5 12 0) (.l 5 12 0) (.l 5 3 12) (.l 5 3 12) (.l 5 12 6)) (.l 2 0 6) (.l 2 6 1) (.l 2 12 0)) (.l 6 0 1) (.l 6 12 1) (.l 6 12 1) (.l 6 3 12) (.l 6 3 12) (.l 6 12 0)) (.l 1 12 0)) (.b 1 (.l 1 3 0) (.l 1 3 12) (.l 1 3 12) (.l 1 3 0) (.b 6 (.l 6 1 0) (.l 6 0 12) (.l 6 0 12) (.l 6 1 0) (.l 6 3 1) (.l 6 3 12) (.l 6 3 12) (.l 6 3 1)) (.b 4 (.l 4 12 1) (.l 4 0 12) (.l 4 0 12) (.b 5 (.l 5 0 4) (.l 5 4 12) (.l 5 4 12) (.l 5 12 1) (.l 5 12 1) (.l 5 3 12) (.l 5 3 12) (.l 5 3 0)) (.b 9 (.l 9 4 12) (.l 9 4 3) (.l 9 12 1) (.l 9 4 12) (.l 9 3 12) (.l 9 12 1) (.l 9 3 0) (.l 9 3 12)) (.l 4 3 12) (.l 4 3 12) (.l 4 12 1)) (.b 4 (.l 4 12 1) (.l 4 0 12) (.l 4 0 12) (.b 5 (.l 5 0 4) (.l 5 4 12) (.l 5 4 12) (.l 5 12 1) (.l 5 12 1) (.l 5 3 12) (.l 5 3 12) (.l 5 3 0)) (.b 9 (.l 9 4 12) (.l 9 12 1) (.l 9 4 3) (.l 9 4 12) (.l 9 3 12) (.l 9 3 0) (.l 9 12 1) (.l 9 3 12)) (.l 4 3 12) (.l 4 3 12) (.l 4 12 1)) (.b 6 (.l 6 1 0) (.l 6 0 12) (.l 6 0 12) (.l 6 1 0) (.l 6 3 1) (.l 6 3 12) (.l 6 3 12) (.l 6 3 1)))

private lemma t13Cert3_3_4_valid :
    t13Cert3_3_4.check ((Assign13_3.empty.set 12 .c3).set 3 .c4) = true := by
  decide +kernel

private def t13Cert3_3_5 : Cert13_3 :=
  .b 0 (.b 5 (.l 5 12 3) (.l 5 0 12) (.l 5 0 12) (.b 1 (.b 6 (.l 6 12 3) (.l 6 5 12) (.l 6 5 12) (.b 7 (.l 7 12 3) (.l 7 5 12) (.l 7 5 12) (.b 11 (.l 11 5 0) (.l 11 7 12) (.l 11 7 12) (.l 11 12 3) (.l 11 12 3) (.l 11 7 12) (.l 11 7 12) (.l 11 5 0)) (.b 2 (.l 2 5 0) (.l 2 7 12) (.l 2 7 12) (.l 2 12 3) (.l 2 12 3) (.b 10 (.l 10 12 3) (.l 10 5 12) (.l 10 5 12) (.l 10 12 2) (.l 10 12 2) (.l 10 5 12) (.l 10 5 12) (.l 10 12 3)) (.b 10 (.l 10 12 3) (.l 10 5 12) (.l 10 5 12) (.l 10 12 2) (.l 10 12 2) (.l 10 5 12) (.l 10 5 12) (.l 10 12 3)) (.l 2 5 0)) (.l 7 5 12) (.l 7 5 12) (.l 7 12 3)) (.b 7 (.l 7 12 3) (.l 7 5 12) (.l 7 5 12) (.b 11 (.l 11 5 0) (.l 11 6 12) (.l 11 6 12) (.l 11 12 3) (.l 11 12 3) (.l 11 7 12) (.l 11 7 12) (.l 11 5 0)) (.l 7 6 1) (.l 7 5 12) (.l 7 5 12) (.l 7 12 3)) (.l 6 5 12) (.l 6 5 12) (.l 6 12 3)) (.l 1 5 12) (.l 1 5 12) (.l 1 12 3) (.l 1 12 3) (.l 1 5 12) (.l 1 5 12) (.b 2 (.l 2 5 0) (.l 2 1 12) (.l 2 1 12) (.l 2 12 3) (.l 2 12 3) (.b 10 (.l 10 12 3) (.l 10 5 12) (.l 10 5 12) (.l 10 12 2) (.l 10 12 2) (.l 10 5 12) (.l 10 5 12) (.l 10 12 3)) (.b 10 (.l 10 12 3) (.l 10 5 12) (.l 10 5 12) (.l 10 12 2) (.l 10 12 2) (.l 10 5 12) (.l 10 5 12) (.l 10 12 3)) (.l 2 5 0))) (.b 1 (.b 6 (.l 6 12 3) (.l 6 1 12) (.l 6 1 12) (.b 7 (.l 7 12 3) (.l 7 6 12) (.l 7 6 12) (.b 11 (.l 11 5 0) (.l 11 5 12) (.l 11 5 12) (.l 11 12 3) (.l 11 12 3) (.l 11 7 12) (.l 11 7 12) (.l 11 6 1)) (.l 7 5 0) (.l 7 5 12) (.l 7 5 12) (.l 7 12 3)) (.l 6 5 0) (.l 6 5 12) (.l 6 5 12) (.l 6 12 3)) (.b 4 (.l 4 12 3) (.l 4 5 12) (.l 4 5 12) (.l 4 5 0) (.l 4 12 1) (.b 9 (.l 9 4 1) (.l 9 12 4) (.l 9 12 3) (.l 9 3 4) (.l 9 3 1) (.l 9 12 3) (.l 9 12 1) (.l 9 5 12)) (.l 4 3 1) (.l 4 12 3)) (.b 2 (.l 2 12 1) (.l 2 5 12) (.l 2 5 12) (.l 2 12 3) (.l 2 12 3) (.b 8 (.b 4 (.l 4 12 3) (.l 4 5 12) (.l 4 5 12) (.l 4 12 8) (.l 4 12 1) (.b 6 (.l 6 12 3) (.b 10 (.l 10 12 3) (.l 10 6 1) (.l 10 1 3) (.l 10 12 2) (.l 10 12 1) (.l 10 5 12) (.l 10 5 12) (.l 10 12 3)) (.l 6 8 3) (.l 6 12 1) (.l 6 5 0) (.l 6 5 12) (.l 6 5 12) (.l 6 12 3)) (.l 4 1 8) (.l 4 12 3)) (.l 8 12 3) (.l 8 12 2) (.l 8 1 3) (.l 8 5 12) (.l 8 12 1) (.l 8 12 3) (.l 8 5 12)) (.l 2 1 3) (.b 6 (.l 6 12 3) (.l 6 2 12) (.l 6 2 12) (.l 6 12 1) (.l 6 5 0) (.l 6 5 12) (.l 6 5 12) (.l 6 12 3))) (.l 1 12 3) (.l 1 12 3) (.l 1 5 12) (.l 1 5 12) (.l 1 5 0)) (.l 5 0 12) (.l 5 0 12) (.l 5 12 3)) (.b 1 (.l 1 12 0) (.b 6 (.l 6 12 3) (.l 6 3 1) (.l 6 1 0) (.l 6 12 1) (.l 6 12 0) (.b 4 (.l 4 12 3) (.l 4 3 6) (.l 4 6 0) (.l 4 12 6) (.l 4 12 0) (.b 9 (.l 9 4 0) (.l 9 12 4) (.l 9 12 3) (.l 9 3 4) (.l 9 3 0) (.l 9 12 3) (.l 9 12 0) (.l 9 1 6)) (.l 4 3 0) (.l 4 12 3)) (.l 6 3 0) (.l 6 12 3)) (.l 1 3 0) (.l 1 12 3) (.l 1 12 3) (.b 2 (.l 2 12 0) (.l 2 1 3) (.l 2 3 0) (.l 2 12 3) (.l 2 12 3) (.b 10 (.l 10 12 3) (.l 10 1 2) (.l 10 2 3) (.l 10 12 2) (.l 10 12 0) (.l 10 2 3) (.l 10 3 0) (.l 10 12 3)) (.l 2 1 3) (.l 2 12 1)) (.b 2 (.l 2 12 0) (.l 2 0 1) (.l 2 3 0) (.l 2 12 3) (.l 2 12 3) (.b 8 (.l 8 3 0) (.l 8 12 3) (.l 8 12 0) (.l 8 2 3) (.l 8 2 3) (.l 8 12 2) (.l 8 12 3) (.l 8 3 1)) (.b 10 (.l 10 12 3) (.l 10 3 1) (.l 10 1 2) (.l 10 12 2) (.l 10 12 0) (.l 10 0 2) (.l 10 3 0) (.l 10 12 3)) (.l 2 12 1)) (.b 4 (.l 4 12 3) (.l 4 1 12) (.l 4 1 12) (.b 6 (.l 6 12 3) (.l 6 4 12) (.l 6 4 12) (.l 6 1 4) (.l 6 12 0) (.l 6 1 12) (.l 6 3 0) (.l 6 12 3)) (.l 4 12 0) (.b 9 (.l 9 4 0) (.l 9 12 4) (.l 9 12 3) (.l 9 3 4) (.l 9 3 0) (.l 9 12 3) (.l 9 12 0) (.l 9 1 12)) (.l 4 3 0) (.l 4 12 3))) (.b 1 (.l 1 12 0) (.b 6 (.l 6 12 3) (.l 6 3 1) (.l 6 0 3) (.l 6 12 1) (.l 6 12 0) (.b 4 (.l 4 12 3) (.l 4 3 6) (.l 4 0 3) (.l 4 12 6) (.l 4 12 0) (.b 9 (.l 9 4 1) (.l 9 12 0) (.l 9 12 3) (.l 9 3 4) (.l 9 3 1) (.l 9 12 3) (.l 9 12 1) (.l 9 0 3)) (.l 4 3 1) (.l 4 12 3)) (.b 4 (.l 4 12 3) (.l 4 6 0) (.l 4 0 3) (.l 4 12 6) (.l 4 12 0) (.b 9 (.l 9 4 1) (.l 9 12 0) (.l 9 12 3) (.l 9 3 4) (.l 9 3 1) (.l 9 12 3) (.l 9 12 1) (.l 9 0 3)) (.l 4 3 1) (.l 4 12 3)) (.l 6 12 3)) (.b 6 (.l 6 12 3) (.l 6 1 0) (.l 6 0 3) (.l 6 12 1) (.l 6 12 0) (.l 6 1 3) (.b 2 (.l 2 12 0) (.l 2 6 3) (.l 2 1 6) (.l 2 12 3) (.l 2 12 3) (.b 8 (.b 4 (.l 4 12 3) (.l 4 6 0) (.l 4 0 3) (.l 4 12 6) (.l 4 12 0) (.b 5 (.l 5 12 3) (.b 10 (.l 10 12 3) (.l 10 5 0) (.l 10 0 3) (.l 10 12 2) (.l 10 12 0) (.l 10 6 3) (.l 10 0 2) (.l 10 12 3)) (.l 5 8 3) (.l 5 12 0) (.l 5 12 6) (.l 5 0 3) (.l 5 6 0) (.l 5 12 3)) (.l 4 0 8) (.l 4 12 3)) (.l 8 12 3) (.l 8 12 2) (.l 8 0 3) (.l 8 6 3) (.l 8 12 0) (.l 8 12 3) (.l 8 0 2)) (.l 2 0 3) (.b 5 (.l 5 12 3) (.l 5 2 12) (.l 5 2 12) (.l 5 12 0) (.l 5 12 6) (.l 5 0 3) (.l 5 6 0) (.l 5 12 3))) (.l 6 12 3)) (.l 1 12 3) (.l 1 12 3) (.b 2 (.l 2 12 0) (.l 2 1 3) (.l 2 0 1) (.l 2 12 3) (.l 2 12 3) (.b 10 (.l 10 12 3) (.l 10 1 2) (.l 10 0 3) (.l 10 12 2) (.l 10 12 0) (.l 10 2 3) (.l 10 0 2) (.l 10 12 3)) (.l 2 0 3) (.l 2 12 1)) (.l 1 0 3) (.b 2 (.l 2 12 0) (.l 2 1 12) (.l 2 1 12) (.l 2 12 3) (.l 2 12 3) (.b 10 (.l 10 12 3) (.l 10 1 12) (.l 10 0 3) (.l 10 12 2) (.l 10 12 0) (.l 10 2 3) (.l 10 0 2) (.l 10 12 3)) (.l 2 0 3) (.b 5 (.l 5 12 3) (.l 5 2 12) (.l 5 2 12) (.l 5 12 0) (.l 5 2 1) (.l 5 0 3) (.l 5 1 12) (.l 5 12 3)))) (.l 0 12 3) (.l 0 12 3) (.b 1 (.l 1 12 0) (.l 1 0 3) (.b 2 (.l 2 12 0) (.l 2 0 3) (.b 6 (.l 6 12 3) (.l 6 0 2) (.l 6 2 3) (.l 6 12 1) (.l 6 12 2) (.l 6 1 3) (.l 6 0 1) (.l 6 12 3)) (.l 2 12 3) (.l 2 12 3) (.b 10 (.l 10 12 3) (.l 10 0 1) (.l 10 1 3) (.l 10 12 2) (.l 10 12 1) (.l 10 2 3) (.l 10 0 2) (.l 10 12 3)) (.l 2 0 3) (.l 2 12 0)) (.l 1 12 3) (.l 1 12 3) (.b 6 (.l 6 12 3) (.l 6 0 1) (.l 6 1 3) (.l 6 12 1) (.l 6 12 1) (.l 6 1 3) (.l 6 0 1) (.l 6 12 3)) (.l 1 0 3) (.l 1 12 0)) (.b 1 (.l 1 12 0) (.b 4 (.l 4 12 3) (.l 4 3 0) (.l 4 0 1) (.b 5 (.l 5 12 3) (.l 5 3 1) (.l 5 4 12) (.l 5 12 0) (.l 5 12 0) (.l 5 4 12) (.l 5 4 12) (.l 5 12 3)) (.l 4 12 1) (.b 9 (.l 9 4 0) (.l 9 12 0) (.l 9 12 3) (.l 9 3 4) (.l 9 3 1) (.l 9 12 3) (.l 9 12 0) (.l 9 4 0)) (.l 4 3 0) (.l 4 12 3)) (.b 4 (.l 4 12 3) (.l 4 3 0) (.l 4 1 3) (.b 5 (.l 5 12 3) (.l 5 4 12) (.l 5 4 12) (.l 5 12 0) (.l 5 12 0) (.l 5 1 3) (.l 5 4 12) (.l 5 12 3)) (.l 4 12 1) (.b 9 (.l 9 4 0) (.l 9 12 0) (.l 9 12 3) (.l 9 3 4) (.l 9 3 4) (.l 9 12 3) (.l 9 12 0) (.l 9 1 3)) (.l 4 3 0) (.l 4 12 3)) (.l 1 12 3) (.l 1 12 3) (.b 6 (.l 6 12 3) (.l 6 3 0) (.l 6 1 3) (.l 6 12 1) (.l 6 12 1) (.l 6 1 3) (.l 6 3 0) (.l 6 12 3)) (.b 6 (.l 6 12 3) (.l 6 3 0) (.l 6 0 1) (.l 6 12 1) (.l 6 12 1) (.l 6 0 1) (.l 6 3 0) (.l 6 12 3)) (.l 1 12 0)) (.b 1 (.b 5 (.l 5 12 3) (.l 5 1 12) (.l 5 1 12) (.b 7 (.l 7 12 3) (.l 7 0 12) (.l 7 0 12) (.b 11 (.l 11 5 0) (.l 11 0 12) (.l 11 0 12) (.l 11 12 3) (.l 11 12 3) (.l 11 7 12) (.l 11 7 12) (.l 11 0 1)) (.l 7 0 1) (.l 7 5 12) (.l 7 5 12) (.l 7 12 3)) (.b 7 (.l 7 12 3) (.l 7 0 12) (.l 7 0 12) (.b 11 (.l 11 5 1) (.l 11 0 12) (.l 11 0 12) (.l 11 12 3) (.l 11 12 3) (.l 11 7 12) (.l 11 7 12) (.l 11 0 1)) (.l 7 0 1) (.l 7 5 12) (.l 7 5 12) (.l 7 12 3)) (.l 5 0 12) (.l 5 0 12) (.l 5 12 3)) (.l 1 0 12) (.l 1 0 12) (.l 1 12 3) (.l 1 12 3) (.b 2 (.l 2 12 1) (.l 2 0 12) (.l 2 0 12) (.l 2 12 3) (.l 2 12 3) (.b 10 (.l 10 12 3) (.l 10 0 12) (.l 10 0 12) (.l 10 12 2) (.l 10 12 2) (.l 10 2 3) (.l 10 1 2) (.l 10 12 3)) (.l 2 1 3) (.l 2 12 1)) (.b 2 (.l 2 12 1) (.l 2 0 12) (.l 2 0 12) (.l 2 12 3) (.l 2 12 3) (.b 8 (.l 8 3 1) (.l 8 12 3) (.l 8 12 2) (.l 8 2 3) (.l 8 0 12) (.l 8 12 2) (.l 8 12 3) (.l 8 3 1)) (.b 10 (.l 10 12 3) (.l 10 3 1) (.l 10 0 12) (.l 10 12 2) (.l 10 12 2) (.l 10 1 2) (.l 10 3 1) (.l 10 12 3)) (.l 2 12 1)) (.b 6 (.l 6 12 3) (.l 6 0 12) (.l 6 0 12) (.l 6 1 0) (.b 2 (.l 2 6 0) (.l 2 0 12) (.l 2 0 12) (.l 2 12 3) (.l 2 12 3) (.b 10 (.l 10 12 3) (.l 10 0 12) (.l 10 0 12) (.l 10 12 2) (.l 10 12 2) (.l 10 6 12) (.l 10 6 12) (.l 10 12 3)) (.b 10 (.l 10 12 3) (.l 10 0 12) (.l 10 0 12) (.l 10 12 2) (.l 10 12 2) (.l 10 6 12) (.l 10 6 12) (.l 10 12 3)) (.l 2 1 6)) (.l 6 1 12) (.l 6 1 12) (.l 6 12 3)))

private lemma t13Cert3_3_5_valid :
    t13Cert3_3_5.check ((Assign13_3.empty.set 12 .c3).set 3 .c5) = true := by
  decide +kernel

private def t13Cert3_3_7 : Cert13_3 :=
  .b 0 (.b 5 (.l 5 0 3) (.l 5 3 12) (.l 5 3 12) (.l 5 0 3) (.b 2 (.l 2 5 0) (.l 2 5 12) (.l 2 5 12) (.l 2 5 0) (.b 1 (.b 6 (.l 6 1 3) (.l 6 3 12) (.l 6 3 12) (.l 6 1 3) (.l 6 5 0) (.l 6 5 12) (.l 6 5 12) (.l 6 5 0)) (.l 1 2 12) (.l 1 2 12) (.b 6 (.l 6 1 3) (.l 6 3 12) (.l 6 3 12) (.l 6 1 3) (.l 6 5 0) (.l 6 5 12) (.l 6 5 12) (.l 6 5 0)) (.l 1 5 3) (.l 1 3 12) (.l 1 3 12) (.l 1 5 3)) (.l 2 3 12) (.l 2 3 12) (.b 6 (.b 8 (.l 8 3 12) (.l 8 2 6) (.l 8 2 6) (.l 8 3 12) (.l 8 5 12) (.l 8 3 2) (.l 8 3 2) (.l 8 5 12)) (.l 6 3 12) (.l 6 3 12) (.b 1 (.l 1 3 6) (.l 1 6 12) (.l 1 6 12) (.l 1 3 6) (.l 1 5 3) (.l 1 3 12) (.l 1 3 12) (.l 1 5 3)) (.l 6 5 0) (.l 6 5 12) (.l 6 5 12) (.l 6 5 0))) (.l 5 0 12) (.l 5 0 12) (.b 1 (.b 6 (.l 6 1 3) (.l 6 3 12) (.l 6 3 12) (.l 6 1 3) (.l 6 5 0) (.l 6 1 12) (.l 6 1 12) (.l 6 5 0)) (.l 1 5 12) (.l 1 5 12) (.b 2 (.l 2 5 0) (.l 2 1 12) (.l 2 1 12) (.l 2 5 0) (.b 6 (.l 6 1 3) (.l 6 3 12) (.l 6 3 12) (.l 6 1 3) (.l 6 5 0) (.l 6 2 12) (.l 6 2 12) (.l 6 5 0)) (.l 2 3 12) (.l 2 3 12) (.b 8 (.l 8 3 12) (.l 8 5 3) (.l 8 5 3) (.l 8 3 12) (.l 8 5 12) (.l 8 3 2) (.l 8 3 2) (.l 8 5 12))) (.l 1 5 3) (.l 1 3 12) (.l 1 3 12) (.l 1 5 3))) (.b 1 (.l 1 12 0) (.b 6 (.l 6 12 0) (.l 6 3 12) (.l 6 3 12) (.l 6 12 1) (.l 6 12 0) (.b 2 (.l 2 12 0) (.l 2 1 6) (.l 2 6 0) (.l 2 12 6) (.l 2 12 0) (.l 2 3 12) (.l 2 3 12) (.b 5 (.b 8 (.l 8 3 12) (.l 8 2 5) (.l 8 12 0) (.l 8 3 12) (.l 8 6 0) (.l 8 12 6) (.l 8 12 0) (.l 8 1 6)) (.l 5 3 12) (.l 5 3 12) (.l 5 12 0) (.l 5 12 6) (.l 5 6 0) (.l 5 1 6) (.l 5 12 0))) (.l 6 1 0) (.l 6 12 1)) (.b 6 (.l 6 12 0) (.l 6 3 12) (.l 6 3 12) (.l 6 12 1) (.l 6 12 0) (.b 2 (.l 2 12 0) (.l 2 0 1) (.l 2 6 0) (.l 2 12 6) (.l 2 12 0) (.l 2 3 12) (.l 2 3 12) (.b 8 (.l 8 3 12) (.l 8 12 1) (.l 8 12 0) (.l 8 3 12) (.l 8 6 0) (.l 8 12 1) (.l 8 12 0) (.l 8 2 12))) (.b 2 (.l 2 12 0) (.l 2 0 1) (.l 2 1 6) (.l 2 12 6) (.l 2 12 0) (.l 2 3 12) (.l 2 3 12) (.b 8 (.l 8 3 12) (.l 8 12 1) (.l 8 12 0) (.l 8 3 12) (.l 8 2 12) (.l 8 12 1) (.l 8 12 0) (.l 8 0 6))) (.l 6 12 1)) (.b 2 (.l 2 12 0) (.l 2 1 12) (.l 2 1 12) (.b 5 (.l 5 1 3) (.l 5 3 12) (.l 5 3 12) (.l 5 12 0) (.l 5 1 2) (.l 5 2 12) (.l 5 2 12) (.l 5 12 0)) (.l 2 12 0) (.l 2 3 12) (.l 2 3 12) (.b 8 (.l 8 3 12) (.l 8 1 3) (.l 8 12 0) (.l 8 3 12) (.l 8 2 12) (.l 8 3 2) (.l 8 12 0) (.l 8 2 12))) (.l 1 12 0) (.l 1 3 12) (.l 1 3 12) (.b 2 (.l 2 12 0) (.l 2 1 12) (.l 2 1 12) (.l 2 3 1) (.l 2 12 0) (.l 2 3 12) (.l 2 3 12) (.b 10 (.l 10 12 0) (.l 10 3 12) (.l 10 3 12) (.l 10 2 1) (.l 10 12 0) (.l 10 2 12) (.l 10 2 12) (.l 10 3 2)))) (.b 1 (.l 1 12 0) (.b 6 (.l 6 12 0) (.l 6 3 12) (.l 6 3 12) (.l 6 12 1) (.l 6 12 0) (.b 2 (.l 2 12 0) (.l 2 1 6) (.l 2 0 1) (.l 2 12 6) (.l 2 12 0) (.l 2 3 12) (.l 2 3 12) (.b 8 (.l 8 3 12) (.l 8 12 0) (.l 8 12 1) (.l 8 3 12) (.l 8 2 12) (.l 8 12 0) (.l 8 12 1) (.l 8 0 6))) (.b 2 (.l 2 12 0) (.l 2 6 0) (.l 2 0 1) (.l 2 12 6) (.l 2 12 0) (.l 2 3 12) (.l 2 3 12) (.b 8 (.l 8 3 12) (.l 8 12 0) (.l 8 12 1) (.l 8 3 12) (.l 8 6 0) (.l 8 12 0) (.l 8 12 1) (.l 8 2 12))) (.l 6 12 1)) (.b 6 (.l 6 12 0) (.l 6 3 12) (.l 6 3 12) (.l 6 12 1) (.l 6 12 0) (.l 6 1 0) (.b 2 (.l 2 12 0) (.l 2 6 0) (.l 2 1 6) (.l 2 12 6) (.l 2 12 0) (.l 2 3 12) (.l 2 3 12) (.b 5 (.b 8 (.l 8 3 12) (.l 8 12 0) (.l 8 2 5) (.l 8 3 12) (.l 8 6 0) (.l 8 12 0) (.l 8 12 6) (.l 8 1 6)) (.l 5 3 12) (.l 5 3 12) (.l 5 12 0) (.l 5 12 6) (.l 5 1 6) (.l 5 6 0) (.l 5 12 0))) (.l 6 12 1)) (.b 2 (.l 2 12 0) (.l 2 1 12) (.l 2 1 12) (.b 5 (.l 5 1 3) (.l 5 3 12) (.l 5 3 12) (.l 5 12 0) (.l 5 1 2) (.l 5 2 12) (.l 5 2 12) (.l 5 12 0)) (.l 2 12 0) (.l 2 3 12) (.l 2 3 12) (.b 8 (.l 8 3 12) (.l 8 12 0) (.l 8 1 3) (.l 8 3 12) (.l 8 2 12) (.l 8 12 0) (.l 8 3 2) (.l 8 2 12))) (.l 1 12 0) (.l 1 3 12) (.l 1 3 12) (.b 2 (.l 2 12 0) (.l 2 1 12) (.l 2 1 12) (.l 2 3 1) (.l 2 12 0) (.l 2 3 12) (.l 2 3 12) (.b 10 (.l 10 12 0) (.l 10 3 12) (.l 10 3 12) (.l 10 2 1) (.l 10 12 0) (.l 10 2 12) (.l 10 2 12) (.l 10 3 2)))) (.b 1 (.b 5 (.l 5 0 3) (.l 5 3 12) (.l 5 3 12) (.l 5 0 3) (.b 6 (.l 6 1 3) (.l 6 3 12) (.l 6 3 12) (.l 6 1 3) (.l 6 5 0) (.l 6 0 12) (.l 6 0 12) (.l 6 5 0)) (.l 5 1 12) (.l 5 1 12) (.b 6 (.l 6 1 3) (.l 6 3 12) (.l 6 3 12) (.l 6 1 3) (.l 6 5 0) (.l 6 0 12) (.l 6 0 12) (.l 6 5 0))) (.l 1 0 12) (.l 1 0 12) (.b 6 (.l 6 1 3) (.l 6 3 12) (.l 6 3 12) (.l 6 1 3) (.b 2 (.l 2 6 1) (.l 2 0 12) (.l 2 0 12) (.l 2 6 1) (.b 5 (.l 5 0 3) (.l 5 3 12) (.l 5 3 12) (.l 5 0 3) (.l 5 0 6) (.l 5 2 12) (.l 5 2 12) (.l 5 0 6)) (.l 2 3 12) (.l 2 3 12) (.b 8 (.l 8 3 12) (.l 8 0 3) (.l 8 0 3) (.l 8 3 12) (.l 8 6 12) (.l 8 3 2) (.l 8 3 2) (.l 8 6 12))) (.l 6 0 12) (.l 6 0 12) (.b 5 (.l 5 0 3) (.l 5 3 12) (.l 5 3 12) (.l 5 0 3) (.l 5 0 6) (.l 5 6 12) (.l 5 6 12) (.l 5 0 6))) (.b 2 (.l 2 3 1) (.l 2 0 12) (.l 2 0 12) (.l 2 3 1) (.b 5 (.l 5 0 3) (.l 5 3 12) (.l 5 3 12) (.l 5 0 3) (.l 5 3 1) (.l 5 2 12) (.l 5 2 12) (.l 5 3 1)) (.l 2 3 12) (.l 2 3 12) (.b 8 (.l 8 3 12) (.l 8 0 3) (.l 8 0 3) (.l 8 3 12) (.l 8 1 12) (.l 8 3 2) (.l 8 3 2) (.l 8 1 12))) (.l 1 3 12) (.l 1 3 12) (.b 5 (.l 5 0 3) (.l 5 3 12) (.l 5 3 12) (.l 5 0 3) (.l 5 3 1) (.l 5 1 12) (.l 5 1 12) (.l 5 3 1))) (.b 1 (.l 1 3 0) (.b 4 (.l 4 12 1) (.l 4 3 12) (.l 4 3 12) (.b 5 (.l 5 0 4) (.l 5 3 12) (.l 5 3 12) (.l 5 12 1) (.l 5 3 0) (.l 5 4 12) (.l 5 4 12) (.l 5 12 1)) (.l 4 12 1) (.l 4 0 12) (.l 4 0 12) (.b 9 (.l 9 4 12) (.l 9 3 0) (.l 9 12 1) (.l 9 4 12) (.l 9 3 12) (.l 9 4 3) (.l 9 12 1) (.l 9 3 12))) (.b 4 (.l 4 12 1) (.l 4 3 12) (.l 4 3 12) (.b 5 (.l 5 0 4) (.l 5 3 12) (.l 5 3 12) (.l 5 12 1) (.l 5 3 0) (.l 5 4 12) (.l 5 4 12) (.l 5 12 1)) (.l 4 12 1) (.l 4 0 12) (.l 4 0 12) (.b 9 (.l 9 4 12) (.l 9 12 1) (.l 9 3 0) (.l 9 4 12) (.l 9 3 12) (.l 9 12 1) (.l 9 4 3) (.l 9 3 12))) (.l 1 3 0) (.b 6 (.l 6 1 0) (.l 6 3 12) (.l 6 3 12) (.l 6 1 0) (.l 6 3 1) (.l 6 0 12) (.l 6 0 12) (.l 6 3 1)) (.l 1 3 12) (.l 1 3 12) (.b 6 (.l 6 1 0) (.l 6 3 12) (.l 6 3 12) (.l 6 1 0) (.l 6 3 1) (.l 6 0 12) (.l 6 0 12) (.l 6 3 1))) (.l 0 3 12) (.l 0 3 12) (.b 1 (.l 1 3 0) (.l 1 0 12) (.l 1 0 12) (.l 1 3 0) (.b 2 (.l 2 3 0) (.l 2 0 12) (.l 2 0 12) (.l 2 3 0) (.b 6 (.l 6 1 0) (.l 6 3 12) (.l 6 3 12) (.l 6 1 0) (.l 6 3 1) (.l 6 2 12) (.l 6 2 12) (.l 6 3 1)) (.l 2 3 12) (.l 2 3 12) (.b 8 (.l 8 3 12) (.l 8 2 1) (.l 8 2 1) (.l 8 3 12) (.l 8 0 12) (.l 8 3 0) (.l 8 3 0) (.l 8 0 12))) (.l 1 3 12) (.l 1 3 12) (.b 6 (.l 6 1 0) (.l 6 3 12) (.l 6 3 12) (.l 6 1 0) (.l 6 3 1) (.l 6 1 12) (.l 6 1 12) (.l 6 3 1)))

private lemma t13Cert3_3_7_valid :
    t13Cert3_3_7.check ((Assign13_3.empty.set 12 .c3).set 3 .c7) = true := by
  decide +kernel

private def t13Cert3_7_0 : Cert13_3 :=
  .b 0 (.b 5 (.l 5 0 3) (.l 5 0 12) (.l 5 0 12) (.l 5 0 3) (.l 5 0 12) (.l 5 0 3) (.l 5 0 3) (.l 5 0 12)) (.l 0 3 12) (.l 0 3 12) (.b 1 (.b 5 (.l 5 0 3) (.l 5 1 12) (.l 5 1 12) (.l 5 0 3) (.l 5 0 12) (.l 5 1 3) (.l 5 1 3) (.l 5 0 12)) (.l 1 3 12) (.l 1 3 12) (.b 6 (.l 6 1 3) (.l 6 0 12) (.l 6 0 12) (.l 6 1 3) (.l 6 1 12) (.l 6 0 3) (.l 6 0 3) (.l 6 1 12)) (.l 1 3 12) (.b 4 (.b 9 (.l 9 4 12) (.l 9 0 3) (.l 9 0 3) (.l 9 1 12) (.l 9 1 3) (.l 9 0 12) (.l 9 0 12) (.b 8 (.l 8 3 12) (.l 8 3 9) (.l 8 3 9) (.l 8 3 12) (.l 8 3 9) (.l 8 3 12) (.l 8 3 12) (.l 8 3 9))) (.l 4 0 12) (.l 4 0 12) (.l 4 1 3) (.l 4 1 12) (.l 4 0 3) (.l 4 0 3) (.b 8 (.l 8 3 12) (.l 8 12 4) (.l 8 12 4) (.l 8 3 12) (.l 8 12 4) (.l 8 3 12) (.l 8 3 12) (.l 8 12 4))) (.b 4 (.b 9 (.l 9 4 12) (.l 9 0 3) (.l 9 0 3) (.l 9 1 12) (.l 9 1 3) (.l 9 0 12) (.l 9 0 12) (.b 8 (.l 8 3 12) (.l 8 3 9) (.l 8 3 9) (.l 8 3 12) (.l 8 3 9) (.l 8 3 12) (.l 8 3 12) (.l 8 3 9))) (.l 4 0 12) (.l 4 0 12) (.l 4 1 3) (.l 4 1 12) (.l 4 0 3) (.l 4 0 3) (.b 8 (.l 8 3 12) (.l 8 12 4) (.l 8 12 4) (.l 8 3 12) (.l 8 12 4) (.l 8 3 12) (.l 8 3 12) (.l 8 12 4))) (.l 1 3 12)) (.l 0 3 12) (.b 1 (.b 5 (.l 5 0 3) (.l 5 1 12) (.l 5 0 12) (.l 5 1 3) (.l 5 1 12) (.l 5 0 3) (.l 5 1 3) (.l 5 0 12)) (.l 1 3 12) (.l 1 3 12) (.b 4 (.b 9 (.l 9 4 12) (.l 9 0 3) (.l 9 1 3) (.l 9 0 12) (.l 9 0 3) (.l 9 1 12) (.l 9 0 12) (.b 8 (.l 8 3 12) (.l 8 3 9) (.l 8 3 9) (.l 8 3 12) (.l 8 3 9) (.l 8 3 12) (.l 8 3 12) (.l 8 3 9))) (.l 4 0 12) (.l 4 1 12) (.l 4 0 3) (.l 4 0 12) (.l 4 1 3) (.l 4 0 3) (.b 8 (.l 8 3 12) (.l 8 12 4) (.l 8 12 4) (.l 8 3 12) (.l 8 12 4) (.l 8 3 12) (.l 8 3 12) (.l 8 12 4))) (.l 1 3 12) (.b 6 (.l 6 1 3) (.l 6 0 12) (.l 6 1 12) (.l 6 0 3) (.l 6 0 12) (.l 6 1 3) (.l 6 0 3) (.l 6 1 12)) (.b 4 (.b 9 (.l 9 4 12) (.l 9 0 3) (.l 9 1 3) (.l 9 0 12) (.l 9 0 3) (.l 9 1 12) (.l 9 0 12) (.b 8 (.l 8 3 12) (.l 8 3 9) (.l 8 3 9) (.l 8 3 12) (.l 8 3 9) (.l 8 3 12) (.l 8 3 12) (.l 8 3 9))) (.l 4 0 12) (.l 4 1 12) (.l 4 0 3) (.l 4 0 12) (.l 4 1 3) (.l 4 0 3) (.b 8 (.l 8 3 12) (.l 8 12 4) (.l 8 12 4) (.l 8 3 12) (.l 8 12 4) (.l 8 3 12) (.l 8 3 12) (.l 8 12 4))) (.l 1 3 12)) (.b 1 (.b 5 (.l 5 0 3) (.l 5 0 12) (.l 5 1 12) (.l 5 1 3) (.l 5 1 12) (.l 5 1 3) (.l 5 0 3) (.l 5 0 12)) (.l 1 3 12) (.l 1 3 12) (.b 4 (.b 9 (.l 9 4 12) (.l 9 1 3) (.l 9 0 3) (.l 9 0 12) (.l 9 0 3) (.l 9 0 12) (.l 9 1 12) (.b 8 (.l 8 3 12) (.l 8 3 9) (.l 8 3 9) (.l 8 3 12) (.l 8 3 9) (.l 8 3 12) (.l 8 3 12) (.l 8 3 9))) (.l 4 1 12) (.l 4 0 12) (.l 4 0 3) (.l 4 0 12) (.l 4 0 3) (.l 4 1 3) (.b 8 (.l 8 3 12) (.l 8 12 4) (.l 8 12 4) (.l 8 3 12) (.l 8 12 4) (.l 8 3 12) (.l 8 3 12) (.l 8 12 4))) (.l 1 3 12) (.b 4 (.b 9 (.l 9 4 12) (.l 9 1 3) (.l 9 0 3) (.l 9 0 12) (.l 9 0 3) (.l 9 0 12) (.l 9 1 12) (.b 8 (.l 8 3 12) (.l 8 3 9) (.l 8 3 9) (.l 8 3 12) (.l 8 3 9) (.l 8 3 12) (.l 8 3 12) (.l 8 3 9))) (.l 4 1 12) (.l 4 0 12) (.l 4 0 3) (.l 4 0 12) (.l 4 0 3) (.l 4 1 3) (.b 8 (.l 8 3 12) (.l 8 12 4) (.l 8 12 4) (.l 8 3 12) (.l 8 12 4) (.l 8 3 12) (.l 8 3 12) (.l 8 12 4))) (.b 6 (.l 6 1 3) (.l 6 1 12) (.l 6 0 12) (.l 6 0 3) (.l 6 0 12) (.l 6 0 3) (.l 6 1 3) (.l 6 1 12)) (.l 1 3 12)) (.l 0 3 12)

private lemma t13Cert3_7_0_valid :
    t13Cert3_7_0.check ((Assign13_3.empty.set 12 .c7).set 3 .c0) = true := by
  decide +kernel

private def t13Cert3_7_1 : Cert13_3 :=
  .b 0 (.b 5 (.l 5 12 3) (.l 5 0 12) (.l 5 0 12) (.b 1 (.b 6 (.l 6 12 3) (.l 6 5 12) (.l 6 5 12) (.b 2 (.l 2 5 0) (.b 8 (.l 8 3 2) (.l 8 12 3) (.l 8 12 2) (.b 9 (.b 4 (.l 4 12 3) (.l 4 3 9) (.l 4 8 2) (.l 4 12 8) (.l 4 5 12) (.l 4 12 9) (.l 4 12 3) (.l 4 3 8)) (.l 9 5 0) (.l 9 12 3) (.l 9 3 8) (.l 9 12 3) (.l 9 5 12) (.l 9 5 12) (.l 9 12 8)) (.l 8 12 2) (.l 8 5 12) (.l 8 3 2) (.l 8 12 3)) (.b 4 (.l 4 12 3) (.b 9 (.l 9 4 3) (.l 9 12 2) (.l 9 12 3) (.l 9 2 4) (.l 9 12 3) (.l 9 5 12) (.l 9 5 12) (.l 9 12 4)) (.l 4 2 3) (.l 4 5 0) (.l 4 5 12) (.l 4 12 2) (.l 4 12 3) (.l 4 5 12)) (.l 2 12 3) (.l 2 5 12) (.l 2 12 3) (.b 4 (.l 4 12 3) (.b 9 (.l 9 4 3) (.l 9 12 4) (.l 9 12 3) (.l 9 2 12) (.l 9 12 3) (.l 9 5 12) (.l 9 5 12) (.l 9 12 4)) (.l 4 2 12) (.l 4 5 0) (.l 4 5 12) (.b 9 (.l 9 4 12) (.l 9 5 0) (.l 9 12 3) (.l 9 2 12) (.l 9 12 3) (.l 9 5 12) (.l 9 5 12) (.l 9 4 2)) (.l 4 12 3) (.l 4 5 12)) (.l 2 5 12)) (.l 6 1 12) (.l 6 5 0) (.l 6 12 3) (.l 6 1 12)) (.l 1 5 12) (.l 1 5 12) (.l 1 12 3) (.b 7 (.l 7 12 3) (.l 7 5 12) (.l 7 5 12) (.l 7 12 1) (.l 7 1 3) (.l 7 5 0) (.l 7 12 3) (.b 11 (.l 11 12 1) (.l 11 7 3) (.l 11 7 1) (.l 11 12 3) (.l 11 5 12) (.l 11 12 3) (.l 11 12 7) (.l 11 5 12))) (.l 1 12 3) (.l 1 5 0) (.b 2 (.l 2 12 1) (.b 8 (.l 8 3 1) (.l 8 12 3) (.l 8 12 2) (.l 8 2 1) (.l 8 12 2) (.l 8 5 12) (.l 8 3 1) (.l 8 12 3)) (.b 8 (.l 8 3 1) (.l 8 12 3) (.l 8 5 0) (.l 8 2 3) (.l 8 12 2) (.l 8 5 12) (.l 8 3 1) (.l 8 12 3)) (.l 2 12 3) (.l 2 5 12) (.l 2 12 3) (.l 2 12 1) (.l 2 5 12))) (.l 5 0 12) (.b 1 (.b 6 (.l 6 12 3) (.l 6 5 12) (.l 6 1 12) (.l 6 5 0) (.l 6 5 12) (.b 2 (.l 2 5 0) (.b 8 (.l 8 3 2) (.l 8 12 3) (.l 8 12 2) (.l 8 5 12) (.l 8 12 2) (.b 9 (.b 4 (.l 4 12 3) (.l 4 3 9) (.l 4 5 12) (.l 4 12 9) (.l 4 8 2) (.l 4 12 8) (.l 4 12 3) (.l 4 3 8)) (.l 9 5 0) (.l 9 12 3) (.l 9 5 12) (.l 9 12 3) (.l 9 3 8) (.l 9 5 12) (.l 9 12 8)) (.l 8 3 2) (.l 8 12 3)) (.l 2 5 12) (.l 2 12 3) (.b 4 (.l 4 12 3) (.b 9 (.l 9 4 3) (.l 9 12 2) (.l 9 12 3) (.l 9 5 12) (.l 9 12 3) (.l 9 2 4) (.l 9 5 12) (.l 9 12 4)) (.l 4 5 12) (.l 4 12 2) (.l 4 2 3) (.l 4 5 0) (.l 4 12 3) (.l 4 5 12)) (.l 2 12 3) (.b 4 (.l 4 12 3) (.b 9 (.l 9 4 3) (.l 9 12 4) (.l 9 12 3) (.l 9 5 12) (.l 9 12 3) (.l 9 2 12) (.l 9 5 12) (.l 9 12 4)) (.l 4 5 12) (.b 9 (.l 9 4 12) (.l 9 5 0) (.l 9 12 3) (.l 9 5 12) (.l 9 12 3) (.l 9 2 12) (.l 9 5 12) (.l 9 4 2)) (.l 4 2 12) (.l 4 5 0) (.l 4 12 3) (.l 4 5 12)) (.l 2 5 12)) (.l 6 12 3) (.l 6 1 12)) (.l 1 5 12) (.b 7 (.l 7 12 3) (.l 7 5 12) (.l 7 1 3) (.l 7 5 0) (.l 7 5 12) (.l 7 12 1) (.l 7 12 3) (.b 11 (.l 11 12 1) (.l 11 7 3) (.l 11 5 12) (.l 11 12 3) (.l 11 7 1) (.l 11 12 3) (.l 11 12 7) (.l 11 5 12))) (.l 1 12 3) (.l 1 5 12) (.l 1 12 3) (.l 1 5 0) (.b 2 (.l 2 12 1) (.b 8 (.l 8 3 1) (.l 8 12 3) (.l 8 12 2) (.l 8 5 12) (.l 8 12 2) (.l 8 2 1) (.l 8 3 1) (.l 8 12 3)) (.l 2 5 12) (.l 2 12 3) (.b 8 (.l 8 3 1) (.l 8 12 3) (.l 8 12 2) (.l 8 5 12) (.l 8 5 0) (.l 8 2 3) (.l 8 3 1) (.l 8 12 3)) (.l 2 12 3) (.l 2 12 1) (.l 2 5 12))) (.l 5 12 3) (.l 5 0 12)) (.b 1 (.l 1 12 0) (.b 6 (.l 6 12 3) (.l 6 3 1) (.l 6 1 0) (.l 6 12 1) (.l 6 1 0) (.l 6 12 1) (.l 6 12 3) (.l 6 3 1)) (.l 1 3 0) (.l 1 12 3) (.l 1 3 0) (.l 1 12 3) (.l 1 12 0) (.b 2 (.l 2 12 0) (.b 8 (.l 8 3 0) (.l 8 12 3) (.l 8 12 0) (.l 8 2 1) (.l 8 12 0) (.l 8 2 1) (.l 8 3 0) (.l 8 12 3)) (.l 2 3 0) (.l 2 12 3) (.l 2 3 0) (.l 2 12 3) (.l 2 12 0) (.b 5 (.l 5 12 3) (.l 5 3 0) (.l 5 2 1) (.l 5 12 0) (.l 5 2 1) (.l 5 12 0) (.l 5 12 3) (.l 5 3 0)))) (.b 1 (.l 1 12 0) (.b 2 (.l 2 12 0) (.b 10 (.l 10 12 3) (.l 10 3 2) (.l 10 0 3) (.l 10 12 2) (.l 10 2 1) (.l 10 12 0) (.l 10 12 3) (.l 10 3 2)) (.l 2 3 1) (.l 2 12 3) (.l 2 3 1) (.l 2 12 3) (.l 2 12 1) (.l 2 0 3)) (.b 6 (.l 6 12 3) (.l 6 1 0) (.l 6 0 3) (.l 6 12 1) (.l 6 1 3) (.l 6 12 0) (.l 6 12 3) (.b 7 (.l 7 12 3) (.l 7 6 0) (.l 7 0 3) (.l 7 12 6) (.l 7 6 3) (.l 7 12 0) (.l 7 12 3) (.b 11 (.l 11 12 0) (.l 11 7 3) (.l 11 1 6) (.l 11 12 3) (.l 11 7 0) (.l 11 12 3) (.l 11 12 7) (.l 11 0 3)))) (.l 1 12 3) (.b 4 (.l 4 12 3) (.b 9 (.l 9 4 3) (.l 9 12 0) (.l 9 12 3) (.l 9 0 1) (.l 9 12 3) (.l 9 1 4) (.l 9 0 3) (.l 9 12 4)) (.l 4 0 3) (.l 4 12 1) (.l 4 1 3) (.l 4 12 0) (.l 4 12 3) (.b 6 (.l 6 12 3) (.l 6 4 0) (.l 6 0 3) (.l 6 12 4) (.l 6 4 3) (.l 6 12 0) (.l 6 12 3) (.l 6 0 1))) (.l 1 12 3) (.b 2 (.l 2 12 0) (.b 8 (.l 8 3 2) (.l 8 12 3) (.l 8 12 2) (.l 8 0 3) (.l 8 12 0) (.l 8 1 12) (.l 8 3 2) (.l 8 12 3)) (.l 2 1 12) (.l 2 12 3) (.l 2 1 12) (.l 2 12 3) (.b 10 (.l 10 12 3) (.l 10 2 12) (.l 10 0 3) (.l 10 1 2) (.l 10 1 12) (.l 10 12 0) (.l 10 12 3) (.l 10 2 12)) (.l 2 0 3)) (.l 1 0 3)) (.l 0 12 3) (.b 1 (.l 1 12 0) (.b 2 (.l 2 12 0) (.b 10 (.l 10 12 3) (.l 10 3 2) (.l 10 2 1) (.l 10 12 0) (.l 10 0 3) (.l 10 12 2) (.l 10 12 3) (.l 10 3 2)) (.l 2 3 1) (.l 2 12 3) (.l 2 3 1) (.l 2 12 3) (.l 2 12 1) (.l 2 0 3)) (.b 4 (.l 4 12 3) (.b 9 (.l 9 4 3) (.l 9 12 0) (.l 9 12 3) (.l 9 1 4) (.l 9 12 3) (.l 9 0 1) (.l 9 0 3) (.l 9 12 4)) (.l 4 1 3) (.l 4 12 0) (.l 4 0 3) (.l 4 12 1) (.l 4 12 3) (.b 6 (.l 6 12 3) (.l 6 4 0) (.l 6 4 3) (.l 6 12 0) (.l 6 0 3) (.l 6 12 4) (.l 6 12 3) (.l 6 0 1))) (.l 1 12 3) (.b 6 (.l 6 12 3) (.l 6 1 0) (.l 6 1 3) (.l 6 12 0) (.l 6 0 3) (.l 6 12 1) (.l 6 12 3) (.b 7 (.l 7 12 3) (.l 7 6 0) (.l 7 6 3) (.l 7 12 0) (.l 7 0 3) (.l 7 12 6) (.l 7 12 3) (.b 11 (.l 11 12 0) (.l 11 7 3) (.l 11 7 0) (.l 11 12 3) (.l 11 1 6) (.l 11 12 3) (.l 11 12 7) (.l 11 0 3)))) (.l 1 12 3) (.b 2 (.l 2 12 0) (.b 8 (.l 8 3 2) (.l 8 12 3) (.l 8 12 0) (.l 8 1 12) (.l 8 12 2) (.l 8 0 3) (.l 8 3 2) (.l 8 12 3)) (.l 2 1 12) (.l 2 12 3) (.l 2 1 12) (.l 2 12 3) (.b 10 (.l 10 12 3) (.l 10 2 12) (.l 10 1 12) (.l 10 12 0) (.l 10 0 3) (.l 10 1 2) (.l 10 12 3) (.l 10 2 12)) (.l 2 0 3)) (.l 1 0 3)) (.l 0 12 3) (.b 1 (.b 4 (.l 4 12 3) (.b 9 (.l 9 4 3) (.l 9 12 4) (.l 9 12 3) (.l 9 0 12) (.l 9 12 3) (.l 9 0 12) (.l 9 4 3) (.l 9 12 4)) (.l 4 0 12) (.l 4 0 1) (.l 4 0 12) (.l 4 0 1) (.l 4 12 3) (.b 5 (.l 5 12 3) (.l 5 0 12) (.l 5 1 12) (.l 5 12 4) (.l 5 1 12) (.l 5 12 4) (.l 5 12 3) (.l 5 0 12))) (.b 6 (.l 6 12 3) (.l 6 3 1) (.l 6 0 12) (.l 6 12 1) (.l 6 0 12) (.l 6 12 1) (.l 6 12 3) (.l 6 3 1)) (.l 1 0 12) (.l 1 12 3) (.l 1 0 12) (.l 1 12 3) (.b 6 (.l 6 12 3) (.l 6 1 12) (.l 6 0 12) (.l 6 0 1) (.l 6 0 12) (.l 6 0 1) (.l 6 12 3) (.l 6 1 12)) (.b 2 (.l 2 12 1) (.b 8 (.l 8 3 1) (.l 8 12 3) (.l 8 12 2) (.l 8 0 12) (.l 8 12 2) (.l 8 0 12) (.l 8 3 1) (.l 8 12 3)) (.l 2 0 12) (.l 2 12 3) (.l 2 0 12) (.l 2 12 3) (.l 2 12 1) (.b 5 (.l 5 12 3) (.l 5 3 1) (.l 5 2 1) (.l 5 12 2) (.l 5 2 1) (.l 5 12 2) (.l 5 12 3) (.l 5 3 1)))) (.b 1 (.l 1 12 0) (.b 5 (.l 5 12 3) (.l 5 3 0) (.l 5 1 0) (.l 5 12 1) (.l 5 1 0) (.l 5 12 1) (.l 5 12 3) (.l 5 3 0)) (.b 5 (.l 5 12 3) (.l 5 3 0) (.b 7 (.l 7 12 3) (.l 7 3 5) (.l 7 1 3) (.l 7 12 0) (.l 7 0 5) (.l 7 12 0) (.l 7 12 3) (.b 11 (.l 11 12 0) (.l 11 7 3) (.l 11 3 5) (.l 11 12 3) (.l 11 7 1) (.l 11 12 3) (.l 11 12 0) (.l 11 0 5))) (.l 5 12 1) (.l 5 1 3) (.b 7 (.l 7 12 3) (.l 7 5 12) (.l 7 1 3) (.l 7 12 0) (.l 7 5 12) (.l 7 12 0) (.l 7 12 3) (.b 11 (.l 11 12 0) (.l 11 7 3) (.l 11 5 12) (.l 11 12 3) (.l 11 7 1) (.l 11 12 3) (.l 11 12 0) (.l 11 1 3))) (.l 5 12 3) (.l 5 3 0)) (.l 1 12 3) (.b 5 (.l 5 12 3) (.l 5 3 0) (.l 5 1 3) (.b 7 (.l 7 12 3) (.l 7 5 12) (.l 7 5 12) (.l 7 12 0) (.l 7 1 3) (.l 7 12 0) (.l 7 12 3) (.b 11 (.l 11 12 0) (.l 11 7 3) (.l 11 7 1) (.l 11 12 3) (.l 11 5 12) (.l 11 12 3) (.l 11 12 0) (.l 11 1 3))) (.b 7 (.l 7 12 3) (.l 7 3 5) (.l 7 0 5) (.l 7 12 0) (.l 7 1 3) (.l 7 12 0) (.l 7 12 3) (.b 11 (.l 11 12 0) (.l 11 7 3) (.l 11 7 1) (.l 11 12 3) (.l 11 3 5) (.l 11 12 3) (.l 11 12 0) (.l 11 0 5))) (.l 5 12 1) (.l 5 12 3) (.l 5 3 0)) (.l 1 12 3) (.l 1 12 0) (.b 6 (.l 6 12 3) (.l 6 3 1) (.b 2 (.l 2 12 0) (.b 8 (.l 8 3 0) (.l 8 12 3) (.l 8 12 2) (.l 8 6 0) (.l 8 12 6) (.l 8 2 0) (.l 8 3 0) (.l 8 12 3)) (.l 2 3 6) (.l 2 12 3) (.b 8 (.l 8 3 0) (.l 8 12 3) (.l 8 12 2) (.l 8 6 0) (.l 8 12 6) (.l 8 2 3) (.l 8 3 0) (.l 8 12 3)) (.l 2 12 3) (.l 2 12 0) (.l 2 1 6)) (.l 6 12 0) (.b 2 (.l 2 12 0) (.b 8 (.l 8 3 0) (.l 8 12 3) (.l 8 12 6) (.l 8 2 0) (.l 8 12 2) (.l 8 6 0) (.l 8 3 0) (.l 8 12 3)) (.b 8 (.l 8 3 0) (.l 8 12 3) (.l 8 12 6) (.l 8 2 3) (.l 8 12 2) (.l 8 6 0) (.l 8 3 0) (.l 8 12 3)) (.l 2 12 3) (.l 2 3 6) (.l 2 12 3) (.l 2 12 0) (.l 2 1 6)) (.l 6 12 0) (.l 6 12 3) (.l 6 3 1)))

private lemma t13Cert3_7_1_valid :
    t13Cert3_7_1.check ((Assign13_3.empty.set 12 .c7).set 3 .c1) = true := by
  decide +kernel

private def t13Cert3_7_3 : Cert13_3 :=
  .b 0 (.b 5 (.l 5 0 3) (.l 5 3 12) (.l 5 3 12) (.l 5 0 3) (.l 5 0 12) (.b 1 (.b 6 (.l 6 1 3) (.l 6 3 12) (.l 6 3 12) (.l 6 5 3) (.l 6 5 12) (.b 2 (.l 2 5 0) (.b 4 (.l 4 12 2) (.l 4 3 12) (.l 4 3 12) (.b 9 (.l 9 4 12) (.l 9 3 4) (.l 9 12 2) (.l 9 5 12) (.l 9 12 2) (.l 9 3 12) (.l 9 3 12) (.b 8 (.l 8 3 12) (.l 8 5 3) (.l 8 12 2) (.l 8 3 12) (.l 8 12 2) (.l 8 9 12) (.l 8 5 12) (.l 8 3 9))) (.b 8 (.l 8 3 12) (.l 8 5 3) (.l 8 12 2) (.l 8 3 12) (.l 8 12 2) (.l 8 2 4) (.l 8 5 12) (.l 8 12 4)) (.l 4 5 0) (.l 4 12 2) (.l 4 5 12)) (.l 2 5 12) (.b 8 (.l 8 3 12) (.l 8 5 3) (.l 8 2 3) (.l 8 3 12) (.l 8 5 0) (.l 8 2 12) (.l 8 5 12) (.b 4 (.l 4 5 3) (.l 4 3 12) (.l 4 3 12) (.b 9 (.l 9 4 12) (.l 9 3 4) (.l 9 3 4) (.l 9 5 12) (.l 9 5 3) (.l 9 3 12) (.l 9 3 12) (.l 9 8 3)) (.l 4 8 12) (.l 4 5 0) (.l 4 2 8) (.l 4 5 12))) (.l 2 3 12) (.l 2 5 3) (.b 4 (.l 4 5 3) (.l 4 3 12) (.l 4 3 12) (.b 9 (.l 9 4 12) (.l 9 3 2) (.l 9 3 4) (.l 9 5 12) (.l 9 5 3) (.l 9 3 12) (.l 9 3 12) (.l 9 4 2)) (.l 4 2 12) (.l 4 5 0) (.l 4 3 2) (.l 4 5 12)) (.l 2 3 12)) (.l 6 5 0) (.l 6 1 12)) (.l 1 5 12) (.b 7 (.l 7 12 1) (.l 7 3 12) (.l 7 3 12) (.l 7 5 3) (.l 7 5 12) (.l 7 12 1) (.l 7 5 0) (.b 11 (.l 11 12 1) (.l 11 7 1) (.l 11 5 12) (.l 11 12 7) (.l 11 3 12) (.l 11 12 1) (.l 11 12 7) (.l 11 3 12))) (.l 1 5 0) (.l 1 3 12) (.b 2 (.l 2 3 1) (.l 2 1 12) (.l 2 5 12) (.b 8 (.l 8 3 12) (.l 8 5 3) (.l 8 2 3) (.l 8 3 12) (.l 8 5 0) (.l 8 2 12) (.l 8 5 12) (.l 8 3 1)) (.l 2 3 12) (.l 2 5 3) (.b 8 (.l 8 3 12) (.l 8 5 3) (.l 8 2 1) (.l 8 3 12) (.l 8 5 0) (.l 8 2 12) (.l 8 5 12) (.l 8 3 1)) (.l 2 3 12)) (.l 1 5 3) (.l 1 3 12)) (.b 1 (.b 6 (.l 6 1 3) (.l 6 3 12) (.l 6 3 12) (.l 6 5 3) (.l 6 5 12) (.l 6 5 0) (.b 2 (.l 2 5 0) (.l 2 5 12) (.b 4 (.l 4 12 2) (.l 4 3 12) (.l 4 3 12) (.b 9 (.l 9 4 12) (.l 9 12 2) (.l 9 3 4) (.l 9 5 12) (.l 9 12 2) (.l 9 3 12) (.l 9 3 12) (.b 8 (.l 8 3 12) (.l 8 12 2) (.l 8 5 3) (.l 8 3 12) (.l 8 12 2) (.l 8 5 12) (.l 8 9 12) (.l 8 3 9))) (.b 8 (.l 8 3 12) (.l 8 12 2) (.l 8 5 3) (.l 8 3 12) (.l 8 12 2) (.l 8 5 12) (.l 8 2 4) (.l 8 12 4)) (.l 4 12 2) (.l 4 5 0) (.l 4 5 12)) (.b 8 (.l 8 3 12) (.l 8 2 3) (.l 8 5 3) (.l 8 3 12) (.l 8 5 0) (.l 8 5 12) (.l 8 2 12) (.b 4 (.l 4 5 3) (.l 4 3 12) (.l 4 3 12) (.b 9 (.l 9 4 12) (.l 9 3 4) (.l 9 3 4) (.l 9 5 12) (.l 9 5 3) (.l 9 3 12) (.l 9 3 12) (.l 9 8 3)) (.l 4 8 12) (.l 4 2 8) (.l 4 5 0) (.l 4 5 12))) (.l 2 3 12) (.b 4 (.l 4 5 3) (.l 4 3 12) (.l 4 3 12) (.b 9 (.l 9 4 12) (.l 9 3 4) (.l 9 3 2) (.l 9 5 12) (.l 9 5 3) (.l 9 3 12) (.l 9 3 12) (.l 9 4 2)) (.l 4 2 12) (.l 4 3 2) (.l 4 5 0) (.l 4 5 12)) (.l 2 5 3) (.l 2 3 12)) (.l 6 1 12)) (.b 7 (.l 7 12 1) (.l 7 3 12) (.l 7 3 12) (.l 7 5 3) (.l 7 5 12) (.l 7 5 0) (.l 7 12 1) (.b 11 (.l 11 12 1) (.l 11 5 12) (.l 11 7 1) (.l 11 12 7) (.l 11 3 12) (.l 11 12 7) (.l 11 12 1) (.l 11 3 12))) (.l 1 5 12) (.l 1 5 0) (.l 1 3 12) (.l 1 5 3) (.b 2 (.l 2 3 1) (.l 2 5 12) (.l 2 1 12) (.b 8 (.l 8 3 12) (.l 8 2 3) (.l 8 5 3) (.l 8 3 12) (.l 8 5 0) (.l 8 5 12) (.l 8 2 12) (.l 8 3 1)) (.l 2 3 12) (.b 8 (.l 8 3 12) (.l 8 2 1) (.l 8 5 3) (.l 8 3 12) (.l 8 5 0) (.l 8 5 12) (.l 8 2 12) (.l 8 3 1)) (.l 2 5 3) (.l 2 3 12)) (.l 1 3 12)) (.l 5 0 12)) (.b 1 (.l 1 12 0) (.b 6 (.l 6 12 0) (.l 6 3 12) (.l 6 3 12) (.l 6 12 1) (.l 6 1 0) (.l 6 12 1) (.l 6 12 0) (.b 7 (.l 7 12 0) (.l 7 3 12) (.l 7 3 12) (.l 7 12 6) (.l 7 6 0) (.l 7 12 6) (.l 7 12 0) (.b 11 (.l 11 12 0) (.l 11 1 6) (.l 11 7 0) (.l 11 12 7) (.l 11 3 12) (.l 11 12 7) (.l 11 12 0) (.l 11 3 12)))) (.b 2 (.l 2 12 0) (.l 2 0 1) (.b 5 (.l 5 12 2) (.l 5 3 12) (.l 5 3 12) (.l 5 12 0) (.l 5 0 2) (.l 5 12 0) (.l 5 12 1) (.l 5 2 1)) (.b 10 (.l 10 12 0) (.l 10 3 12) (.l 10 3 12) (.l 10 2 3) (.l 10 2 12) (.l 10 12 1) (.l 10 12 0) (.l 10 2 12)) (.l 2 3 12) (.l 2 12 1) (.l 2 12 0) (.l 2 3 12)) (.b 2 (.l 2 12 0) (.l 2 1 12) (.l 2 1 12) (.b 10 (.l 10 12 0) (.l 10 3 12) (.l 10 3 12) (.l 10 2 3) (.l 10 2 12) (.l 10 1 2) (.l 10 12 0) (.l 10 2 12)) (.l 2 3 12) (.l 2 1 3) (.l 2 12 0) (.l 2 3 12)) (.l 1 3 12) (.b 4 (.l 4 12 0) (.l 4 3 12) (.l 4 3 12) (.b 9 (.l 9 4 12) (.l 9 3 4) (.l 9 12 0) (.l 9 1 12) (.l 9 12 0) (.l 9 3 12) (.l 9 3 12) (.l 9 4 1)) (.l 4 1 12) (.l 4 3 1) (.l 4 12 0) (.b 6 (.l 6 12 0) (.l 6 3 12) (.l 6 3 12) (.l 6 12 4) (.l 6 4 0) (.l 6 12 4) (.l 6 12 0) (.l 6 1 12))) (.l 1 12 0) (.l 1 3 12)) (.b 1 (.l 1 12 0) (.b 2 (.l 2 12 0) (.b 5 (.l 5 12 2) (.l 5 3 12) (.l 5 3 12) (.l 5 12 0) (.l 5 0 2) (.l 5 12 1) (.l 5 12 0) (.l 5 2 1)) (.l 2 0 1) (.b 10 (.l 10 12 0) (.l 10 3 12) (.l 10 3 12) (.l 10 2 3) (.l 10 2 12) (.l 10 12 0) (.l 10 12 1) (.l 10 2 12)) (.l 2 3 12) (.l 2 12 0) (.l 2 12 1) (.l 2 3 12)) (.b 6 (.l 6 12 0) (.l 6 3 12) (.l 6 3 12) (.l 6 12 1) (.l 6 1 0) (.l 6 12 0) (.l 6 12 1) (.b 7 (.l 7 12 0) (.l 7 3 12) (.l 7 3 12) (.l 7 12 6) (.l 7 6 0) (.l 7 12 0) (.l 7 12 6) (.b 11 (.l 11 12 0) (.l 11 7 0) (.l 11 1 6) (.l 11 12 7) (.l 11 3 12) (.l 11 12 0) (.l 11 12 7) (.l 11 3 12)))) (.b 2 (.l 2 12 0) (.l 2 1 12) (.l 2 1 12) (.b 10 (.l 10 12 0) (.l 10 3 12) (.l 10 3 12) (.l 10 2 3) (.l 10 2 12) (.l 10 12 0) (.l 10 1 2) (.l 10 2 12)) (.l 2 3 12) (.l 2 12 0) (.l 2 1 3) (.l 2 3 12)) (.l 1 3 12) (.l 1 12 0) (.b 4 (.l 4 12 0) (.l 4 3 12) (.l 4 3 12) (.b 9 (.l 9 4 12) (.l 9 12 0) (.l 9 3 4) (.l 9 1 12) (.l 9 12 0) (.l 9 3 12) (.l 9 3 12) (.l 9 4 1)) (.l 4 1 12) (.l 4 12 0) (.l 4 3 1) (.b 6 (.l 6 12 0) (.l 6 3 12) (.l 6 3 12) (.l 6 12 4) (.l 6 4 0) (.l 6 12 0) (.l 6 12 4) (.l 6 1 12))) (.l 1 3 12)) (.b 1 (.b 2 (.b 5 (.l 5 0 3) (.l 5 3 12) (.l 5 3 12) (.l 5 0 3) (.l 5 0 12) (.l 5 1 2) (.l 5 1 2) (.l 5 0 12)) (.l 2 0 12) (.l 2 0 12) (.b 10 (.l 10 2 3) (.l 10 3 12) (.l 10 3 12) (.l 10 2 3) (.l 10 2 12) (.l 10 0 1) (.l 10 0 1) (.l 10 2 12)) (.l 2 3 12) (.l 2 0 3) (.l 2 0 3) (.l 2 3 12)) (.l 1 0 12) (.l 1 0 12) (.b 6 (.l 6 1 3) (.l 6 3 12) (.l 6 3 12) (.l 6 1 3) (.l 6 1 12) (.l 6 0 1) (.l 6 0 1) (.l 6 1 12)) (.l 1 3 12) (.l 1 0 3) (.l 1 0 3) (.l 1 3 12)) (.l 0 3 12) (.b 1 (.l 1 3 0) (.l 1 0 12) (.b 6 (.b 7 (.l 7 12 1) (.l 7 3 12) (.l 7 3 12) (.l 7 0 6) (.l 7 0 12) (.l 7 12 1) (.l 7 3 6) (.b 11 (.l 11 12 1) (.l 11 0 12) (.l 11 6 12) (.l 11 12 7) (.l 11 3 12) (.l 11 12 1) (.l 11 12 7) (.l 11 3 12))) (.l 6 3 12) (.l 6 3 12) (.l 6 12 1) (.l 6 0 12) (.l 6 3 0) (.l 6 12 1) (.b 7 (.l 7 12 1) (.l 7 3 12) (.l 7 3 12) (.l 7 12 6) (.l 7 0 12) (.l 7 12 1) (.l 7 12 6) (.b 11 (.l 11 12 1) (.l 11 0 12) (.l 11 1 6) (.l 11 12 7) (.l 11 3 12) (.l 11 12 1) (.l 11 12 7) (.l 11 3 12)))) (.b 2 (.l 2 3 0) (.l 2 0 12) (.l 2 1 12) (.b 10 (.l 10 2 3) (.l 10 3 12) (.l 10 3 12) (.l 10 2 3) (.l 10 0 12) (.l 10 3 0) (.l 10 1 2) (.l 10 2 12)) (.l 2 3 12) (.l 2 1 3) (.l 2 1 3) (.l 2 3 12)) (.l 1 3 12) (.b 6 (.b 2 (.l 2 3 0) (.l 2 0 12) (.l 2 6 12) (.b 8 (.l 8 3 12) (.l 8 0 6) (.l 8 2 3) (.l 8 3 12) (.l 8 3 6) (.l 8 2 12) (.l 8 0 12) (.l 8 3 0)) (.l 2 3 12) (.l 2 6 1) (.b 8 (.l 8 3 12) (.l 8 0 6) (.l 8 2 0) (.l 8 3 12) (.l 8 3 6) (.l 8 2 12) (.l 8 0 12) (.l 8 3 0)) (.l 2 3 12)) (.l 6 3 12) (.l 6 3 12) (.l 6 0 1) (.l 6 0 12) (.l 6 3 0) (.l 6 3 1) (.l 6 1 12)) (.b 2 (.l 2 3 0) (.l 2 0 12) (.l 2 1 12) (.b 10 (.l 10 2 3) (.l 10 3 12) (.l 10 3 12) (.l 10 2 3) (.l 10 0 12) (.l 10 3 0) (.l 10 3 1) (.l 10 2 12)) (.l 2 3 12) (.l 2 1 0) (.b 5 (.l 5 1 2) (.l 5 3 12) (.l 5 3 12) (.l 5 2 0) (.l 5 2 12) (.l 5 3 1) (.l 5 3 0) (.l 5 0 12)) (.l 2 3 12)) (.l 1 3 12)) (.b 1 (.l 1 3 0) (.b 6 (.b 7 (.l 7 12 1) (.l 7 3 12) (.l 7 3 12) (.l 7 0 6) (.l 7 0 12) (.l 7 3 6) (.l 7 12 1) (.b 11 (.l 11 12 1) (.l 11 6 12) (.l 11 0 12) (.l 11 12 7) (.l 11 3 12) (.l 11 12 7) (.l 11 12 1) (.l 11 3 12))) (.l 6 3 12) (.l 6 3 12) (.l 6 12 1) (.l 6 0 12) (.l 6 12 1) (.l 6 3 0) (.b 7 (.l 7 12 1) (.l 7 3 12) (.l 7 3 12) (.l 7 12 6) (.l 7 0 12) (.l 7 12 6) (.l 7 12 1) (.b 11 (.l 11 12 1) (.l 11 1 6) (.l 11 0 12) (.l 11 12 7) (.l 11 3 12) (.l 11 12 7) (.l 11 12 1) (.l 11 3 12)))) (.l 1 0 12) (.b 2 (.l 2 3 0) (.l 2 1 12) (.l 2 0 12) (.b 10 (.l 10 2 3) (.l 10 3 12) (.l 10 3 12) (.l 10 2 3) (.l 10 0 12) (.l 10 1 2) (.l 10 3 0) (.l 10 2 12)) (.l 2 3 12) (.l 2 1 3) (.l 2 1 3) (.l 2 3 12)) (.l 1 3 12) (.b 2 (.l 2 3 0) (.l 2 1 12) (.l 2 0 12) (.b 10 (.l 10 2 3) (.l 10 3 12) (.l 10 3 12) (.l 10 2 3) (.l 10 0 12) (.l 10 3 1) (.l 10 3 0) (.l 10 2 12)) (.l 2 3 12) (.b 5 (.l 5 1 2) (.l 5 3 12) (.l 5 3 12) (.l 5 2 0) (.l 5 2 12) (.l 5 3 0) (.l 5 3 1) (.l 5 0 12)) (.l 2 1 0) (.l 2 3 12)) (.b 6 (.b 2 (.l 2 3 0) (.l 2 6 12) (.l 2 0 12) (.b 8 (.l 8 3 12) (.l 8 2 3) (.l 8 0 6) (.l 8 3 12) (.l 8 3 6) (.l 8 0 12) (.l 8 2 12) (.l 8 3 0)) (.l 2 3 12) (.b 8 (.l 8 3 12) (.l 8 2 0) (.l 8 0 6) (.l 8 3 12) (.l 8 3 6) (.l 8 0 12) (.l 8 2 12) (.l 8 3 0)) (.l 2 6 1) (.l 2 3 12)) (.l 6 3 12) (.l 6 3 12) (.l 6 0 1) (.l 6 0 12) (.l 6 3 1) (.l 6 3 0) (.l 6 1 12)) (.l 1 3 12)) (.l 0 3 12)

private lemma t13Cert3_7_3_valid :
    t13Cert3_7_3.check ((Assign13_3.empty.set 12 .c7).set 3 .c3) = true := by
  decide +kernel

private def t13Cert3_7_7 : Cert13_3 :=
  .b 4 (.l 4 12 3) (.b 0 (.b 5 (.l 5 12 3) (.l 5 0 12) (.l 5 0 12) (.l 5 12 3) (.l 5 0 12) (.l 5 12 3) (.l 5 12 3) (.l 5 0 12)) (.b 1 (.l 1 12 0) (.b 6 (.l 6 12 3) (.l 6 3 1) (.l 6 3 0) (.l 6 12 3) (.l 6 3 0) (.l 6 12 3) (.l 6 12 3) (.l 6 3 1)) (.l 1 4 3) (.l 1 12 4) (.l 1 4 3) (.l 1 12 4) (.l 1 12 0) (.b 5 (.l 5 12 3) (.l 5 3 0) (.l 5 3 1) (.l 5 12 3) (.l 5 3 1) (.l 5 12 3) (.l 5 12 3) (.l 5 3 0))) (.l 0 4 3) (.l 0 12 4) (.l 0 4 3) (.l 0 12 4) (.b 5 (.l 5 12 3) (.l 5 0 12) (.b 6 (.l 6 12 3) (.l 6 4 5) (.l 6 0 12) (.l 6 12 3) (.l 6 0 12) (.l 6 12 3) (.l 6 12 3) (.b 1 (.l 1 12 5) (.l 1 6 3) (.l 1 4 3) (.l 1 12 4) (.l 1 4 3) (.l 1 12 4) (.l 1 12 6) (.l 1 5 3))) (.l 5 12 3) (.b 6 (.l 6 12 3) (.l 6 4 5) (.l 6 0 12) (.l 6 12 3) (.l 6 0 12) (.l 6 12 3) (.l 6 12 3) (.b 1 (.l 1 12 5) (.l 1 6 3) (.l 1 4 3) (.l 1 12 4) (.l 1 4 3) (.l 1 12 4) (.l 1 12 6) (.l 1 5 3))) (.l 5 12 3) (.l 5 12 3) (.l 5 0 12)) (.b 5 (.l 5 12 3) (.l 5 3 0) (.l 5 3 0) (.l 5 12 3) (.l 5 3 0) (.l 5 12 3) (.l 5 12 3) (.l 5 3 0))) (.b 0 (.b 5 (.l 5 12 3) (.l 5 0 12) (.l 5 0 12) (.l 5 12 3) (.l 5 0 12) (.l 5 12 3) (.l 5 12 3) (.l 5 0 12)) (.l 0 4 3) (.b 1 (.l 1 12 0) (.l 1 4 3) (.b 6 (.l 6 12 3) (.l 6 3 0) (.l 6 3 1) (.l 6 12 3) (.l 6 3 0) (.l 6 12 3) (.l 6 12 3) (.l 6 3 1)) (.l 1 12 4) (.l 1 4 3) (.l 1 12 0) (.l 1 12 4) (.b 5 (.l 5 12 3) (.l 5 3 1) (.l 5 3 0) (.l 5 12 3) (.l 5 3 1) (.l 5 12 3) (.l 5 12 3) (.l 5 3 0))) (.l 0 12 4) (.l 0 4 3) (.b 5 (.l 5 12 3) (.b 6 (.l 6 12 3) (.l 6 0 12) (.l 6 4 5) (.l 6 12 3) (.l 6 0 12) (.l 6 12 3) (.l 6 12 3) (.b 1 (.l 1 12 5) (.l 1 4 3) (.l 1 6 3) (.l 1 12 4) (.l 1 4 3) (.l 1 12 6) (.l 1 12 4) (.l 1 5 3))) (.l 5 0 12) (.l 5 12 3) (.b 6 (.l 6 12 3) (.l 6 0 12) (.l 6 4 5) (.l 6 12 3) (.l 6 0 12) (.l 6 12 3) (.l 6 12 3) (.b 1 (.l 1 12 5) (.l 1 4 3) (.l 1 6 3) (.l 1 12 4) (.l 1 4 3) (.l 1 12 6) (.l 1 12 4) (.l 1 5 3))) (.l 5 12 3) (.l 5 12 3) (.l 5 0 12)) (.l 0 12 4) (.b 5 (.l 5 12 3) (.l 5 3 0) (.l 5 3 0) (.l 5 12 3) (.l 5 3 0) (.l 5 12 3) (.l 5 12 3) (.l 5 3 0))) (.l 4 12 3) (.b 0 (.b 5 (.l 5 12 3) (.l 5 0 12) (.l 5 0 12) (.l 5 12 3) (.l 5 0 12) (.l 5 12 3) (.l 5 12 3) (.l 5 0 12)) (.l 0 4 3) (.l 0 4 3) (.b 5 (.l 5 12 3) (.b 6 (.l 6 12 3) (.l 6 0 12) (.l 6 0 12) (.l 6 12 3) (.l 6 4 5) (.l 6 12 3) (.l 6 12 3) (.b 1 (.l 1 12 5) (.l 1 4 3) (.l 1 4 3) (.l 1 12 6) (.l 1 6 3) (.l 1 12 4) (.l 1 12 4) (.l 1 5 3))) (.b 6 (.l 6 12 3) (.l 6 0 12) (.l 6 0 12) (.l 6 12 3) (.l 6 4 5) (.l 6 12 3) (.l 6 12 3) (.b 1 (.l 1 12 5) (.l 1 4 3) (.l 1 4 3) (.l 1 12 6) (.l 1 6 3) (.l 1 12 4) (.l 1 12 4) (.l 1 5 3))) (.l 5 12 3) (.l 5 0 12) (.l 5 12 3) (.l 5 12 3) (.l 5 0 12)) (.b 1 (.l 1 12 0) (.l 1 4 3) (.l 1 4 3) (.l 1 12 0) (.b 6 (.l 6 12 3) (.l 6 3 0) (.l 6 3 0) (.l 6 12 3) (.l 6 3 1) (.l 6 12 3) (.l 6 12 3) (.l 6 3 1)) (.l 1 12 4) (.l 1 12 4) (.b 5 (.l 5 12 3) (.l 5 3 1) (.l 5 3 1) (.l 5 12 3) (.l 5 3 0) (.l 5 12 3) (.l 5 12 3) (.l 5 3 0))) (.l 0 12 4) (.l 0 12 4) (.b 5 (.l 5 12 3) (.l 5 3 0) (.l 5 3 0) (.l 5 12 3) (.l 5 3 0) (.l 5 12 3) (.l 5 12 3) (.l 5 3 0))) (.l 4 12 3) (.l 4 12 3) (.b 9 (.l 9 4 3) (.l 9 12 4) (.l 9 12 4) (.l 9 4 3) (.l 9 12 4) (.l 9 4 3) (.l 9 4 3) (.l 9 12 4))

private lemma t13Cert3_7_7_valid :
    t13Cert3_7_7.check ((Assign13_3.empty.set 12 .c7).set 3 .c7) = true := by
  decide +kernel


private lemma hasNo3Cycle_map_lab3 {f : Lab3 → Lab3}
    (hf : ∀ a b, (f a).dot (f b) = a.dot b) {y : Fin 13 → Lab3}
    (hno : HasNo3Cycle (invertByLabels T13 (fun u => (y u).toVec))) :
    HasNo3Cycle (invertByLabels T13 (fun u => (f (y u)).toVec)) := by
  intro u v w ⟨h1, h2, h3⟩
  have hedge : ∀ a b : Fin 13,
      (invertByLabels T13 (fun x => (f (y x)).toVec)).edge a b →
      (invertByLabels T13 (fun x => (y x).toVec)).edge a b := by
    intro a b hab
    simp only [invertByLabels, ← Lab3.dot_eq_gf2Dot, hf] at hab ⊢
    exact hab
  exact hno u v w ⟨hedge u v h1, hedge v w h2, hedge w u h3⟩

private lemma exists_s3_canon (c : Lab3) :
    ∃ f : Lab3 → Lab3,
      (∀ a b, (f a).dot (f b) = a.dot b) ∧
      f .c0 = .c0 ∧ f .c7 = .c7 ∧
      (f c = .c0 ∨ f c = .c1 ∨ f c = .c3 ∨ f c = .c7) := by
  cases c
  · exact ⟨id, fun _ _ => rfl, rfl, rfl, Or.inl rfl⟩
  · exact ⟨id, fun _ _ => rfl, rfl, rfl, Or.inr (Or.inl rfl)⟩
  · exact ⟨Lab3.swap01, Lab3.dot_swap01, rfl, rfl, Or.inr (Or.inl rfl)⟩
  · exact ⟨id, fun _ _ => rfl, rfl, rfl, Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨fun x => x.swap12.swap01, fun a b => by rw [Lab3.dot_swap01, Lab3.dot_swap12],
      rfl, rfl, Or.inr (Or.inl rfl)⟩
  · exact ⟨Lab3.swap12, Lab3.dot_swap12, rfl, rfl, Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨fun x => x.swap01.swap12, fun a b => by rw [Lab3.dot_swap12, Lab3.dot_swap01],
      rfl, rfl, Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨id, fun _ _ => rfl, rfl, rfl, Or.inr (Or.inr (Or.inr rfl))⟩

private lemma match_two_set (v1 : Fin 13) (l0 l1 : Lab3) (y : Fin 13 → Lab3)
    (h0 : y 12 = l0) (h1 : y v1 = l1) :
    ∀ i c, ((Assign13_3.empty.set 12 l0).set v1 l1).get i = some c → y i = c := by
  intro i c hget
  rw [Assign13_3.get_set] at hget
  by_cases hi1 : i = v1
  · subst hi1; simp only [↓reduceIte, Option.some.injEq] at hget; exact h1.trans hget
  · simp only [hi1, ↓reduceIte] at hget
    rw [Assign13_3.get_set] at hget
    by_cases hi0 : i = 12
    · subst hi0; simp only [↓reduceIte, Option.some.injEq] at hget; exact h0.trans hget
    · simp only [hi0, ↓reduceIte] at hget
      fin_cases i <;> simp [Assign13_3.get, Assign13_3.empty] at hget

/-- **100% Unconditional Pure-Kernel Proof that `inv(T13) > 3` (`¬ HasInvLe T13 3`):**
`S_3`-canonicalization reduces any 3-labelling to 20 canonical `(y 12, y v1)` subcases, each
refuted by a verified `Cert13_3` branch-and-bound tree checked purely by `decide +kernel`. -/
theorem not_hasInvLe_T13_three : ¬ HasInvLe T13 3 := by
  rw [hasInvLe_iff_labels_no3Cycle]
  rintro ⟨y, hno⟩
  let y0 : Fin 13 → Lab3 := fun u => Lab3.ofVec (y u)
  have hno0 : HasNo3Cycle (invertByLabels T13 (fun u => (y0 u).toVec)) := by
    have heq : (fun u => (y0 u).toVec) = y := funext fun u => Lab3.toVec_ofVec (y u)
    rwa [heq]
  obtain ⟨f0, hf0_dot, _, _, hf0_c⟩ := exists_s3_canon (y0 12)
  let y1 : Fin 13 → Lab3 := fun u => f0 (y0 u)
  have hno1 : HasNo3Cycle (invertByLabels T13 (fun u => (y1 u).toVec)) :=
    hasNo3Cycle_map_lab3 hf0_dot hno0
  rcases hf0_c with hc0 | hc1 | hc3 | hc7
  · -- y1 12 = c0: full S3 fixes c0, canonicalize y1 9 ∈ {c0, c1, c3, c7}
    obtain ⟨f1, hf1_dot, hf1_0, _, hf1_c⟩ := exists_s3_canon (y1 9)
    let y2 : Fin 13 → Lab3 := fun u => f1 (y1 u)
    have hno2 : HasNo3Cycle (invertByLabels T13 (fun u => (y2 u).toVec)) :=
      hasNo3Cycle_map_lab3 hf1_dot hno1
    have hy2_12 : y2 12 = .c0 := by simp [y2, y1, hc0, hf1_0]
    rcases hf1_c with h9 | h9 | h9 | h9
    · exact Cert13_3.sound t13Cert3_0_0 _ y2 (match_two_set 9 .c0 .c0 y2 hy2_12 h9) t13Cert3_0_0_valid hno2
    · exact Cert13_3.sound t13Cert3_0_1 _ y2 (match_two_set 9 .c0 .c1 y2 hy2_12 h9) t13Cert3_0_1_valid hno2
    · exact Cert13_3.sound t13Cert3_0_3 _ y2 (match_two_set 9 .c0 .c3 y2 hy2_12 h9) t13Cert3_0_3_valid hno2
    · exact Cert13_3.sound t13Cert3_0_7 _ y2 (match_two_set 9 .c0 .c7 y2 hy2_12 h9) t13Cert3_0_7_valid hno2
  · -- y1 12 = c1: swap12 fixes c1, merges c4->c2 and c5->c3 on vertex 3
    have hy1_12 : y1 12 = .c1 := hc1
    cases h3 : y1 3
    · exact Cert13_3.sound t13Cert3_1_0 _ y1 (match_two_set 3 .c1 .c0 y1 hy1_12 h3) t13Cert3_1_0_valid hno1
    · exact Cert13_3.sound t13Cert3_1_1 _ y1 (match_two_set 3 .c1 .c1 y1 hy1_12 h3) t13Cert3_1_1_valid hno1
    · exact Cert13_3.sound t13Cert3_1_2 _ y1 (match_two_set 3 .c1 .c2 y1 hy1_12 h3) t13Cert3_1_2_valid hno1
    · exact Cert13_3.sound t13Cert3_1_3 _ y1 (match_two_set 3 .c1 .c3 y1 hy1_12 h3) t13Cert3_1_3_valid hno1
    · let y2 : Fin 13 → Lab3 := fun u => (y1 u).swap12
      exact Cert13_3.sound t13Cert3_1_2 _ y2
        (match_two_set 3 .c1 .c2 y2 (by simp [y2, hy1_12, Lab3.swap12]) (by simp [y2, h3, Lab3.swap12]))
        t13Cert3_1_2_valid (hasNo3Cycle_map_lab3 Lab3.dot_swap12 hno1)
    · let y2 : Fin 13 → Lab3 := fun u => (y1 u).swap12
      exact Cert13_3.sound t13Cert3_1_3 _ y2
        (match_two_set 3 .c1 .c3 y2 (by simp [y2, hy1_12, Lab3.swap12]) (by simp [y2, h3, Lab3.swap12]))
        t13Cert3_1_3_valid (hasNo3Cycle_map_lab3 Lab3.dot_swap12 hno1)
    · exact Cert13_3.sound t13Cert3_1_6 _ y1 (match_two_set 3 .c1 .c6 y1 hy1_12 h3) t13Cert3_1_6_valid hno1
    · exact Cert13_3.sound t13Cert3_1_7 _ y1 (match_two_set 3 .c1 .c7 y1 hy1_12 h3) t13Cert3_1_7_valid hno1
  · -- y1 12 = c3: swap01 fixes c3, merges c2->c1 and c6->c5 on vertex 3
    have hy1_12 : y1 12 = .c3 := hc3
    cases h3 : y1 3
    · exact Cert13_3.sound t13Cert3_3_0 _ y1 (match_two_set 3 .c3 .c0 y1 hy1_12 h3) t13Cert3_3_0_valid hno1
    · exact Cert13_3.sound t13Cert3_3_1 _ y1 (match_two_set 3 .c3 .c1 y1 hy1_12 h3) t13Cert3_3_1_valid hno1
    · let y2 : Fin 13 → Lab3 := fun u => (y1 u).swap01
      exact Cert13_3.sound t13Cert3_3_1 _ y2
        (match_two_set 3 .c3 .c1 y2 (by simp [y2, hy1_12, Lab3.swap01]) (by simp [y2, h3, Lab3.swap01]))
        t13Cert3_3_1_valid (hasNo3Cycle_map_lab3 Lab3.dot_swap01 hno1)
    · exact Cert13_3.sound t13Cert3_3_3 _ y1 (match_two_set 3 .c3 .c3 y1 hy1_12 h3) t13Cert3_3_3_valid hno1
    · exact Cert13_3.sound t13Cert3_3_4 _ y1 (match_two_set 3 .c3 .c4 y1 hy1_12 h3) t13Cert3_3_4_valid hno1
    · exact Cert13_3.sound t13Cert3_3_5 _ y1 (match_two_set 3 .c3 .c5 y1 hy1_12 h3) t13Cert3_3_5_valid hno1
    · let y2 : Fin 13 → Lab3 := fun u => (y1 u).swap01
      exact Cert13_3.sound t13Cert3_3_5 _ y2
        (match_two_set 3 .c3 .c5 y2 (by simp [y2, hy1_12, Lab3.swap01]) (by simp [y2, h3, Lab3.swap01]))
        t13Cert3_3_5_valid (hasNo3Cycle_map_lab3 Lab3.dot_swap01 hno1)
    · exact Cert13_3.sound t13Cert3_3_7 _ y1 (match_two_set 3 .c3 .c7 y1 hy1_12 h3) t13Cert3_3_7_valid hno1
  · -- y1 12 = c7: full S3 fixes c7, canonicalize y1 3 ∈ {c0, c1, c3, c7}
    obtain ⟨f1, hf1_dot, _, hf1_7, hf1_c⟩ := exists_s3_canon (y1 3)
    let y2 : Fin 13 → Lab3 := fun u => f1 (y1 u)
    have hno2 : HasNo3Cycle (invertByLabels T13 (fun u => (y2 u).toVec)) :=
      hasNo3Cycle_map_lab3 hf1_dot hno1
    have hy2_12 : y2 12 = .c7 := by simp [y2, y1, hc7, hf1_7]
    rcases hf1_c with h3 | h3 | h3 | h3
    · exact Cert13_3.sound t13Cert3_7_0 _ y2 (match_two_set 3 .c7 .c0 y2 hy2_12 h3) t13Cert3_7_0_valid hno2
    · exact Cert13_3.sound t13Cert3_7_1 _ y2 (match_two_set 3 .c7 .c1 y2 hy2_12 h3) t13Cert3_7_1_valid hno2
    · exact Cert13_3.sound t13Cert3_7_3 _ y2 (match_two_set 3 .c7 .c3 y2 hy2_12 h3) t13Cert3_7_3_valid hno2
    · exact Cert13_3.sound t13Cert3_7_7 _ y2 (match_two_set 3 .c7 .c7 y2 hy2_12 h3) t13Cert3_7_7_valid hno2

/-- Exact inversion number of `T13`: `invNum T13 = 4`. -/
theorem invNum_T13 : invNum T13 = 4 := by
  rw [invNum_eq_iff]
  exact ⟨hasInvLe_T13_four, Or.inr not_hasInvLe_T13_three⟩

/-- Exact tournament minimum rank of `T13`: `tmr T13 = 4`. -/
theorem tmr_T13 : tmr T13 = 4 := by
  apply le_antisymm
  · exact (tmr_le_invNum T13).trans (le_of_eq invNum_T13)
  · exact two_mul_add_two_le_tmr_of_not_hasInvLe_odd (r := 1) not_hasInvLe_T13_three

/-! ## 4. All 13 Vertex Deletions of `T13` Have Exact Inversion Number `3` -/

private def lab3OfNat : ℕ → Lab3
  | 0 => .c0 | 1 => .c1 | 2 => .c2 | 3 => .c3
  | 4 => .c4 | 5 => .c5 | 6 => .c6 | _ => .c7

private def t13DelWit3 (d u : Fin 13) : Lab3 :=
  let code : ℕ :=
    match d.val, u.val with
    | 0, 2 | 0, 3 | 0, 4 | 0, 11 => 3
    | 0, 5 | 0, 6 => 1
    | 0, 7 | 0, 10 => 6
    | 0, 12 => 2
    | 1, 2 | 1, 3 | 1, 4 | 1, 11 => 3
    | 1, 5 => 1
    | 1, 6 | 1, 7 | 1, 10 => 6
    | 1, 12 => 2
    | 2, 3 | 2, 4 | 2, 11 => 3
    | 2, 5 | 2, 6 => 5
    | 2, 7 | 2, 10 | 2, 12 => 2
    | 3, 2 | 3, 4 | 3, 11 => 3
    | 3, 5 | 3, 6 | 3, 7 | 3, 10 => 5
    | 3, 8 | 3, 9 | 3, 12 => 7
    | 4, 2 | 4, 3 | 4, 11 => 3
    | 4, 5 | 4, 6 | 4, 7 | 4, 10 => 5
    | 4, 8 | 4, 12 => 7
    | 5, 2 | 5, 3 | 5, 4 | 5, 11 => 3
    | 5, 6 => 1
    | 5, 7 | 5, 10 => 6
    | 5, 12 => 2
    | 6, 2 | 6, 3 | 6, 4 | 6, 11 => 3
    | 6, 5 => 1
    | 6, 7 | 6, 10 => 6
    | 6, 12 => 2
    | 7, 2 | 7, 11 => 1
    | 7, 3 | 7, 4 => 6
    | 7, 5 | 7, 6 | 7, 10 => 3
    | 7, 12 => 4
    | 8, 2 | 8, 3 | 8, 4 | 8, 11 => 3
    | 8, 5 | 8, 6 | 8, 7 | 8, 10 => 5
    | 8, 9 | 8, 12 => 7
    | 9, 2 | 9, 3 | 9, 4 | 9, 11 => 3
    | 9, 5 | 9, 6 | 9, 7 | 9, 10 => 5
    | 9, 8 | 9, 12 => 7
    | 10, 2 | 10, 3 | 10, 4 | 10, 11 => 3
    | 10, 5 | 10, 6 => 5
    | 10, 7 | 10, 12 => 2
    | 11, 2 => 1
    | 11, 3 | 11, 4 => 6
    | 11, 5 | 11, 6 | 11, 7 | 11, 10 => 3
    | 11, 12 => 4
    | 12, 2 | 12, 3 | 12, 4 => 1
    | 12, 5 | 12, 6 | 12, 7 => 3
    | 12, 8 | 12, 9 => 7
    | 12, 10 => 4
    | 12, 11 => 6
    | _, _ => 0
  lab3OfNat code

private lemma t13DelWit3_no3Cycle :
    ∀ d u v w : Fin 13,
      (u != d && v != d && w != d) →
      !(t13FlipEdge3 u v (t13DelWit3 d u) (t13DelWit3 d v) &&
        t13FlipEdge3 v w (t13DelWit3 d v) (t13DelWit3 d w) &&
        t13FlipEdge3 w u (t13DelWit3 d w) (t13DelWit3 d u)) = true := by
  decide +kernel

/-- Every one-vertex deletion `T13 - d` has inversion number at most `3`. -/
theorem hasInvLe_T13_delete_three (d : Fin 13) : HasInvLe (T13.delete d) 3 := by
  rw [hasInvLe_iff_labels_no3Cycle]
  refine ⟨fun x => (t13DelWit3 d x.1).toVec, ?_⟩
  intro ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ ⟨h1, h2, h3⟩
  have hne : (u != d && v != d && w != d) = true := by simp [hu, hv, hw]
  have hcheck := t13DelWit3_no3Cycle d u v w hne
  have hf : ∀ (a b : {x : Fin 13 // x ≠ d}),
      (invertByLabels (T13.delete d) (fun x => (t13DelWit3 d x.1).toVec)).edge a b →
      t13FlipEdge3 a.1 b.1 (t13DelWit3 d a.1) (t13DelWit3 d b.1) = true := by
    intro a b hab
    simp only [invertByLabels, Tournament.delete, Tournament.induce, Tournament.comap, T13,
      Tournament.ofBool, ← Lab3.dot_eq_gf2Dot] at hab
    simpa [t13FlipEdge3] using hab
  have h1' := hf ⟨u, hu⟩ ⟨v, hv⟩ h1
  have h2' := hf ⟨v, hv⟩ ⟨w, hw⟩ h2
  have h3' := hf ⟨w, hw⟩ ⟨u, hu⟩ h3
  simp [h1', h2', h3'] at hcheck

/-- Flat partial assignment of `Lab2` labels on `Fin 13` for deletion lower bounds. -/
structure Assign13_2 where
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
  a10 : Option Lab2
  a11 : Option Lab2
  a12 : Option Lab2

def Assign13_2.empty : Assign13_2 :=
  ⟨none, none, none, none, none, none, none, none, none, none, none, none, none⟩

def Assign13_2.get (st : Assign13_2) (v : Fin 13) : Option Lab2 :=
  match v.val with
  | 0 => st.a0 | 1 => st.a1 | 2 => st.a2 | 3 => st.a3 | 4 => st.a4
  | 5 => st.a5 | 6 => st.a6 | 7 => st.a7 | 8 => st.a8 | 9 => st.a9
  | 10 => st.a10 | 11 => st.a11 | _ => st.a12

def Assign13_2.set (st : Assign13_2) (v : Fin 13) (c : Lab2) : Assign13_2 :=
  match v.val with
  | 0 => { st with a0 := some c }   | 1 => { st with a1 := some c }
  | 2 => { st with a2 := some c }   | 3 => { st with a3 := some c }
  | 4 => { st with a4 := some c }   | 5 => { st with a5 := some c }
  | 6 => { st with a6 := some c }   | 7 => { st with a7 := some c }
  | 8 => { st with a8 := some c }   | 9 => { st with a9 := some c }
  | 10 => { st with a10 := some c } | 11 => { st with a11 := some c }
  | _ => { st with a12 := some c }

private lemma Assign13_2.get_set (st : Assign13_2) (v i : Fin 13) (c : Lab2) :
    (st.set v c).get i = if i = v then some c else st.get i := by
  fin_cases v <;> fin_cases i <;> simp [Assign13_2.set, Assign13_2.get]

/-- Refutation tree certificate for `T13 - d` at `k = 2`. -/
inductive Cert13_2 where
  | l (u v w : Fin 13)
  | b (v : Fin 13) (c0 c1 c2 c3 : Cert13_2)

def t13FlipEdge2 (u v : Fin 13) (lu lv : Lab2) : Bool :=
  if lu.dot lv then t13Adj v u else t13Adj u v

def Cert13_2.checkAvoid (d : Fin 13) (st : Assign13_2) : Cert13_2 → Bool
  | .l u v w =>
    if u != d && v != d && w != d then
      match st.get u, st.get v, st.get w with
      | some lu, some lv, some lw =>
        t13FlipEdge2 u v lu lv && t13FlipEdge2 v w lv lw && t13FlipEdge2 w u lw lu
      | _, _, _ => false
    else false
  | .b v c0 c1 c2 c3 =>
    c0.checkAvoid d (st.set v .c0) && c1.checkAvoid d (st.set v .c1) &&
    c2.checkAvoid d (st.set v .c2) && c3.checkAvoid d (st.set v .c3)

theorem Cert13_2.sound_delete (d : Fin 13) (t : Cert13_2) (st : Assign13_2)
    (y : Fin 13 → Lab2)
    (hmatch : ∀ i c, st.get i = some c → y i = c)
    (hcheck : t.checkAvoid d st = true) :
    ¬ HasNo3Cycle (invertByLabels (T13.delete d) (fun x => (y x.1).toVec)) := by
  induction t generalizing st with
  | l u v w =>
    simp only [Cert13_2.checkAvoid] at hcheck
    by_cases hne : (u != d && v != d && w != d) = true
    · simp only [hne, ↓reduceIte] at hcheck
      simp only [Bool.and_eq_true, bne_iff_ne] at hne
      rcases hne with ⟨⟨hu_ne, hv_ne⟩, hw_ne⟩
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
            have hedge : ∀ (a b : {x : Fin 13 // x ≠ d}),
                t13FlipEdge2 a.1 b.1 (y a.1) (y b.1) = true →
                (invertByLabels (T13.delete d) (fun x => (y x.1).toVec)).edge a b := by
              intro a b hab
              simp only [invertByLabels, Tournament.delete, Tournament.induce, Tournament.comap,
                T13, Tournament.ofBool, ← Lab2.dot_eq_gf2Dot]
              simpa [t13FlipEdge2] using hab
            rw [← hyu, ← hyv] at h1
            rw [← hyv, ← hyw] at h2
            rw [← hyw, ← hyu] at h3
            exact hno ⟨u, hu_ne⟩ ⟨v, hv_ne⟩ ⟨w, hw_ne⟩
              ⟨hedge ⟨u, hu_ne⟩ ⟨v, hv_ne⟩ h1,
               hedge ⟨v, hv_ne⟩ ⟨w, hw_ne⟩ h2,
               hedge ⟨w, hw_ne⟩ ⟨u, hu_ne⟩ h3⟩
    · simp [hne] at hcheck
  | b v c0 c1 c2 c3 ih0 ih1 ih2 ih3 =>
    simp only [Cert13_2.checkAvoid, Bool.and_eq_true] at hcheck
    rcases hcheck with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    have hstep : ∀ (c : Lab2), y v = c → ∀ i e, (st.set v c).get i = some e → y i = e := by
      intro c hyc i e hget
      rw [Assign13_2.get_set] at hget
      by_cases hi : i = v
      · subst hi; simp only [↓reduceIte, Option.some.injEq] at hget; exact hyc.trans hget
      · simp only [hi, ↓reduceIte] at hget; exact hmatch i e hget
    cases hv : y v
    · exact ih0 (st.set v .c0) (hstep .c0 hv) h0
    · exact ih1 (st.set v .c1) (hstep .c1 hv) h1
    · exact ih2 (st.set v .c2) (hstep .c2 hv) h2
    · exact ih3 (st.set v .c3) (hstep .c3 hv) h3

private def t13DelCert2_A : Cert13_2 :=
  .b 2 (.b 3 (.b 10 (.l 10 2 3) (.l 10 2 3) (.l 10 2 3) (.l 10 2 3)) (.b 10 (.l 10 2 3) (.b 4 (.l 4 10 2) (.b 9 (.l 9 4 3) (.l 9 10 2) (.l 9 4 3) (.l 9 10 2)) (.l 4 10 2) (.b 9 (.l 9 4 3) (.l 9 10 2) (.b 7 (.l 7 10 2) (.b 11 (.l 11 2 7) (.l 11 2 3) (.l 11 2 4) (.l 11 2 3)) (.l 7 10 2) (.l 7 3 9)) (.l 9 10 2))) (.l 10 2 3) (.b 4 (.l 4 10 2) (.b 9 (.l 9 4 3) (.l 9 10 2) (.l 9 10 2) (.b 7 (.l 7 10 2) (.l 7 4 9) (.b 8 (.l 8 3 7) (.l 8 10 2) (.l 8 10 2) (.l 8 9 3)) (.l 7 10 2))) (.b 7 (.l 7 10 2) (.l 7 3 4) (.b 8 (.l 8 3 7) (.l 8 10 2) (.l 8 3 4) (.l 8 7 4)) (.l 7 10 2)) (.l 4 10 2))) (.b 10 (.l 10 2 3) (.l 10 2 3) (.b 4 (.l 4 10 2) (.l 4 10 2) (.b 9 (.l 9 4 3) (.l 9 4 3) (.l 9 10 2) (.l 9 10 2)) (.b 9 (.l 9 4 3) (.b 7 (.l 7 10 2) (.l 7 10 2) (.b 11 (.l 11 2 7) (.l 11 2 4) (.l 11 2 3) (.l 11 2 3)) (.l 7 3 9)) (.l 9 10 2) (.l 9 10 2))) (.b 4 (.l 4 10 2) (.b 7 (.l 7 10 2) (.b 8 (.l 8 3 7) (.l 8 3 4) (.l 8 10 2) (.l 8 7 4)) (.l 7 3 4) (.l 7 10 2)) (.b 9 (.l 9 4 3) (.l 9 10 2) (.l 9 10 2) (.b 7 (.l 7 10 2) (.b 8 (.l 8 3 7) (.l 8 10 2) (.l 8 10 2) (.l 8 9 3)) (.l 7 4 9) (.l 7 10 2))) (.l 4 10 2))) (.b 10 (.l 10 2 3) (.b 4 (.l 4 10 2) (.b 7 (.l 7 10 2) (.b 11 (.l 11 2 7) (.l 11 2 3) (.l 11 2 3) (.l 11 2 4)) (.l 7 10 2) (.l 7 4 3)) (.l 4 10 2) (.b 9 (.b 7 (.l 7 10 2) (.b 8 (.b 11 (.l 11 2 7) (.l 11 2 3) (.l 11 2 3) (.b 12 (.l 12 9 4) (.l 12 10 2) (.l 12 11 2) (.l 12 10 2))) (.l 8 10 2) (.l 8 9 4) (.l 8 10 2)) (.l 7 10 2) (.l 7 9 4)) (.l 9 3 4) (.l 9 3 4) (.l 9 10 2))) (.b 4 (.l 4 10 2) (.l 4 10 2) (.b 7 (.l 7 10 2) (.l 7 10 2) (.b 11 (.l 11 2 7) (.l 11 2 3) (.l 11 2 3) (.l 11 2 4)) (.l 7 4 3)) (.b 9 (.b 7 (.l 7 10 2) (.l 7 10 2) (.b 8 (.b 11 (.l 11 2 7) (.l 11 2 3) (.l 11 2 3) (.b 12 (.l 12 9 4) (.l 12 11 2) (.l 12 10 2) (.l 12 10 2))) (.l 8 9 4) (.l 8 10 2) (.l 8 10 2)) (.l 7 9 4)) (.l 9 3 4) (.l 9 3 4) (.l 9 10 2))) (.l 10 2 3))) (.b 3 (.b 4 (.b 7 (.b 8 (.l 8 3 7) (.l 8 2 7) (.l 8 3 7) (.l 8 2 7)) (.l 7 2 3) (.b 9 (.l 9 4 7) (.l 9 2 3) (.b 8 (.l 8 3 7) (.l 8 2 7) (.l 8 3 9) (.l 8 2 9)) (.l 9 2 3)) (.l 7 2 3)) (.l 4 2 3) (.b 7 (.b 8 (.l 8 3 7) (.l 8 2 7) (.l 8 3 4) (.l 8 2 4)) (.l 7 2 3) (.b 8 (.l 8 3 7) (.l 8 2 7) (.l 8 3 4) (.l 8 2 4)) (.l 7 2 3)) (.l 4 2 3)) (.b 8 (.l 8 3 2) (.b 7 (.l 7 8 2) (.l 7 3 8) (.l 7 8 2) (.l 7 3 8)) (.l 8 3 2) (.b 4 (.b 10 (.l 10 2 4) (.l 10 3 2) (.l 10 2 4) (.l 10 3 2)) (.b 9 (.l 9 4 2) (.b 7 (.l 7 8 2) (.l 7 3 8) (.l 7 9 2) (.l 7 4 9)) (.l 9 8 2) (.l 9 3 8)) (.l 4 8 2) (.l 4 3 8))) (.b 4 (.b 7 (.b 8 (.l 8 3 7) (.l 8 2 7) (.l 8 4 7) (.l 8 2 3)) (.l 7 2 3) (.l 7 3 4) (.l 7 2 4)) (.l 4 2 3) (.b 9 (.l 9 4 3) (.l 9 2 3) (.b 7 (.l 7 9 3) (.l 7 2 3) (.l 7 4 9) (.l 7 2 9)) (.l 9 2 4)) (.b 7 (.b 9 (.l 9 4 2) (.l 9 2 3) (.l 9 3 7) (.l 9 2 7)) (.l 7 2 3) (.l 7 4 2) (.b 9 (.l 9 4 2) (.l 9 2 3) (.l 9 7 2) (.l 9 4 7)))) (.b 4 (.b 7 (.b 8 (.l 8 3 2) (.l 8 2 7) (.l 8 4 7) (.l 8 2 7)) (.l 7 2 4) (.l 7 3 2) (.l 7 2 4)) (.b 7 (.b 8 (.l 8 3 2) (.l 8 2 7) (.l 8 4 2) (.l 8 2 7)) (.b 8 (.l 8 3 2) (.l 8 7 3) (.l 8 4 2) (.l 8 7 4)) (.l 7 3 2) (.l 7 4 3)) (.l 4 3 2) (.b 9 (.l 9 4 2) (.l 9 3 4) (.l 9 3 2) (.b 7 (.l 7 9 2) (.l 7 3 9) (.l 7 3 2) (.l 7 9 4))))) (.b 3 (.b 4 (.b 7 (.b 8 (.l 8 3 7) (.l 8 3 7) (.l 8 2 7) (.l 8 2 7)) (.b 9 (.l 9 4 7) (.b 8 (.l 8 3 7) (.l 8 3 9) (.l 8 2 7) (.l 8 2 9)) (.l 9 2 3) (.l 9 2 3)) (.l 7 2 3) (.l 7 2 3)) (.b 7 (.b 8 (.l 8 3 7) (.l 8 3 4) (.l 8 2 7) (.l 8 2 4)) (.b 8 (.l 8 3 7) (.l 8 3 4) (.l 8 2 7) (.l 8 2 4)) (.l 7 2 3) (.l 7 2 3)) (.l 4 2 3) (.l 4 2 3)) (.b 4 (.b 7 (.b 8 (.l 8 3 7) (.l 8 4 7) (.l 8 2 7) (.l 8 2 3)) (.l 7 3 4) (.l 7 2 3) (.l 7 2 4)) (.b 9 (.l 9 4 3) (.b 7 (.l 7 9 3) (.l 7 4 9) (.l 7 2 3) (.l 7 2 9)) (.l 9 2 3) (.l 9 2 4)) (.l 4 2 3) (.b 7 (.b 9 (.l 9 4 2) (.l 9 3 7) (.l 9 2 3) (.l 9 2 7)) (.l 7 4 2) (.l 7 2 3) (.b 9 (.l 9 4 2) (.l 9 7 2) (.l 9 2 3) (.l 9 4 7)))) (.b 8 (.l 8 3 2) (.l 8 3 2) (.b 7 (.l 7 8 2) (.l 7 8 2) (.l 7 3 8) (.l 7 3 8)) (.b 4 (.b 10 (.l 10 2 4) (.l 10 2 4) (.l 10 3 2) (.l 10 3 2)) (.l 4 8 2) (.b 9 (.l 9 4 2) (.l 9 8 2) (.b 7 (.l 7 8 2) (.l 7 9 2) (.l 7 3 8) (.l 7 4 9)) (.l 9 3 8)) (.l 4 3 8))) (.b 4 (.b 7 (.b 8 (.l 8 3 2) (.l 8 4 7) (.l 8 2 7) (.l 8 2 7)) (.l 7 3 2) (.l 7 2 4) (.l 7 2 4)) (.l 4 3 2) (.b 7 (.b 8 (.l 8 3 2) (.l 8 4 2) (.l 8 2 7) (.l 8 2 7)) (.l 7 3 2) (.b 8 (.l 8 3 2) (.l 8 4 2) (.l 8 7 3) (.l 8 7 4)) (.l 7 4 3)) (.b 9 (.l 9 4 2) (.l 9 3 2) (.l 9 3 4) (.b 7 (.l 7 9 2) (.l 7 3 2) (.l 7 3 9) (.l 7 9 4))))) (.b 3 (.b 4 (.b 7 (.b 8 (.l 8 3 7) (.l 8 2 7) (.l 8 2 7) (.l 8 3 7)) (.l 7 2 3) (.l 7 2 3) (.b 9 (.l 9 4 7) (.l 9 2 3) (.l 9 2 3) (.l 9 4 7))) (.l 4 2 3) (.l 4 2 3) (.b 7 (.b 8 (.l 8 3 7) (.l 8 2 4) (.l 8 2 4) (.l 8 3 7)) (.l 7 2 3) (.l 7 2 3) (.b 8 (.l 8 3 7) (.l 8 2 4) (.l 8 2 4) (.l 8 3 7)))) (.b 4 (.b 7 (.b 8 (.l 8 3 2) (.l 8 2 7) (.l 8 2 7) (.l 8 4 7)) (.l 7 2 4) (.l 7 2 4) (.l 7 3 2)) (.b 9 (.l 9 4 2) (.b 7 (.l 7 9 2) (.l 7 4 9) (.l 7 9 3) (.l 7 3 2)) (.l 9 4 3) (.l 9 3 2)) (.b 7 (.b 9 (.l 9 4 2) (.l 9 2 7) (.l 9 2 7) (.l 9 3 2)) (.l 7 3 4) (.b 9 (.l 9 4 2) (.l 9 3 7) (.l 9 7 4) (.l 9 3 2)) (.l 7 3 2)) (.l 4 3 2)) (.b 4 (.b 7 (.b 8 (.l 8 3 2) (.l 8 2 7) (.l 8 2 7) (.l 8 4 7)) (.l 7 2 4) (.l 7 2 4) (.l 7 3 2)) (.b 7 (.b 9 (.l 9 4 2) (.l 9 2 7) (.l 9 2 7) (.l 9 3 2)) (.b 9 (.l 9 4 2) (.l 9 7 4) (.l 9 3 7) (.l 9 3 2)) (.l 7 3 4) (.l 7 3 2)) (.b 9 (.l 9 4 2) (.l 9 4 3) (.b 7 (.l 7 9 2) (.l 7 9 3) (.l 7 4 9) (.l 7 3 2)) (.l 9 3 2)) (.l 4 3 2)) (.b 8 (.b 4 (.b 7 (.l 7 8 3) (.l 7 2 4) (.l 7 2 4) (.l 7 8 3)) (.l 4 2 8) (.l 4 2 8) (.b 7 (.l 7 8 3) (.b 9 (.b 10 (.l 10 2 3) (.l 10 7 2) (.b 11 (.l 11 2 10) (.l 11 8 3) (.l 11 8 3) (.b 12 (.l 12 8 3) (.l 12 2 10) (.l 12 11 7) (.l 12 8 3))) (.l 10 2 3)) (.l 9 2 8) (.l 9 2 8) (.l 9 7 2)) (.b 9 (.b 10 (.l 10 2 3) (.b 11 (.l 11 2 10) (.l 11 8 3) (.l 11 8 3) (.b 12 (.l 12 8 3) (.l 12 11 7) (.l 12 2 10) (.l 12 8 3))) (.l 10 7 2) (.l 10 2 3)) (.l 9 2 8) (.l 9 2 8) (.l 9 7 2)) (.l 7 8 3))) (.l 8 2 3) (.l 8 2 3) (.b 7 (.l 7 8 3) (.l 7 2 8) (.l 7 2 8) (.l 7 8 3))))

private lemma t13DelCert2_A_valid_0 : t13DelCert2_A.checkAvoid 0 Assign13_2.empty = true := by
  decide +kernel

private lemma t13DelCert2_A_valid_1 : t13DelCert2_A.checkAvoid 1 Assign13_2.empty = true := by
  decide +kernel

private lemma t13DelCert2_A_valid_5 : t13DelCert2_A.checkAvoid 5 Assign13_2.empty = true := by
  decide +kernel

private lemma t13DelCert2_A_valid_6 : t13DelCert2_A.checkAvoid 6 Assign13_2.empty = true := by
  decide +kernel

private def t13DelCert2_B : Cert13_2 :=
  .b 0 (.b 4 (.b 5 (.l 5 0 4) (.l 5 0 4) (.l 5 0 4) (.l 5 0 4)) (.b 5 (.l 5 0 4) (.b 6 (.b 9 (.l 9 4 6) (.l 9 5 0) (.l 9 4 6) (.l 9 5 0)) (.l 6 5 0) (.b 9 (.l 9 4 6) (.l 9 5 0) (.b 10 (.l 10 9 4) (.l 10 4 6) (.b 11 (.l 11 4 10) (.l 11 9 4) (.l 11 4 6) (.l 11 10 6)) (.l 10 5 0)) (.l 9 5 0)) (.l 6 5 0)) (.l 5 0 4) (.b 6 (.b 9 (.l 9 4 6) (.l 9 5 0) (.l 9 4 6) (.b 11 (.l 11 5 0) (.l 11 6 9) (.l 11 4 9) (.l 11 5 0))) (.l 6 5 0) (.l 6 5 0) (.b 9 (.b 10 (.l 10 9 4) (.l 10 5 0) (.l 10 5 0) (.b 11 (.l 11 5 0) (.l 11 9 4) (.b 12 (.l 12 9 4) (.l 12 5 0) (.l 12 5 0) (.l 12 11 10)) (.l 11 5 0))) (.l 9 5 0) (.l 9 5 0) (.b 11 (.l 11 5 0) (.b 10 (.b 12 (.l 12 9 11) (.l 12 4 9) (.l 12 5 0) (.l 12 4 10)) (.l 10 4 9) (.l 10 5 0) (.l 10 4 11)) (.l 11 4 9) (.l 11 5 0))))) (.b 5 (.l 5 0 4) (.l 5 0 4) (.b 6 (.b 9 (.l 9 4 6) (.l 9 4 6) (.l 9 5 0) (.l 9 5 0)) (.b 9 (.l 9 4 6) (.b 10 (.l 10 9 4) (.b 11 (.l 11 4 10) (.l 11 4 6) (.l 11 9 4) (.l 11 10 6)) (.l 10 4 6) (.l 10 5 0)) (.l 9 5 0) (.l 9 5 0)) (.l 6 5 0) (.l 6 5 0)) (.b 6 (.b 9 (.l 9 4 6) (.l 9 4 6) (.l 9 5 0) (.b 11 (.l 11 5 0) (.l 11 4 9) (.l 11 6 9) (.l 11 5 0))) (.l 6 5 0) (.l 6 5 0) (.b 9 (.b 10 (.l 10 9 4) (.l 10 5 0) (.l 10 5 0) (.b 11 (.l 11 5 0) (.b 12 (.l 12 9 4) (.l 12 5 0) (.l 12 5 0) (.l 12 11 10)) (.l 11 9 4) (.l 11 5 0))) (.l 9 5 0) (.l 9 5 0) (.b 11 (.l 11 5 0) (.l 11 4 9) (.b 10 (.b 12 (.l 12 9 11) (.l 12 5 0) (.l 12 4 9) (.l 12 4 10)) (.l 10 5 0) (.l 10 4 9) (.l 10 4 11)) (.l 11 5 0))))) (.b 5 (.l 5 0 4) (.b 6 (.b 9 (.l 9 4 6) (.l 9 5 0) (.b 10 (.b 11 (.l 11 4 10) (.l 11 6 10) (.l 11 5 0) (.l 11 4 9)) (.l 10 4 6) (.l 10 4 6) (.l 10 5 0)) (.l 9 4 6)) (.l 6 5 0) (.b 9 (.b 10 (.l 10 9 4) (.l 10 5 0) (.b 11 (.l 11 5 0) (.l 11 6 4) (.l 11 5 0) (.l 11 10 6)) (.l 10 5 0)) (.l 9 5 0) (.l 9 6 4) (.l 9 5 0)) (.l 6 5 0)) (.b 6 (.b 9 (.l 9 4 6) (.b 10 (.b 11 (.l 11 4 10) (.l 11 5 0) (.l 11 6 10) (.l 11 4 9)) (.l 10 4 6) (.l 10 4 6) (.l 10 5 0)) (.l 9 5 0) (.l 9 4 6)) (.b 9 (.b 10 (.l 10 9 4) (.b 11 (.l 11 5 0) (.l 11 5 0) (.l 11 6 4) (.l 11 10 6)) (.l 10 5 0) (.l 10 5 0)) (.l 9 6 4) (.l 9 5 0) (.l 9 5 0)) (.l 6 5 0) (.l 6 5 0)) (.l 5 0 4))) (.b 4 (.b 5 (.l 5 0 4) (.b 6 (.b 9 (.l 9 4 5) (.l 9 0 6) (.l 9 4 5) (.l 9 0 6)) (.l 6 0 4) (.b 9 (.l 9 4 5) (.l 9 0 6) (.l 9 4 5) (.b 11 (.l 11 9 0) (.l 11 0 5) (.l 11 4 6) (.l 11 0 5))) (.l 6 0 4)) (.l 5 0 4) (.b 6 (.b 9 (.l 9 4 5) (.l 9 0 6) (.l 9 4 6) (.l 9 0 5)) (.l 6 0 4) (.b 9 (.l 9 4 5) (.l 9 0 6) (.b 10 (.l 10 9 4) (.l 10 0 4) (.b 11 (.l 11 4 10) (.l 11 0 5) (.l 11 4 5) (.l 11 0 6)) (.l 10 0 4)) (.l 9 0 5)) (.l 6 0 4))) (.b 5 (.b 6 (.b 9 (.l 9 4 0) (.l 9 0 6) (.l 9 4 0) (.l 9 0 6)) (.l 6 4 5) (.b 9 (.l 9 4 0) (.l 9 0 6) (.l 9 4 0) (.b 11 (.l 11 4 0) (.l 11 5 9) (.l 11 4 0) (.l 11 0 6))) (.l 6 4 5)) (.l 5 4 0) (.b 6 (.b 9 (.l 9 4 0) (.l 9 0 6) (.l 9 4 0) (.l 9 0 6)) (.l 6 4 5) (.l 6 5 0) (.b 9 (.l 9 4 0) (.l 9 6 4) (.l 9 4 0) (.b 10 (.l 10 9 0) (.l 10 4 5) (.l 10 5 0) (.b 11 (.l 11 4 0) (.l 11 10 4) (.l 11 4 0) (.l 11 6 4))))) (.l 5 4 0)) (.b 5 (.l 5 0 4) (.b 6 (.b 9 (.l 9 4 5) (.l 9 0 6) (.b 10 (.b 11 (.l 11 4 10) (.l 11 0 5) (.l 11 5 9) (.l 11 0 4)) (.l 10 0 4) (.l 10 4 5) (.l 10 0 6)) (.l 9 0 4)) (.l 6 0 4) (.l 6 4 5) (.b 9 (.l 9 4 5) (.b 11 (.l 11 6 0) (.l 11 0 5) (.l 11 9 0) (.l 11 0 4)) (.l 9 6 0) (.l 9 0 4))) (.b 6 (.b 9 (.l 9 4 6) (.l 9 0 6) (.l 9 5 0) (.l 9 0 4)) (.l 6 0 4) (.l 6 5 0) (.b 9 (.b 10 (.l 10 9 4) (.l 10 0 4) (.l 10 5 0) (.b 11 (.l 11 5 0) (.b 12 (.l 12 9 4) (.l 12 0 4) (.l 12 5 0) (.l 12 11 10)) (.l 11 9 4) (.l 11 0 4))) (.l 9 6 5) (.l 9 5 0) (.l 9 0 4))) (.b 6 (.b 9 (.l 9 4 6) (.l 9 0 6) (.l 9 5 4) (.l 9 0 4)) (.l 6 0 4) (.b 9 (.b 10 (.l 10 9 4) (.l 10 0 4) (.b 11 (.b 12 (.l 12 9 4) (.l 12 0 4) (.l 12 10 11) (.l 12 0 5)) (.l 11 0 5) (.l 11 9 4) (.l 11 0 4)) (.l 10 0 5)) (.l 9 0 6) (.l 9 5 4) (.l 9 0 4)) (.l 6 0 5))) (.b 5 (.b 6 (.b 9 (.l 9 4 0) (.l 9 0 6) (.b 10 (.b 11 (.l 11 4 0) (.l 11 0 10) (.l 11 5 0) (.l 11 0 9)) (.l 10 0 6) (.l 10 4 0) (.l 10 0 6)) (.l 9 0 6)) (.l 6 4 5) (.l 6 4 0) (.b 9 (.l 9 4 0) (.b 11 (.l 11 4 0) (.l 11 5 6) (.l 11 5 0) (.l 11 4 9)) (.l 9 6 0) (.l 9 4 5))) (.l 5 4 0) (.b 6 (.b 9 (.l 9 4 0) (.l 9 0 6) (.l 9 5 0) (.l 9 0 6)) (.b 9 (.l 9 4 0) (.l 9 6 4) (.l 9 5 0) (.b 11 (.l 11 4 0) (.l 11 5 4) (.l 11 6 0) (.l 11 9 5))) (.l 6 4 0) (.l 6 5 4)) (.b 6 (.b 9 (.l 9 4 0) (.l 9 0 6) (.l 9 5 6) (.l 9 0 5)) (.b 9 (.l 9 4 0) (.l 9 6 4) (.b 11 (.l 11 4 0) (.l 11 0 5) (.l 11 6 0) (.l 11 0 9)) (.l 9 0 5)) (.l 6 4 0) (.l 6 0 5)))) (.b 4 (.b 5 (.l 5 0 4) (.l 5 0 4) (.b 6 (.b 9 (.l 9 4 5) (.l 9 4 5) (.l 9 0 6) (.l 9 0 6)) (.b 9 (.l 9 4 5) (.l 9 4 5) (.l 9 0 6) (.b 11 (.l 11 9 0) (.l 11 4 6) (.l 11 0 5) (.l 11 0 5))) (.l 6 0 4) (.l 6 0 4)) (.b 6 (.b 9 (.l 9 4 5) (.l 9 4 6) (.l 9 0 6) (.l 9 0 5)) (.b 9 (.l 9 4 5) (.b 10 (.l 10 9 4) (.b 11 (.l 11 4 10) (.l 11 4 5) (.l 11 0 5) (.l 11 0 6)) (.l 10 0 4) (.l 10 0 4)) (.l 9 0 6) (.l 9 0 5)) (.l 6 0 4) (.l 6 0 4))) (.b 5 (.l 5 0 4) (.b 6 (.b 9 (.l 9 4 6) (.l 9 5 0) (.l 9 0 6) (.l 9 0 4)) (.l 6 5 0) (.l 6 0 4) (.b 9 (.b 10 (.l 10 9 4) (.l 10 5 0) (.l 10 0 4) (.b 11 (.l 11 5 0) (.l 11 9 4) (.b 12 (.l 12 9 4) (.l 12 5 0) (.l 12 0 4) (.l 12 11 10)) (.l 11 0 4))) (.l 9 5 0) (.l 9 6 5) (.l 9 0 4))) (.b 6 (.b 9 (.l 9 4 5) (.b 10 (.b 11 (.l 11 4 10) (.l 11 5 9) (.l 11 0 5) (.l 11 0 4)) (.l 10 4 5) (.l 10 0 4) (.l 10 0 6)) (.l 9 0 6) (.l 9 0 4)) (.l 6 4 5) (.l 6 0 4) (.b 9 (.l 9 4 5) (.l 9 6 0) (.b 11 (.l 11 6 0) (.l 11 9 0) (.l 11 0 5) (.l 11 0 4)) (.l 9 0 4))) (.b 6 (.b 9 (.l 9 4 6) (.l 9 5 4) (.l 9 0 6) (.l 9 0 4)) (.b 9 (.b 10 (.l 10 9 4) (.b 11 (.b 12 (.l 12 9 4) (.l 12 10 11) (.l 12 0 4) (.l 12 0 5)) (.l 11 9 4) (.l 11 0 5) (.l 11 0 4)) (.l 10 0 4) (.l 10 0 5)) (.l 9 5 4) (.l 9 0 6) (.l 9 0 4)) (.l 6 0 4) (.l 6 0 5))) (.b 5 (.b 6 (.b 9 (.l 9 4 0) (.l 9 4 0) (.l 9 0 6) (.l 9 0 6)) (.b 9 (.l 9 4 0) (.l 9 4 0) (.l 9 0 6) (.b 11 (.l 11 4 0) (.l 11 4 0) (.l 11 5 9) (.l 11 0 6))) (.l 6 4 5) (.l 6 4 5)) (.b 6 (.b 9 (.l 9 4 0) (.l 9 4 0) (.l 9 0 6) (.l 9 0 6)) (.l 6 5 0) (.l 6 4 5) (.b 9 (.l 9 4 0) (.l 9 4 0) (.l 9 6 4) (.b 10 (.l 10 9 0) (.l 10 5 0) (.l 10 4 5) (.b 11 (.l 11 4 0) (.l 11 4 0) (.l 11 10 4) (.l 11 6 4))))) (.l 5 4 0) (.l 5 4 0)) (.b 5 (.b 6 (.b 9 (.l 9 4 0) (.b 10 (.b 11 (.l 11 4 0) (.l 11 5 0) (.l 11 0 10) (.l 11 0 9)) (.l 10 4 0) (.l 10 0 6) (.l 10 0 6)) (.l 9 0 6) (.l 9 0 6)) (.l 6 4 0) (.l 6 4 5) (.b 9 (.l 9 4 0) (.l 9 6 0) (.b 11 (.l 11 4 0) (.l 11 5 0) (.l 11 5 6) (.l 11 4 9)) (.l 9 4 5))) (.b 6 (.b 9 (.l 9 4 0) (.l 9 5 0) (.l 9 0 6) (.l 9 0 6)) (.l 6 4 0) (.b 9 (.l 9 4 0) (.l 9 5 0) (.l 9 6 4) (.b 11 (.l 11 4 0) (.l 11 6 0) (.l 11 5 4) (.l 11 9 5))) (.l 6 5 4)) (.l 5 4 0) (.b 6 (.b 9 (.l 9 4 0) (.l 9 5 6) (.l 9 0 6) (.l 9 0 5)) (.l 6 4 0) (.b 9 (.l 9 4 0) (.b 11 (.l 11 4 0) (.l 11 6 0) (.l 11 0 5) (.l 11 0 9)) (.l 9 6 4) (.l 9 0 5)) (.l 6 0 5)))) (.b 4 (.b 5 (.l 5 0 4) (.b 6 (.b 9 (.l 9 4 5) (.l 9 0 6) (.l 9 0 5) (.l 9 4 6)) (.l 6 0 4) (.l 6 0 4) (.b 9 (.l 9 4 5) (.b 11 (.l 11 9 0) (.l 11 0 5) (.l 11 0 6) (.l 11 4 5)) (.l 9 0 5) (.l 9 4 6))) (.b 6 (.b 9 (.l 9 4 5) (.l 9 0 5) (.l 9 0 6) (.l 9 4 6)) (.l 6 0 4) (.l 6 0 4) (.b 9 (.l 9 4 5) (.l 9 0 5) (.b 11 (.l 11 9 0) (.l 11 0 6) (.l 11 0 5) (.l 11 4 5)) (.l 9 4 6))) (.l 5 0 4)) (.b 5 (.b 6 (.b 9 (.l 9 4 0) (.l 9 0 6) (.l 9 0 6) (.b 11 (.l 11 4 0) (.l 11 0 9) (.l 11 0 9) (.l 11 5 0))) (.l 6 4 5) (.b 9 (.l 9 4 0) (.b 11 (.l 11 4 0) (.l 11 5 9) (.l 11 4 6) (.l 11 5 0)) (.l 9 4 5) (.l 9 6 0)) (.l 6 4 0)) (.l 5 4 0) (.b 6 (.b 9 (.l 9 4 0) (.l 9 0 5) (.l 9 0 6) (.l 9 5 6)) (.l 6 0 5) (.b 9 (.l 9 4 0) (.l 9 0 5) (.b 10 (.l 10 9 0) (.l 10 0 5) (.b 11 (.l 11 4 0) (.l 11 9 4) (.l 11 0 5) (.l 11 10 0)) (.l 10 4 0)) (.l 9 6 0)) (.l 6 4 0)) (.b 6 (.b 9 (.l 9 4 0) (.l 9 0 6) (.l 9 0 6) (.b 11 (.l 11 4 0) (.l 11 0 9) (.l 11 0 9) (.l 11 5 0))) (.b 9 (.l 9 4 0) (.l 9 5 4) (.b 11 (.l 11 4 0) (.l 11 9 4) (.l 11 6 5) (.l 11 5 0)) (.l 9 6 0)) (.l 6 5 4) (.l 6 4 0))) (.b 5 (.b 6 (.b 9 (.l 9 4 0) (.l 9 0 6) (.l 9 0 6) (.b 11 (.l 11 4 0) (.l 11 0 9) (.l 11 0 9) (.l 11 5 0))) (.b 9 (.l 9 4 0) (.l 9 4 5) (.b 11 (.l 11 4 0) (.l 11 4 6) (.l 11 5 9) (.l 11 5 0)) (.l 9 6 0)) (.l 6 4 5) (.l 6 4 0)) (.b 6 (.b 9 (.l 9 4 0) (.l 9 0 6) (.l 9 0 5) (.l 9 5 6)) (.b 9 (.l 9 4 0) (.b 10 (.l 10 9 0) (.b 11 (.l 11 4 0) (.l 11 0 5) (.l 11 9 4) (.l 11 10 0)) (.l 10 0 5) (.l 10 4 0)) (.l 9 0 5) (.l 9 6 0)) (.l 6 0 5) (.l 6 4 0)) (.l 5 4 0) (.b 6 (.b 9 (.l 9 4 0) (.l 9 0 6) (.l 9 0 6) (.b 11 (.l 11 4 0) (.l 11 0 9) (.l 11 0 9) (.l 11 5 0))) (.l 6 5 4) (.b 9 (.l 9 4 0) (.b 11 (.l 11 4 0) (.l 11 6 5) (.l 11 9 4) (.l 11 5 0)) (.l 9 5 4) (.l 9 6 0)) (.l 6 4 0))) (.b 5 (.l 5 0 4) (.b 6 (.b 9 (.l 9 4 6) (.l 9 0 4) (.l 9 0 4) (.l 9 4 6)) (.b 9 (.b 10 (.l 10 9 4) (.b 11 (.l 11 6 0) (.l 11 0 4) (.l 11 0 4) (.l 11 10 0)) (.l 10 0 5) (.l 10 5 4)) (.l 9 0 4) (.l 9 0 4) (.l 9 6 0)) (.l 6 0 5) (.l 6 5 4)) (.b 6 (.b 9 (.l 9 4 6) (.l 9 0 4) (.l 9 0 4) (.l 9 4 6)) (.l 6 0 5) (.b 9 (.b 10 (.l 10 9 4) (.l 10 0 5) (.b 11 (.l 11 6 0) (.l 11 0 4) (.l 11 0 4) (.l 11 10 0)) (.l 10 5 4)) (.l 9 0 4) (.l 9 0 4) (.l 9 6 0)) (.l 6 5 4)) (.l 5 0 4)))

private lemma t13DelCert2_B_valid_1 : t13DelCert2_B.checkAvoid 1 Assign13_2.empty = true := by
  decide +kernel

private lemma t13DelCert2_B_valid_2 : t13DelCert2_B.checkAvoid 2 Assign13_2.empty = true := by
  decide +kernel

private lemma t13DelCert2_B_valid_3 : t13DelCert2_B.checkAvoid 3 Assign13_2.empty = true := by
  decide +kernel

private lemma t13DelCert2_B_valid_7 : t13DelCert2_B.checkAvoid 7 Assign13_2.empty = true := by
  decide +kernel

private lemma t13DelCert2_B_valid_8 : t13DelCert2_B.checkAvoid 8 Assign13_2.empty = true := by
  decide +kernel

private def t13DelCert2_C : Cert13_2 :=
  .b 1 (.b 2 (.b 6 (.l 6 1 2) (.l 6 1 2) (.l 6 1 2) (.l 6 1 2)) (.b 6 (.l 6 1 2) (.b 3 (.l 3 6 1) (.b 8 (.l 8 3 2) (.l 8 6 1) (.l 8 3 2) (.l 8 6 1)) (.l 3 6 1) (.b 7 (.b 10 (.l 10 2 7) (.l 10 6 1) (.l 10 2 7) (.l 10 6 1)) (.l 7 6 1) (.l 7 3 2) (.l 7 6 1))) (.l 6 1 2) (.b 3 (.l 3 6 1) (.b 8 (.l 8 3 2) (.l 8 6 1) (.l 8 6 1) (.b 7 (.l 7 8 2) (.l 7 6 1) (.l 7 6 1) (.b 10 (.b 12 (.l 12 8 2) (.l 12 6 1) (.l 12 6 1) (.l 12 3 10)) (.l 10 6 1) (.l 10 6 1) (.l 10 3 2)))) (.b 8 (.b 7 (.l 7 8 3) (.l 7 2 3) (.l 7 6 1) (.b 10 (.l 10 2 3) (.l 10 6 1) (.l 10 6 1) (.b 12 (.l 12 8 3) (.l 12 2 3) (.l 12 6 1) (.l 12 2 10)))) (.l 8 6 1) (.l 8 6 1) (.l 8 2 3)) (.l 3 6 1))) (.b 6 (.l 6 1 2) (.l 6 1 2) (.b 3 (.l 3 6 1) (.l 3 6 1) (.b 8 (.l 8 3 2) (.l 8 3 2) (.l 8 6 1) (.l 8 6 1)) (.b 7 (.b 10 (.l 10 2 7) (.l 10 2 7) (.l 10 6 1) (.l 10 6 1)) (.l 7 3 2) (.l 7 6 1) (.l 7 6 1))) (.b 3 (.l 3 6 1) (.b 8 (.b 7 (.l 7 8 3) (.l 7 6 1) (.l 7 2 3) (.b 10 (.l 10 2 3) (.l 10 6 1) (.l 10 6 1) (.b 12 (.l 12 8 3) (.l 12 6 1) (.l 12 2 3) (.l 12 2 10)))) (.l 8 6 1) (.l 8 6 1) (.l 8 2 3)) (.b 8 (.l 8 3 2) (.l 8 6 1) (.l 8 6 1) (.b 7 (.l 7 8 2) (.l 7 6 1) (.l 7 6 1) (.b 10 (.b 12 (.l 12 8 2) (.l 12 6 1) (.l 12 6 1) (.l 12 3 10)) (.l 10 6 1) (.l 10 6 1) (.l 10 3 2)))) (.l 3 6 1))) (.b 6 (.l 6 1 2) (.b 3 (.l 3 6 1) (.b 8 (.l 8 3 2) (.l 8 6 1) (.b 7 (.l 7 8 2) (.l 7 6 1) (.b 10 (.l 10 8 3) (.l 10 6 1) (.l 10 7 2) (.l 10 6 1)) (.l 7 6 1)) (.l 8 6 1)) (.l 3 6 1) (.b 8 (.b 7 (.l 7 8 3) (.l 7 6 1) (.b 10 (.l 10 2 3) (.l 10 6 1) (.l 10 7 2) (.l 10 2 3)) (.l 7 6 1)) (.l 8 2 3) (.l 8 2 3) (.l 8 6 1))) (.b 3 (.l 3 6 1) (.l 3 6 1) (.b 8 (.l 8 3 2) (.b 7 (.l 7 8 2) (.b 10 (.l 10 8 3) (.l 10 7 2) (.l 10 6 1) (.l 10 6 1)) (.l 7 6 1) (.l 7 6 1)) (.l 8 6 1) (.l 8 6 1)) (.b 8 (.b 7 (.l 7 8 3) (.b 10 (.l 10 2 3) (.l 10 7 2) (.l 10 6 1) (.l 10 2 3)) (.l 7 6 1) (.l 7 6 1)) (.l 8 2 3) (.l 8 2 3) (.l 8 6 1))) (.l 6 1 2))) (.b 2 (.b 3 (.b 10 (.l 10 2 3) (.l 10 1 3) (.l 10 2 3) (.l 10 1 3)) (.l 3 1 2) (.b 6 (.l 6 1 2) (.b 7 (.b 10 (.l 10 2 3) (.l 10 1 3) (.l 10 2 6) (.l 10 1 7)) (.l 7 1 2) (.l 7 3 6) (.l 7 1 2)) (.l 6 1 2) (.b 8 (.b 7 (.l 7 8 3) (.l 7 1 2) (.b 10 (.l 10 2 3) (.l 10 1 3) (.b 12 (.l 12 8 3) (.l 12 1 2) (.l 12 10 2) (.l 12 1 2)) (.l 10 1 6)) (.l 7 1 2)) (.l 8 1 2) (.l 8 6 3) (.l 8 1 2))) (.l 3 1 2)) (.b 6 (.b 3 (.l 3 6 1) (.b 8 (.l 8 3 1) (.l 8 2 6) (.l 8 3 1) (.l 8 2 6)) (.l 3 6 1) (.b 7 (.b 10 (.l 10 2 1) (.l 10 1 7) (.l 10 2 1) (.l 10 1 7)) (.l 7 2 6) (.l 7 3 1) (.l 7 2 6))) (.l 6 2 1) (.b 3 (.l 3 6 1) (.b 10 (.l 10 2 1) (.l 10 3 2) (.l 10 2 1) (.l 10 3 2)) (.b 8 (.b 7 (.l 7 8 3) (.l 7 1 3) (.l 7 6 1) (.b 10 (.l 10 2 1) (.l 10 1 3) (.l 10 2 1) (.b 12 (.l 12 8 3) (.l 12 1 3) (.l 12 6 1) (.l 12 2 10)))) (.l 8 2 6) (.l 8 6 1) (.l 8 1 3)) (.l 3 2 6)) (.l 6 2 1)) (.b 3 (.b 6 (.l 6 1 2) (.b 7 (.b 8 (.l 8 3 6) (.l 8 1 2) (.l 8 2 6) (.l 8 1 7)) (.l 7 1 2) (.l 7 2 3) (.l 7 1 3)) (.l 6 1 3) (.l 6 2 3)) (.l 3 1 2) (.b 8 (.l 8 3 2) (.l 8 1 2) (.b 6 (.l 6 1 2) (.l 6 8 2) (.l 6 1 8) (.l 6 3 8)) (.l 8 1 3)) (.b 6 (.l 6 1 2) (.l 6 3 1) (.b 7 (.b 8 (.l 8 3 1) (.l 8 1 2) (.l 8 2 7) (.l 8 1 7)) (.l 7 1 2) (.l 7 3 1) (.l 7 6 3)) (.b 7 (.b 8 (.l 8 3 1) (.l 8 1 2) (.l 8 2 7) (.l 8 1 6)) (.l 7 1 2) (.l 7 3 1) (.l 7 1 6)))) (.b 3 (.b 6 (.l 6 1 3) (.l 6 2 1) (.l 6 1 3) (.b 7 (.b 8 (.l 8 3 6) (.l 8 1 7) (.l 8 2 1) (.l 8 1 6)) (.l 7 1 3) (.l 7 2 1) (.l 7 1 3))) (.b 6 (.b 7 (.b 8 (.l 8 3 1) (.l 8 1 7) (.l 8 2 1) (.l 8 1 7)) (.l 7 2 6) (.l 7 2 1) (.l 7 3 2)) (.l 6 2 1) (.b 7 (.b 8 (.l 8 3 1) (.l 8 1 7) (.l 8 2 1) (.l 8 1 7)) (.l 7 3 6) (.l 7 2 1) (.l 7 3 2)) (.l 6 3 1)) (.l 3 2 1) (.b 8 (.l 8 3 1) (.l 8 2 3) (.l 8 2 1) (.b 6 (.l 6 8 3) (.l 6 2 1) (.l 6 2 8) (.l 6 8 1))))) (.b 2 (.b 3 (.b 10 (.l 10 2 3) (.l 10 2 3) (.l 10 1 3) (.l 10 1 3)) (.b 6 (.l 6 1 2) (.l 6 1 2) (.b 7 (.b 10 (.l 10 2 3) (.l 10 2 6) (.l 10 1 3) (.l 10 1 7)) (.l 7 3 6) (.l 7 1 2) (.l 7 1 2)) (.b 8 (.b 7 (.l 7 8 3) (.b 10 (.l 10 2 3) (.b 12 (.l 12 8 3) (.l 12 10 2) (.l 12 1 2) (.l 12 1 2)) (.l 10 1 3) (.l 10 1 6)) (.l 7 1 2) (.l 7 1 2)) (.l 8 6 3) (.l 8 1 2) (.l 8 1 2))) (.l 3 1 2) (.l 3 1 2)) (.b 3 (.b 6 (.l 6 1 2) (.l 6 1 3) (.b 7 (.b 8 (.l 8 3 6) (.l 8 2 6) (.l 8 1 2) (.l 8 1 7)) (.l 7 2 3) (.l 7 1 2) (.l 7 1 3)) (.l 6 2 3)) (.b 8 (.l 8 3 2) (.b 6 (.l 6 1 2) (.l 6 1 8) (.l 6 8 2) (.l 6 3 8)) (.l 8 1 2) (.l 8 1 3)) (.l 3 1 2) (.b 6 (.l 6 1 2) (.b 7 (.b 8 (.l 8 3 1) (.l 8 2 7) (.l 8 1 2) (.l 8 1 7)) (.l 7 3 1) (.l 7 1 2) (.l 7 6 3)) (.l 6 3 1) (.b 7 (.b 8 (.l 8 3 1) (.l 8 2 7) (.l 8 1 2) (.l 8 1 6)) (.l 7 3 1) (.l 7 1 2) (.l 7 1 6)))) (.b 6 (.b 3 (.l 3 6 1) (.l 3 6 1) (.b 8 (.l 8 3 1) (.l 8 3 1) (.l 8 2 6) (.l 8 2 6)) (.b 7 (.b 10 (.l 10 2 1) (.l 10 2 1) (.l 10 1 7) (.l 10 1 7)) (.l 7 3 1) (.l 7 2 6) (.l 7 2 6))) (.b 3 (.l 3 6 1) (.b 8 (.b 7 (.l 7 8 3) (.l 7 6 1) (.l 7 1 3) (.b 10 (.l 10 2 1) (.l 10 2 1) (.l 10 1 3) (.b 12 (.l 12 8 3) (.l 12 6 1) (.l 12 1 3) (.l 12 2 10)))) (.l 8 6 1) (.l 8 2 6) (.l 8 1 3)) (.b 10 (.l 10 2 1) (.l 10 2 1) (.l 10 3 2) (.l 10 3 2)) (.l 3 2 6)) (.l 6 2 1) (.l 6 2 1)) (.b 3 (.b 6 (.l 6 1 3) (.l 6 1 3) (.l 6 2 1) (.b 7 (.b 8 (.l 8 3 6) (.l 8 2 1) (.l 8 1 7) (.l 8 1 6)) (.l 7 2 1) (.l 7 1 3) (.l 7 1 3))) (.l 3 2 1) (.b 6 (.b 7 (.b 8 (.l 8 3 1) (.l 8 2 1) (.l 8 1 7) (.l 8 1 7)) (.l 7 2 1) (.l 7 2 6) (.l 7 3 2)) (.b 7 (.b 8 (.l 8 3 1) (.l 8 2 1) (.l 8 1 7) (.l 8 1 7)) (.l 7 2 1) (.l 7 3 6) (.l 7 3 2)) (.l 6 2 1) (.l 6 3 1)) (.b 8 (.l 8 3 1) (.l 8 2 1) (.l 8 2 3) (.b 6 (.l 6 8 3) (.l 6 2 8) (.l 6 2 1) (.l 6 8 1))))) (.b 2 (.b 3 (.b 10 (.l 10 2 3) (.l 10 1 3) (.l 10 1 3) (.l 10 2 3)) (.l 3 1 2) (.l 3 1 2) (.b 6 (.l 6 1 2) (.b 7 (.b 8 (.l 8 3 7) (.l 8 1 2) (.l 8 1 2) (.l 8 3 7)) (.l 7 1 2) (.l 7 1 2) (.l 7 6 3)) (.b 7 (.b 8 (.l 8 3 7) (.l 8 1 2) (.l 8 1 2) (.l 8 3 7)) (.l 7 1 2) (.l 7 1 2) (.l 7 6 3)) (.l 6 1 2))) (.b 3 (.b 6 (.l 6 1 3) (.l 6 2 1) (.b 7 (.b 8 (.l 8 3 6) (.l 8 1 6) (.l 8 1 7) (.l 8 2 1)) (.l 7 1 3) (.l 7 1 3) (.l 7 2 1)) (.l 6 1 3)) (.b 8 (.l 8 3 1) (.b 6 (.l 6 8 2) (.l 6 2 1) (.l 6 8 1) (.l 6 3 8)) (.l 8 3 2) (.l 8 2 1)) (.b 6 (.b 7 (.b 8 (.l 8 3 1) (.l 8 1 7) (.l 8 1 7) (.l 8 2 1)) (.l 7 2 3) (.l 7 3 6) (.l 7 2 1)) (.l 6 2 1) (.l 6 3 1) (.b 7 (.b 8 (.l 8 3 1) (.l 8 1 7) (.l 8 1 7) (.l 8 2 1)) (.l 7 2 3) (.l 7 6 2) (.l 7 2 1))) (.l 3 2 1)) (.b 3 (.b 6 (.l 6 1 3) (.b 7 (.b 8 (.l 8 3 6) (.l 8 1 7) (.l 8 1 6) (.l 8 2 1)) (.l 7 1 3) (.l 7 1 3) (.l 7 2 1)) (.l 6 2 1) (.l 6 1 3)) (.b 6 (.b 7 (.b 8 (.l 8 3 1) (.l 8 1 7) (.l 8 1 7) (.l 8 2 1)) (.l 7 3 6) (.l 7 2 3) (.l 7 2 1)) (.l 6 3 1) (.l 6 2 1) (.b 7 (.b 8 (.l 8 3 1) (.l 8 1 7) (.l 8 1 7) (.l 8 2 1)) (.l 7 6 2) (.l 7 2 3) (.l 7 2 1))) (.b 8 (.l 8 3 1) (.l 8 3 2) (.b 6 (.l 6 8 2) (.l 6 8 1) (.l 6 2 1) (.l 6 3 8)) (.l 8 2 1)) (.l 3 2 1)) (.b 6 (.l 6 1 2) (.b 3 (.l 3 6 2) (.l 3 1 6) (.b 8 (.l 8 3 1) (.b 10 (.l 10 8 1) (.l 10 1 2) (.l 10 1 2) (.l 10 3 1)) (.l 8 1 6) (.l 8 6 2)) (.b 10 (.l 10 2 3) (.l 10 1 2) (.l 10 1 2) (.l 10 2 3))) (.b 3 (.l 3 6 2) (.b 8 (.l 8 3 1) (.l 8 1 6) (.b 10 (.l 10 8 1) (.l 10 1 2) (.l 10 1 2) (.l 10 3 1)) (.l 8 6 2)) (.l 3 1 6) (.b 10 (.l 10 2 3) (.l 10 1 2) (.l 10 1 2) (.l 10 2 3))) (.l 6 1 2)))

private lemma t13DelCert2_C_valid_0 : t13DelCert2_C.checkAvoid 0 Assign13_2.empty = true := by
  decide +kernel

private lemma t13DelCert2_C_valid_4 : t13DelCert2_C.checkAvoid 4 Assign13_2.empty = true := by
  decide +kernel

private lemma t13DelCert2_C_valid_5 : t13DelCert2_C.checkAvoid 5 Assign13_2.empty = true := by
  decide +kernel

private lemma t13DelCert2_C_valid_9 : t13DelCert2_C.checkAvoid 9 Assign13_2.empty = true := by
  decide +kernel

private lemma t13DelCert2_C_valid_11 : t13DelCert2_C.checkAvoid 11 Assign13_2.empty = true := by
  decide +kernel


private lemma not_hasInvLe_T13_delete_two_of_cert (d : Fin 13) (t : Cert13_2)
    (hvalid : t.checkAvoid d Assign13_2.empty = true) :
    ¬ HasInvLe (T13.delete d) 2 := by
  rw [hasInvLe_iff_labels_no3Cycle]
  rintro ⟨y, hno⟩
  let y2 : Fin 13 → Lab2 := fun u =>
    if h : u ≠ d then Lab2.ofVec (y ⟨u, h⟩) else .c0
  have hno2 : HasNo3Cycle (invertByLabels (T13.delete d) (fun x => (y2 x.1).toVec)) := by
    have heq : (fun x : {u : Fin 13 // u ≠ d} => (y2 x.1).toVec) = y := by
      funext ⟨u, hu⟩
      simp [y2, hu, Lab2.toVec_ofVec]
    rwa [heq]
  exact Cert13_2.sound_delete d t Assign13_2.empty y2
    (fun i _ h => by fin_cases i <;> simp [Assign13_2.get, Assign13_2.empty] at h)
    hvalid hno2

/-- Every one-vertex deletion `T13 - d` has inversion number strictly greater than `2`. -/
theorem not_hasInvLe_T13_delete_two (d : Fin 13) : ¬ HasInvLe (T13.delete d) 2 := by
  have h_ge10 : 10 ≤ d.val → ¬ HasInvLe (T13.delete d) 2 := by
    intro hge hdel
    let emb : Fin 10 → {x : Fin 13 // x ≠ d} := fun i =>
      ⟨t13SubT10Emb i, fun h => by have := congrArg Fin.val h; simp [t13SubT10Emb] at this; omega⟩
    have hinj : Function.Injective emb := fun a b h =>
      t13SubT10Emb_injective (congrArg Subtype.val h)
    have h1 : HasInvLe ((T13.delete d).comap emb hinj) 2 := hdel.comap emb hinj
    have hEq : Iso ((T13.delete d).comap emb hinj) (T13.comap t13SubT10Emb t13SubT10Emb_injective) :=
      ⟨Equiv.refl (Fin 10), fun _ _ => Iff.rfl⟩
    obtain ⟨φ⟩ := T13_sub_T10_iso
    exact not_hasInvLe_T10_two ((HasInvLe.iso (hEq.trans φ)).1 h1)
  fin_cases d
  · exact not_hasInvLe_T13_delete_two_of_cert 0 t13DelCert2_A t13DelCert2_A_valid_0
  · exact not_hasInvLe_T13_delete_two_of_cert 1 t13DelCert2_A t13DelCert2_A_valid_1
  · exact not_hasInvLe_T13_delete_two_of_cert 2 t13DelCert2_B t13DelCert2_B_valid_2
  · exact not_hasInvLe_T13_delete_two_of_cert 3 t13DelCert2_B t13DelCert2_B_valid_3
  · exact not_hasInvLe_T13_delete_two_of_cert 4 t13DelCert2_C t13DelCert2_C_valid_4
  · exact not_hasInvLe_T13_delete_two_of_cert 5 t13DelCert2_A t13DelCert2_A_valid_5
  · exact not_hasInvLe_T13_delete_two_of_cert 6 t13DelCert2_A t13DelCert2_A_valid_6
  · exact not_hasInvLe_T13_delete_two_of_cert 7 t13DelCert2_B t13DelCert2_B_valid_7
  · exact not_hasInvLe_T13_delete_two_of_cert 8 t13DelCert2_B t13DelCert2_B_valid_8
  · exact not_hasInvLe_T13_delete_two_of_cert 9 t13DelCert2_C t13DelCert2_C_valid_9
  · exact h_ge10 (by decide)
  · exact h_ge10 (by decide)
  · exact h_ge10 (by decide)

theorem invNum_T13_delete (d : Fin 13) : invNum (T13.delete d) = 3 := by
  rw [invNum_eq_iff]
  exact ⟨hasInvLe_T13_delete_three d, Or.inr (not_hasInvLe_T13_delete_two d)⟩

/-- `T13` is 4-inversion-critical on 13 vertices. -/
theorem isInvCritical_T13 : IsInvCritical 4 T13 :=
  ⟨invNum_T13, hasInvLe_T13_delete_three⟩

theorem isBound_three_T13 : IsBound 3 T13 := by
  simpa using isInvCritical_T13.isBound (by omega)

/-- **Strict improvement at `k = 4`:** `13 ≤ maxInvCriticalOrder 4` (improving `12 ≤ m_4`). -/
theorem thirteen_le_maxInvCriticalOrder_four : 13 ≤ maxInvCriticalOrder 4 := by
  have h := card_le_maxInvCriticalOrder (k := 4) (by omega) T13 isInvCritical_T13
  simpa using h

theorem thirteen_le_maxBoundOrder_three : 13 ≤ maxBoundOrder 3 := by
  have h := card_le_maxBoundOrder 3 T13 isBound_three_T13
  simpa using h

/-- Updated unconditional `k = 4` bracket: `13 ≤ m_4 ≤ 2 ^ 195 + 1`. -/
theorem maxInvCriticalOrder_four_improved_sandwich :
    13 ≤ maxInvCriticalOrder 4 ∧ maxInvCriticalOrder 4 ≤ 2 ^ 195 + 1 :=
  ⟨thirteen_le_maxInvCriticalOrder_four, (maxInvCriticalOrder_four_sandwich).2⟩

/-! ## 5. Refutation of `R22-2-2` (`T13` is NOT Overfull) -/

/-- `inv(C_3 → T13) = 5` (upper bound by join subadditivity, lower bound by Schur complement). -/
theorem invNum_join_C3_T13 : invNum (join C3 T13) = 5 := by
  apply le_antisymm
  · have h := invNum_join_le C3 T13
    rw [invNum_C3, invNum_T13] at h
    exact h
  · have h1 : tmr T13 + 1 ≤ tmr (join C3 T13) :=
      tmr_add_one_le_tmr_join_left (by rw [tmr_C3])
    have h2 : tmr (join C3 T13) ≤ invNum (join C3 T13) := tmr_le_invNum _
    rw [tmr_T13] at h1
    omega

/-- `T13` is NOT overfull: `inv(C_3 → T13) = 5 ≠ 4 = inv(T13)`. -/
theorem not_isOverfull_T13 : ¬ IsOverfull T13 := by
  unfold IsOverfull
  rw [invNum_join_C3_T13, invNum_T13]
  decide

/-- **Direct Refutation of Conjecture `R22-2-2`:** there exists a 4-inversion-critical tournament
on `13 > 3 * 4` vertices that is NOT overfull. -/
theorem refute_R22_2_2 :
    ∃ (n : ℕ) (T : Tournament (Fin n)), IsInvCritical 4 T ∧ 3 * 4 < n ∧ ¬ IsOverfull T :=
  ⟨13, T13, isInvCritical_T13, by omega, not_isOverfull_T13⟩

/-! ## 6. All-`k ≥ 4` Lower Bound `3 * k + 1 ≤ maxInvCriticalOrder k` via `[T13, C_3, ..., C_3]` -/

/-- Associativity of tournament join: `join T₁ (join T₂ T₃) ≃ join (join T₁ T₂) T₃`. -/
def joinAssocIso {V₁ V₂ V₃ : Type*} (T₁ : Tournament V₁) (T₂ : Tournament V₂)
    (T₃ : Tournament V₃) : Iso (join T₁ (join T₂ T₃)) (join (join T₁ T₂) T₃) where
  toEquiv := (Equiv.sumAssoc V₁ V₂ V₃).symm
  map_edge x y := by
    rcases x with a | b | c <;> rcases y with a' | b' | c' <;> exact Iff.rfl

/-- `dijoinC3 (m + 1) ≃ join (dijoinC3 m) C3`. -/
def dijoinC3SuccIso (m : ℕ) : Iso (dijoinC3 (m + 1)) (join (dijoinC3 m) C3) where
  toEquiv :=
    { toFun := fun x =>
        if h : x.val < 3 * m then .inl ⟨x.val, h⟩
        else .inr ⟨x.val - 3 * m, by omega⟩
      invFun := fun s =>
        match s with
        | .inl a => ⟨a.val, by omega⟩
        | .inr b => ⟨3 * m + b.val, by omega⟩
      left_inv := fun x => by
        by_cases h : x.val < 3 * m
        · simp [h]
        · simp only [h, ↓reduceDIte]; ext; dsimp; omega
      right_inv := fun s => by
        cases s with
        | inl a => simp [a.isLt]
        | inr b =>
          have hnot : ¬ (3 * m + b.val < 3 * m) := by omega
          simp only [hnot, ↓reduceDIte]; congr 1; ext; dsimp; omega }
  map_edge x y := by
    dsimp only [Equiv.coe_fn_mk]
    by_cases hx : x.val < 3 * m <;> by_cases hy : y.val < 3 * m
    · simp only [hx, hy, ↓reduceDIte, join, dijoinC3_edge_iff]
    · simp only [hx, hy, ↓reduceDIte, join, dijoinC3_edge_iff, iff_true]
      left; omega
    · simp only [hx, hy, ↓reduceDIte, join, dijoinC3_edge_iff, iff_false]
      rintro (hlt | ⟨heq, _⟩) <;> omega
    · simp only [hx, hy, ↓reduceDIte, join, C3, dijoinC3_edge_iff]
      have hxdiv : x.val / 3 = m := by omega
      have hydiv : y.val / 3 = m := by omega
      have hxmod : (x.val - 3 * m) % 3 = x.val % 3 := by omega
      have hymod : (y.val - 3 * m) % 3 = y.val % 3 := by omega
      have hxd0 : (x.val - 3 * m) / 3 = 0 := by omega
      have hyd0 : (y.val - 3 * m) / 3 = 0 := by omega
      simp [hxdiv, hydiv, hxmod, hymod, hxd0, hyd0]

/-- Appending `m` copies of `C3` increases `tmr` by at least `m`. -/
theorem tmr_add_le_tmr_join_dijoinC3 {V : Type*} [Fintype V] (T : Tournament V) (m : ℕ) :
    tmr T + m ≤ tmr (join T (dijoinC3 m)) := by
  induction m with
  | zero =>
    have h := tmr_comap_le (join T (dijoinC3 0)) Sum.inl Sum.inl_injective
    have hiso : Iso ((join T (dijoinC3 0)).comap Sum.inl Sum.inl_injective) T :=
      ⟨Equiv.refl V, fun _ _ => Iff.rfl⟩
    rw [tmr_iso hiso] at h
    simpa using h
  | succ k ih =>
    have h1 : Iso (join T (dijoinC3 (k + 1))) (join (join T (dijoinC3 k)) C3) :=
      ((Iso.refl T).join (dijoinC3SuccIso k)).trans (joinAssocIso T (dijoinC3 k) C3)
    rw [tmr_iso h1]
    have h2 := tmr_add_one_le_tmr_join_right (O := join T (dijoinC3 k)) (P := C3) (by rw [tmr_C3])
    omega

/-- Exact inversion number of `[T13, C_3, ..., C_3]` (`m` copies of `C_3`): `4 + m`. -/
theorem invNum_join_T13_dijoinC3 (m : ℕ) : invNum (join T13 (dijoinC3 m)) = 4 + m := by
  apply le_antisymm
  · have h := invNum_join_le T13 (dijoinC3 m)
    rw [invNum_T13, invNum_dijoinC3] at h
    exact h
  · have h1 := tmr_add_le_tmr_join_dijoinC3 T13 m
    have h2 := tmr_le_invNum (join T13 (dijoinC3 m))
    rw [tmr_T13] at h1
    omega

/-- Every vertex deletion of `[T13, C_3, ..., C_3]` has inversion number at most `3 + m`. -/
theorem hasInvLe_join_T13_dijoinC3_delete (m : ℕ) (v : Fin 13 ⊕ Fin (3 * m)) :
    HasInvLe ((join T13 (dijoinC3 m)).delete v) (3 + m) := by
  cases v with
  | inl a =>
    rw [HasInvLe.iso (deleteJoinInlIso T13 (dijoinC3 m) a)]
    exact hasInvLe_join (hasInvLe_T13_delete_three a) (hasInvLe_dijoinC3 m)
  | inr b =>
    have hm : 1 ≤ m := by have := b.isLt; omega
    rw [HasInvLe.iso (deleteJoinInrIso T13 (dijoinC3 m) b)]
    have h := hasInvLe_join hasInvLe_T13_four (hasInvLe_dijoinC3_delete hm b)
    exact h.mono (by omega)

/-- `[T13, C_3, ..., C_3]` is `(4 + m)`-inversion-critical on `13 + 3 * m` vertices. -/
theorem isInvCritical_join_T13_dijoinC3 (m : ℕ) :
    IsInvCritical (4 + m) (join T13 (dijoinC3 m)) := by
  refine ⟨invNum_join_T13_dijoinC3 m, fun v => ?_⟩
  rw [show 4 + m - 1 = 3 + m by omega]
  exact hasInvLe_join_T13_dijoinC3_delete m v

theorem isBound_join_T13_dijoinC3 (m : ℕ) :
    IsBound (3 + m) (join T13 (dijoinC3 m)) := by
  simpa [show 4 + m - 1 = 3 + m by omega] using
    (isInvCritical_join_T13_dijoinC3 m).isBound (by omega)

/-- **All-`k ≥ 4` Lower Bound (`R22-2/ERRATA.md`, `review/review.md`):**
`3 * k + 1 ≤ maxInvCriticalOrder k` for every `k ≥ 4` (strictly improving `3 * k ≤ m_k` for
all even `k ≥ 4`, while `5 * (k - 1) ≤ m_k` improves odd `k ≥ 5`). -/
theorem three_mul_add_one_le_maxInvCriticalOrder {k : ℕ} (hk : 4 ≤ k) :
    3 * k + 1 ≤ maxInvCriticalOrder k := by
  let m := k - 4
  have hkm : 4 + m = k := by omega
  have hcrit : IsInvCritical k (join T13 (dijoinC3 m)) :=
    hkm ▸ isInvCritical_join_T13_dijoinC3 m
  have hcard := card_le_maxInvCriticalOrder (k := k) (by omega) (join T13 (dijoinC3 m)) hcrit
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  omega

/-- Corresponding bound-order lower bound: `3 * k + 4 ≤ maxBoundOrder k` for every `k ≥ 3`. -/
theorem three_mul_add_four_le_maxBoundOrder {k : ℕ} (hk : 3 ≤ k) :
    3 * k + 4 ≤ maxBoundOrder k := by
  let m := k - 3
  have hkm : 3 + m = k := by omega
  have hbd : IsBound k (join T13 (dijoinC3 m)) :=
    hkm ▸ isBound_join_T13_dijoinC3 m
  have hcard := card_le_maxBoundOrder k (join T13 (dijoinC3 m)) hbd
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  omega

end InversionCriticalM3
