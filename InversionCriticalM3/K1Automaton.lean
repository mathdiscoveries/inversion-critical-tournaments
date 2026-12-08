/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import InversionCriticalM3.SmallCasesAndT10

import Mathlib.Tactic

/-!
# Unconditional Pure-Kernel Certification of `L_1` (`m_2 = 6` and BBBP Theorem 0.4 Order/Inv Bounds)

Unconditional pure-kernel formalization of the `k = 1` automaton (`L_1`) results below. Scope:
the kernel proves language equivalence of both DFAs with `L_1`, the rank descent, and the exhaustive DFS bounds on every minimal non-word; minimality of the 32-state DFA and the exact count of `35` minimal non-words are computational facts of the shipped tables, checked offline and not separately proved in Lean.

1. **Exact 125-State Antichain Subset DFA (`k1SubStatesTree`, `k1SubTransTree`):**
   - Compiles the `k = 1` NFA (`NfaState 1` on `8192` states) into a 125-state antichain subset DFA.
   - Proves exact language equivalence `W.map k1Letter ∈ wordLang 1 ↔ k1SubRun 1 W ≠ 0` using
     downward closure + `nfaAcceptsFrom_mono_dom` + soundness, checked purely by `decide +kernel`.
2. **Exact 32-State Minimal DFA Quotient & Acyclic Non-Loop Rank (`k1QuotTree`, `k1MinTransTree`, `k1RankTree`):**
   - Proves `k1Quot` is a DFA homomorphism onto the 32-state minimal DFA preserving the dead state `0`,
     hence `W.map k1Letter ∈ wordLang 1 ↔ k1MinRun 1 W ≠ 0`.
   - Proves every non-loop transition strictly decreases `k1MinRank` (`k1MinRank 1 = 6`, `k1MinRank 0 = 0`),
     so every minimal non-word descends strictly along the non-loop DAG with no self-loops.
3. **Exhaustive Verified DFS Over All Minimal Non-Words (`k1Witnesses`, 35 entries):**
   - Runs a 133-node pure-kernel DFS (`k1CheckMinWordsDFS 6 1 [] [] = true` via `decide +kernel`),
     verifying that EVERY minimal non-word `W` of `L_1` satisfies `W.length ≤ 5` AND
     `HasInvLe (wordTournament W) 2` (via an explicit `Lab2` decyclizing witness).
4. **Unconditional Corollaries for `k = 1` and `inv ≤ 3`:**
   - Every bound `T` of `I_1` has `Fintype.card V ≤ 6` and `invNum T = 2` (`IsInvCritical 2 T`).
   - Exact **`maxBoundOrder 1 = 6`** and **`maxInvCriticalOrder 2 = 6` (`m_2 = 6`)** unconditionally!
   - Sharp subtournament criterion: `HasInvLe T 1 ↔ ∀ S, S.card ≤ 6 → HasInvLe (T.induceFinset S) 1`.
   - Unconditional Conjecture 11 for every tournament with `invNum T ≤ 3`!
-/

@[expose] public section

namespace InversionCriticalM3

open Finset

/-! ## 1. Compact `k = 1` Bitmasks, NFA States, and Exact 1-Step Equivalence -/

/-- 4-bit mask representing a subset of `Class 1` (indexed `2 * x + y`). -/
structure Mask4 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  deriving DecidableEq

/-- 8-bit mask representing a subset of `FullType 1` (`lo` for `x = false`, `hi` for `x = true`). -/
structure Mask8 where
  lo : Mask4
  hi : Mask4
  deriving DecidableEq

/-- Compact `k = 1` NFA state `(yz, C, F)`. -/
structure K1State where
  yz : Bool
  c : Mask4
  f : Mask8
  deriving DecidableEq

/-- Four outgoing transitions indexed by `Fin 4` (`Letter 1`). -/
structure Row4 where
  r0 : ℕ
  r1 : ℕ
  r2 : ℕ
  r3 : ℕ
  deriving DecidableEq

def Row4.get (r : Row4) (a : Fin 4) : ℕ :=
  match a.val with
  | 0 => r.r0 | 1 => r.r1 | 2 => r.r2 | _ => r.r3

/-- Structural lookup in a `Tree4` by base-4 digits of `n : ℕ`. -/
def Tree4.getNat {α : Type*} : Tree4 α → ℕ → α
  | .leaf v, _ => v
  | .node c0 c1 c2 c3, n =>
    match n % 4 with
    | 0 => c0.getNat (n / 4)
    | 1 => c1.getNat (n / 4)
    | 2 => c2.getNat (n / 4)
    | _ => c3.getNat (n / 4)

def Mask4.empty : Mask4 := ⟨false, false, false, false⟩
def Mask8.empty : Mask8 := ⟨Mask4.empty, Mask4.empty⟩

def Mask4.get (m : Mask4) (x y : Bool) : Bool :=
  match x, y with
  | false, false => m.b0
  | false, true => m.b1
  | true, false => m.b2
  | true, true => m.b3

def Mask4.set (m : Mask4) (x y : Bool) : Mask4 :=
  match x, y with
  | false, false => { m with b0 := true }
  | false, true => { m with b1 := true }
  | true, false => { m with b2 := true }
  | true, true => { m with b3 := true }

def Mask4.subset (m₁ m₂ : Mask4) : Bool :=
  (!m₁.b0 || m₂.b0) && (!m₁.b1 || m₂.b1) && (!m₁.b2 || m₂.b2) && (!m₁.b3 || m₂.b3)

def Mask8.get (m : Mask8) (x y n : Bool) : Bool :=
  match x with
  | false => m.lo.get y n
  | true => m.hi.get y n

def Mask8.or (m₁ m₂ : Mask8) : Mask8 :=
  ⟨⟨m₁.lo.b0 || m₂.lo.b0, m₁.lo.b1 || m₂.lo.b1, m₁.lo.b2 || m₂.lo.b2, m₁.lo.b3 || m₂.lo.b3⟩,
   ⟨m₁.hi.b0 || m₂.hi.b0, m₁.hi.b1 || m₂.hi.b1, m₁.hi.b2 || m₂.hi.b2, m₁.hi.b3 || m₂.hi.b3⟩⟩

def Mask8.subset (m₁ m₂ : Mask8) : Bool :=
  m₁.lo.subset m₂.lo && m₁.hi.subset m₂.hi

def Mask8.ofFn (p : Bool → Bool → Bool → Bool) : Mask8 :=
  ⟨⟨p false false false, p false false true, p false true false, p false true true⟩,
   ⟨p true false false, p true false true, p true true false, p true true true⟩⟩

private lemma Mask4.get_set (m : Mask4) (x y x' y' : Bool) :
    (m.set x y).get x' y' = ((x' == x && y' == y) || m.get x' y') := by
  cases x <;> cases y <;> cases x' <;> cases y' <;> simp [Mask4.set, Mask4.get]

private lemma Mask4.subset_iff (m₁ m₂ : Mask4) :
    m₁.subset m₂ = true ↔ ∀ x y, m₁.get x y = true → m₂.get x y = true := by
  rcases m₁ with ⟨a0, a1, a2, a3⟩
  rcases m₂ with ⟨b0, b1, b2, b3⟩
  constructor
  · intro h x y hget
    cases x <;> cases y <;> cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;>
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      simp_all [Mask4.subset, Mask4.get]
  · intro hall
    have h0 := hall false false
    have h1 := hall false true
    have h2 := hall true false
    have h3 := hall true true
    cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;>
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      simp_all [Mask4.subset, Mask4.get]

private lemma Mask8.get_or (m₁ m₂ : Mask8) (x y n : Bool) :
    (m₁.or m₂).get x y n = (m₁.get x y n || m₂.get x y n) := by
  cases x <;> cases y <;> cases n <;> rfl

private lemma Mask8.get_ofFn (p : Bool → Bool → Bool → Bool) (x y n : Bool) :
    (Mask8.ofFn p).get x y n = p x y n := by
  cases x <;> cases y <;> cases n <;> rfl

private lemma Mask8.subset_iff (m₁ m₂ : Mask8) :
    m₁.subset m₂ = true ↔ ∀ x y n, m₁.get x y n = true → m₂.get x y n = true := by
  rcases m₁ with ⟨l1, h1⟩
  rcases m₂ with ⟨l2, h2⟩
  simp only [Mask8.subset, Bool.and_eq_true, Mask4.subset_iff]
  constructor
  · rintro ⟨hl, hh⟩ x y n hget
    cases x
    · exact hl y n hget
    · exact hh y n hget
  · intro hall
    exact ⟨fun y n h => hall false y n h, fun y n h => hall true y n h⟩

/-- Convert a `Fin 4` code to a `Letter 1` (`x = a / 2`, `N = a % 2`). -/
def k1Letter (a : Fin 4) : Letter 1 :=
  match a.val with
  | 0 => (fun _ => false, false)
  | 1 => (fun _ => false, true)
  | 2 => (fun _ => true, false)
  | _ => (fun _ => true, true)

/-- Convert a `Letter 1` to its `Fin 4` code. -/
def k1CodeOfLetter (a : Letter 1) : Fin 4 :=
  match a.1 0, a.2 with
  | false, false => 0
  | false, true => 1
  | true, false => 2
  | true, true => 3

theorem k1Letter_k1CodeOfLetter (a : Letter 1) : k1Letter (k1CodeOfLetter a) = a := by
  rcases a with ⟨x, n⟩
  have hx : (fun _ : Fin 1 => x 0) = x := by
    funext i; fin_cases i; rfl
  rw [← hx]
  cases x 0 <;> cases n <;> rfl

/-- Convert a `K1State` to an `NfaState 1` from `WordEncoding.lean`. -/
def K1State.toNfa (s : K1State) : NfaState 1 :=
  (fun _ => s.yz,
   Finset.univ.filter (fun c : Class 1 => s.c.get (c.1 0) (c.2 0) = true),
   Finset.univ.filter (fun f : FullType 1 => s.f.get (f.1.1 0) (f.1.2 0) f.2 = true))

/-- Domination check `s₁ ⊑ s₂` on compact `K1State`s. -/
def K1State.dom (s₁ s₂ : K1State) : Bool :=
  (s₁.yz == s₂.yz) && s₁.c.subset s₂.c && s₁.f.subset s₂.f

private lemma K1State.dom_sound {s₁ s₂ : K1State} (h : s₁.dom s₂ = true) :
    NfaStateDom s₁.toNfa s₂.toNfa := by
  simp only [K1State.dom, Bool.and_eq_true, beq_iff_eq, Mask4.subset_iff, Mask8.subset_iff] at h
  rcases h with ⟨⟨hyz, hc⟩, hf⟩
  refine ⟨by rw [K1State.toNfa, K1State.toNfa, hyz], ?_, ?_⟩
  · intro c hmem
    simp only [K1State.toNfa, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
    exact hc (c.1 0) (c.2 0) hmem
  · intro f hmem
    simp only [K1State.toNfa, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
    exact hf (f.1.1 0) (f.1.2 0) f.2 hmem

def k1QBit (x₁ y₁ x₂ y₂ : Bool) : Bool :=
  xor (x₁ && x₂) (y₁ && y₂)

def k1ZBad (yz x₁ y₁ n₁ x₂ y₂ n₂ : Bool) : Bool :=
  let q := k1QBit x₁ y₁ x₂ y₂
  let e1 := xor n₁ (yz && y₁)
  let e2 := xor n₂ (yz && y₂)
  ((!q) && e1 && (!e2)) || (q && (!e1) && e2)

def k1InnerBad (x₁ y₁ x₂ y₂ x₃ y₃ : Bool) : Bool :=
  let q12 := k1QBit x₁ y₁ x₂ y₂
  let q23 := k1QBit x₂ y₂ x₃ y₃
  let q13 := k1QBit x₁ y₁ x₃ y₃
  (q12 == q23) && (q13 != q12)

private lemma k1ZBad_eq (yz : Bool) (f₁ f₂ : FullType 1) :
    k1ZBad yz (f₁.1.1 0) (f₁.1.2 0) f₁.2 (f₂.1.1 0) (f₂.1.2 0) f₂.2 =
      zBad (fun _ : Fin 1 => yz) f₁ f₂ := by
  simp [k1ZBad, zBad, k1QBit, gf2Dot, List.finRange_succ]

private lemma k1InnerBad_eq (c₁ c₂ : Class 1) (f : FullType 1) :
    k1InnerBad (c₁.1 0) (c₁.2 0) (c₂.1 0) (c₂.2 0) (f.1.1 0) (f.1.2 0) =
      innerBad c₁ c₂ f := by
  simp [k1InnerBad, innerBad, k1QBit, gf2Dot, List.finRange_succ]

def k1StepWithY (s : K1State) (x n y : Bool) : Option K1State :=
  if s.f.get x y n then none
  else
    let fZ := Mask8.ofFn (fun x' y' n' => k1ZBad s.yz x y n x' y' n')
    let fIn := Mask8.ofFn (fun x' y' _ =>
      (s.c.b0 && k1InnerBad false false x y x' y') ||
      (s.c.b1 && k1InnerBad false true x y x' y') ||
      (s.c.b2 && k1InnerBad true false x y x' y') ||
      (s.c.b3 && k1InnerBad true true x y x' y'))
    some ⟨s.yz, s.c.set x y, (s.f.or fZ).or fIn⟩

/-- Exact NFA successors of compact state `s` on letter `a : Fin 4`. -/
def k1NextStates (s : K1State) (a : Fin 4) : List K1State :=
  let x := decide (a.val ≥ 2)
  let n := decide (a.val % 2 = 1)
  (match k1StepWithY s x n false with | none => [] | some s' => [s']) ++
  (match k1StepWithY s x n true with | none => [] | some s' => [s'])

private lemma k1StepWithY_iff (s : K1State) (a : Fin 4) (y : Bool) (t : NfaState 1) :
    (∃ s' : K1State, k1StepWithY s (decide (a.val ≥ 2)) (decide (a.val % 2 = 1)) y = some s' ∧
      t = s'.toNfa) ↔
    let la := k1Letter a
    let c : Class 1 := (la.1, fun _ => y)
    let f : FullType 1 := (c, la.2)
    f ∉ s.toNfa.2.2 ∧
    t = (s.toNfa.1, insert c s.toNfa.2.1,
      s.toNfa.2.2 ∪
        Finset.univ.filter (fun f' : FullType 1 => zBad s.toNfa.1 f f' = true) ∪
        s.toNfa.2.1.biUnion (fun c₁ => Finset.univ.filter (fun f' : FullType 1 => innerBad c₁ c f' = true))) := by
  have hx : (k1Letter a).1 0 = decide (a.val ≥ 2) := by fin_cases a <;> rfl
  have hn : (k1Letter a).2 = decide (a.val % 2 = 1) := by fin_cases a <;> rfl
  set x := decide (a.val ≥ 2)
  set n := decide (a.val % 2 = 1)
  have hmemf : ((k1Letter a).1, fun _ : Fin 1 => y) = (fun _ : Fin 1 => x, fun _ : Fin 1 => y) := by
    congr 1; funext i; fin_cases i; exact hx
  have hf_not : (((k1Letter a).1, fun _ : Fin 1 => y), (k1Letter a).2) ∉ s.toNfa.2.2 ↔
      s.f.get x y n = false := by
    simp only [K1State.toNfa, Finset.mem_filter, Finset.mem_univ, true_and, hx, hn,
      Bool.not_eq_true]
  unfold k1StepWithY
  cases hfg : s.f.get x y n
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, exists_eq_left', hf_not, hfg,
      true_and]
    constructor <;> (intro ht; subst ht; refine Prod.ext rfl (Prod.ext ?_ ?_))
    · ext c'
      simp only [K1State.toNfa, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Mask4.get_set, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro (⟨hx', hy'⟩ | hget)
        · left
          refine Prod.ext ?_ ?_ <;> (funext i; fin_cases i)
          · simpa [hx] using hx'
          · simpa using hy'
        · exact Or.inr hget
      · rintro (rfl | hget)
        · exact Or.inl ⟨hx, rfl⟩
        · exact Or.inr hget
    · ext f'
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion]
      dsimp only [K1State.toNfa]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Mask8.get_or, Mask8.get_ofFn,
        Bool.or_eq_true, Bool.and_eq_true, ← k1ZBad_eq, ← k1InnerBad_eq, hx, hn]
      constructor
      · rintro ((hf1 | hz) | (((h0 | h1) | h2) | h3))
        · exact Or.inl (Or.inl hf1)
        · exact Or.inl (Or.inr hz)
        · exact Or.inr ⟨(fun _ => false, fun _ => false), h0.1, h0.2⟩
        · exact Or.inr ⟨(fun _ => false, fun _ => true), h1.1, h1.2⟩
        · exact Or.inr ⟨(fun _ => true, fun _ => false), h2.1, h2.2⟩
        · exact Or.inr ⟨(fun _ => true, fun _ => true), h3.1, h3.2⟩
      · rintro ((hf1 | hz) | ⟨c₁, hc₁, hin⟩)
        · exact Or.inl (Or.inl hf1)
        · exact Or.inl (Or.inr hz)
        · right
          cases hc1x : c₁.1 0 <;> cases hc1y : c₁.2 0 <;> simp_all [Mask4.get]
    · ext c'
      simp only [K1State.toNfa, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Mask4.get_set, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro (rfl | hget)
        · exact Or.inl ⟨hx, rfl⟩
        · exact Or.inr hget
      · rintro (⟨hx', hy'⟩ | hget)
        · left
          refine Prod.ext ?_ ?_ <;> (funext i; fin_cases i)
          · simpa [hx] using hx'
          · simpa using hy'
        · exact Or.inr hget
    · ext f'
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion]
      dsimp only [K1State.toNfa]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Mask8.get_or, Mask8.get_ofFn,
        Bool.or_eq_true, Bool.and_eq_true, ← k1ZBad_eq, ← k1InnerBad_eq, hx, hn]
      constructor
      · rintro ((hf1 | hz) | ⟨c₁, hc₁, hin⟩)
        · exact Or.inl (Or.inl hf1)
        · exact Or.inl (Or.inr hz)
        · right
          cases hc1x : c₁.1 0 <;> cases hc1y : c₁.2 0 <;> simp_all [Mask4.get]
      · rintro ((hf1 | hz) | (((h0 | h1) | h2) | h3))
        · exact Or.inl (Or.inl hf1)
        · exact Or.inl (Or.inr hz)
        · exact Or.inr ⟨(fun _ => false, fun _ => false), h0.1, h0.2⟩
        · exact Or.inr ⟨(fun _ => false, fun _ => true), h1.1, h1.2⟩
        · exact Or.inr ⟨(fun _ => true, fun _ => false), h2.1, h2.2⟩
        · exact Or.inr ⟨(fun _ => true, fun _ => true), h3.1, h3.2⟩
  · simp [hf_not, hfg]

private lemma k1NextStates_iff (s : K1State) (a : Fin 4) (t : NfaState 1) :
    (∃ s' ∈ k1NextStates s a, t = s'.toNfa) ↔ nfaStep s.toNfa (k1Letter a) t := by
  constructor
  · rintro ⟨s', hmem, rfl⟩
    unfold k1NextStates at hmem
    simp only [List.mem_append] at hmem
    rcases hmem with h0 | h1
    · cases hstep : k1StepWithY s (decide (a.val ≥ 2)) (decide (a.val % 2 = 1)) false with
      | none => simp [hstep] at h0
      | some s₀ =>
        simp only [hstep, List.mem_singleton] at h0
        subst h0
        exact ⟨fun _ => false, (k1StepWithY_iff s a false s'.toNfa).1 ⟨s', hstep, rfl⟩⟩
    · cases hstep : k1StepWithY s (decide (a.val ≥ 2)) (decide (a.val % 2 = 1)) true with
      | none => simp [hstep] at h1
      | some s₁ =>
        simp only [hstep, List.mem_singleton] at h1
        subst h1
        exact ⟨fun _ => true, (k1StepWithY_iff s a true s'.toNfa).1 ⟨s', hstep, rfl⟩⟩
  · rintro ⟨yv, hstep⟩
    have hyv : yv = fun _ => yv 0 := by funext i; fin_cases i; rfl
    rw [hyv] at hstep
    obtain ⟨s', hs', ht⟩ := (k1StepWithY_iff s a (yv 0) t).2 hstep
    refine ⟨s', ?_, ht⟩
    unfold k1NextStates
    cases hy0 : yv 0
    · rw [hy0] at hs'
      simp [hs']
    · rw [hy0] at hs'
      simp [hs']

/-! ## 2. Verified 125-State Subset DFA and 32-State Minimal DFA Quotient -/

/-- Verified 125-state antichain subset DFA state table for `L_1`. -/
def k1SubStatesTree : Tree4 (List K1State) :=
  .node (.node (.node (.node (.leaf ([])) (.leaf ([⟨false, ⟨true, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, false, true⟩⟩⟩, ⟨true, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, false, true⟩⟩⟩, ⟨true, ⟨true, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨false, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨true, false, true, false⟩, ⟨⟨true, false, true, false⟩, ⟨true, true, true, true⟩⟩⟩, ⟨false, ⟨false, true, true, false⟩, ⟨⟨true, false, true, false⟩, ⟨true, true, false, false⟩⟩⟩, ⟨false, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩, ⟨false, ⟨false, true, false, true⟩, ⟨⟨true, false, false, false⟩, ⟨true, false, true, true⟩⟩⟩, ⟨true, ⟨true, false, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, false, true⟩⟩⟩, ⟨true, ⟨false, true, false, true⟩, ⟨⟨false, false, true, false⟩, ⟨false, true, true, true⟩⟩⟩])) (.leaf ([⟨false, ⟨false, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, false, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨true, false, true, true⟩, ⟨false, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, false, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨false, true, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, false⟩⟩⟩, ⟨true, ⟨true, false, true, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, false, true, true⟩⟩⟩, ⟨true, ⟨false, true, true, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩])) (.leaf ([⟨true, ⟨false, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨false, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨false, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, false, false⟩⟩⟩, ⟨true, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, false, true⟩⟩⟩, ⟨true, ⟨false, true, true, true⟩, ⟨⟨false, false, true, true⟩, ⟨false, true, true, true⟩⟩⟩])) (.leaf ([⟨true, ⟨true, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨false, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([])))) (.node (.node (.leaf ([⟨false, ⟨false, false, true, false⟩, ⟨⟨false, false, false, false⟩, ⟨false, true, false, true⟩⟩⟩, ⟨false, ⟨false, false, false, true⟩, ⟨⟨false, false, false, true⟩, ⟨false, true, false, false⟩⟩⟩, ⟨true, ⟨false, false, true, false⟩, ⟨⟨false, false, false, false⟩, ⟨false, true, true, false⟩⟩⟩, ⟨true, ⟨false, false, false, true⟩, ⟨⟨true, false, false, false⟩, ⟨false, false, false, true⟩⟩⟩])) (.leaf ([⟨false, ⟨true, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨false, true, true, true⟩⟩⟩, ⟨true, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, false, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨true, false, true, false⟩, ⟨⟨true, false, true, false⟩, ⟨true, false, true, false⟩⟩⟩, ⟨false, ⟨true, true, true, false⟩, ⟨⟨true, false, true, true⟩, ⟨true, false, false, false⟩⟩⟩, ⟨false, ⟨true, false, false, true⟩, ⟨⟨true, false, true, false⟩, ⟨true, false, true, false⟩⟩⟩, ⟨false, ⟨true, true, false, true⟩, ⟨⟨true, false, false, false⟩, ⟨true, true, true, false⟩⟩⟩, ⟨true, ⟨true, false, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, false, false, true⟩⟩⟩, ⟨true, ⟨false, true, true, false⟩, ⟨⟨true, false, true, true⟩, ⟨true, false, true, false⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨true, false, true, true⟩, ⟨false, false, true, false⟩⟩⟩, ⟨true, ⟨false, true, false, true⟩, ⟨⟨true, false, true, false⟩, ⟨true, true, true, false⟩⟩⟩, ⟨true, ⟨true, true, false, true⟩, ⟨⟨false, false, true, false⟩, ⟨true, true, true, false⟩⟩⟩])) (.leaf ([⟨false, ⟨true, true, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, false, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨true, false, true, false⟩, ⟨⟨true, false, true, false⟩, ⟨true, true, true, true⟩⟩⟩, ⟨false, ⟨true, true, true, false⟩, ⟨⟨true, false, false, false⟩, ⟨true, true, true, true⟩⟩⟩, ⟨false, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩, ⟨true, ⟨true, false, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨false, true, true, false⟩, ⟨⟨true, false, true, false⟩, ⟨true, true, true, false⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨false, false, true, false⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨false, true, false, true⟩, ⟨⟨true, false, true, false⟩, ⟨true, false, true, true⟩⟩⟩])) (.leaf ([⟨true, ⟨true, false, false, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, false, false⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨false, false, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨false, true, true, false⟩⟩⟩, ⟨true, ⟨false, false, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨false, true, true, false⟩⟩⟩, ⟨true, ⟨false, false, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨false, false, true, true⟩⟩⟩])) (.leaf ([⟨false, ⟨true, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩])) (.leaf ([])) (.leaf ([])))) (.node (.node (.leaf ([⟨false, ⟨true, false, true, false⟩, ⟨⟨true, false, true, false⟩, ⟨false, false, false, false⟩⟩⟩, ⟨false, ⟨false, true, true, false⟩, ⟨⟨true, false, true, true⟩, ⟨false, false, false, true⟩⟩⟩, ⟨false, ⟨true, false, false, true⟩, ⟨⟨true, false, false, false⟩, ⟨false, false, true, false⟩⟩⟩, ⟨true, ⟨true, false, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨false, false, false, false⟩⟩⟩, ⟨true, ⟨false, true, true, false⟩, ⟨⟨true, false, true, true⟩, ⟨true, false, false, false⟩⟩⟩, ⟨true, ⟨true, false, false, true⟩, ⟨⟨false, false, true, false⟩, ⟨false, true, false, false⟩⟩⟩, ⟨true, ⟨false, true, false, true⟩, ⟨⟨true, false, true, false⟩, ⟨true, true, false, false⟩⟩⟩])) (.leaf ([⟨false, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩, ⟨false, ⟨true, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, false, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨true, true, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨false, false, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, false, false⟩⟩⟩, ⟨true, ⟨true, false, false, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, false, false⟩⟩⟩])) (.leaf ([⟨false, ⟨false, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩, ⟨true, ⟨true, false, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, false, true, true⟩⟩⟩, ⟨true, ⟨false, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨false, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, false, true⟩⟩⟩, ⟨true, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, false, true⟩⟩⟩, ⟨true, ⟨false, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨false, true, true, true⟩⟩⟩])) (.leaf ([⟨false, ⟨false, true, true, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨true, true, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, false⟩⟩⟩, ⟨true, ⟨true, false, true, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, false, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩])) (.leaf ([⟨false, ⟨true, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([])))) (.node (.node (.leaf ([⟨false, ⟨true, false, true, false⟩, ⟨⟨false, false, false, false⟩, ⟨true, true, true, true⟩⟩⟩, ⟨false, ⟨false, true, true, false⟩, ⟨⟨false, false, false, true⟩, ⟨true, true, false, true⟩⟩⟩, ⟨false, ⟨true, false, false, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, false, false⟩⟩⟩, ⟨false, ⟨false, true, false, true⟩, ⟨⟨false, false, false, true⟩, ⟨false, true, true, true⟩⟩⟩, ⟨true, ⟨true, false, true, false⟩, ⟨⟨false, false, false, false⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨false, true, true, false⟩, ⟨⟨true, false, false, false⟩, ⟨true, true, true, false⟩⟩⟩, ⟨true, ⟨false, true, false, true⟩, ⟨⟨true, false, false, false⟩, ⟨true, false, true, true⟩⟩⟩])) (.leaf ([⟨false, ⟨true, true, true, false⟩, ⟨⟨true, false, true, true⟩, ⟨true, false, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨true, false, true, true⟩, ⟨true, false, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨false, true, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, false, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨false, false, true, true⟩, ⟨false, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, false, true⟩⟩⟩])) (.leaf ([⟨false, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩, ⟨true, ⟨true, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨false, false, true, true⟩, ⟨⟨true, false, false, true⟩, ⟨false, true, true, true⟩⟩⟩, ⟨true, ⟨false, false, true, true⟩, ⟨⟨true, false, false, true⟩, ⟨false, true, true, true⟩⟩⟩, ⟨true, ⟨false, false, true, true⟩, ⟨⟨false, false, true, true⟩, ⟨false, true, true, true⟩⟩⟩])) (.leaf ([⟨false, ⟨true, true, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨true, false, true, false⟩, ⟨⟨true, false, true, false⟩, ⟨true, true, true, true⟩⟩⟩, ⟨false, ⟨true, true, true, false⟩, ⟨⟨true, false, false, false⟩, ⟨true, true, true, true⟩⟩⟩, ⟨false, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩, ⟨true, ⟨true, false, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨true, false, true, false⟩, ⟨true, true, true, false⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨false, false, true, false⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨false, true, false, true⟩, ⟨⟨true, false, true, false⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, false, true⟩, ⟨⟨true, false, true, false⟩, ⟨true, false, true, true⟩⟩⟩])) (.leaf ([⟨false, ⟨true, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))))) (.node (.node (.node (.leaf ([⟨false, ⟨false, false, false, false⟩, ⟨⟨false, false, false, false⟩, ⟨false, false, false, false⟩⟩⟩, ⟨true, ⟨false, false, false, false⟩, ⟨⟨false, false, false, false⟩, ⟨false, false, false, false⟩⟩⟩])) (.leaf ([⟨false, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩, ⟨true, ⟨true, true, true, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩, ⟨true, ⟨true, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨false, false, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨false, false, true, false⟩, ⟨⟨true, false, true, false⟩, ⟨false, true, false, true⟩⟩⟩, ⟨false, ⟨false, false, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨false, true, false, false⟩⟩⟩, ⟨false, ⟨false, false, true, true⟩, ⟨⟨true, false, false, false⟩, ⟨false, true, true, true⟩⟩⟩, ⟨true, ⟨false, false, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨false, true, true, false⟩⟩⟩, ⟨true, ⟨false, false, false, true⟩, ⟨⟨true, false, true, false⟩, ⟨false, true, false, true⟩⟩⟩, ⟨true, ⟨false, false, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨false, false, false, true⟩⟩⟩, ⟨true, ⟨false, false, true, true⟩, ⟨⟨false, false, true, false⟩, ⟨false, true, true, true⟩⟩⟩])) (.leaf ([⟨true, ⟨true, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, false, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨false, true, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, false, true⟩⟩⟩, ⟨true, ⟨true, true, false, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([⟨false, ⟨false, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨false, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩, ⟨false, ⟨false, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩, ⟨false, ⟨false, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, false, true, true⟩⟩⟩])) (.leaf ([⟨false, ⟨true, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨false, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([])))) (.node (.node (.leaf ([⟨false, ⟨false, false, true, false⟩, ⟨⟨true, false, true, false⟩, ⟨false, false, false, false⟩⟩⟩, ⟨false, ⟨false, false, false, true⟩, ⟨⟨true, false, false, false⟩, ⟨false, false, true, false⟩⟩⟩, ⟨true, ⟨false, false, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨false, false, false, false⟩⟩⟩, ⟨true, ⟨false, false, false, true⟩, ⟨⟨false, false, true, false⟩, ⟨false, true, false, false⟩⟩⟩])) (.leaf ([⟨false, ⟨true, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨false, false, true, true⟩⟩⟩, ⟨true, ⟨true, false, false, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, false, false⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨true, false, true, false⟩, ⟨⟨false, false, false, false⟩, ⟨true, true, true, true⟩⟩⟩, ⟨false, ⟨true, true, true, false⟩, ⟨⟨false, false, false, true⟩, ⟨true, true, false, true⟩⟩⟩, ⟨false, ⟨true, false, false, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, false, false⟩⟩⟩, ⟨false, ⟨false, true, false, true⟩, ⟨⟨false, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨false, ⟨true, true, false, true⟩, ⟨⟨false, false, false, true⟩, ⟨false, true, true, true⟩⟩⟩, ⟨true, ⟨true, false, true, false⟩, ⟨⟨false, false, false, false⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨true, false, false, false⟩, ⟨true, true, true, false⟩⟩⟩, ⟨true, ⟨false, true, false, true⟩, ⟨⟨true, false, false, false⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, false, true⟩, ⟨⟨true, false, false, false⟩, ⟨true, false, true, true⟩⟩⟩])) (.leaf ([⟨true, ⟨true, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, false, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨true, false, false, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, false, false⟩⟩⟩, ⟨false, ⟨false, true, true, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, false, true⟩⟩⟩, ⟨false, ⟨false, true, true, true⟩, ⟨⟨false, false, true, true⟩, ⟨false, true, true, true⟩⟩⟩])) (.leaf ([⟨false, ⟨false, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, false, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨true, true, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, false, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨false, false, true, true⟩, ⟨false, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, false, true⟩⟩⟩])) (.leaf ([⟨true, ⟨true, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩])) (.leaf ([])) (.leaf ([])))) (.node (.node (.leaf ([⟨false, ⟨false, true, false, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, false, false, true⟩⟩⟩, ⟨true, ⟨true, true, false, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, false, false, true⟩⟩⟩, ⟨true, ⟨true, true, false, false⟩, ⟨⟨false, false, true, true⟩, ⟨false, false, true, true⟩⟩⟩])) (.leaf ([⟨false, ⟨true, true, true, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, false⟩⟩⟩, ⟨true, ⟨true, false, true, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨true, false, true, false⟩, ⟨⟨true, false, true, false⟩, ⟨true, true, true, true⟩⟩⟩, ⟨false, ⟨true, true, true, false⟩, ⟨⟨true, false, true, false⟩, ⟨true, true, false, false⟩⟩⟩, ⟨false, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩, ⟨false, ⟨true, true, false, true⟩, ⟨⟨true, false, false, false⟩, ⟨true, false, true, true⟩⟩⟩, ⟨true, ⟨true, false, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, false, true⟩⟩⟩, ⟨true, ⟨false, true, false, true⟩, ⟨⟨true, false, true, false⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, false, true⟩, ⟨⟨false, false, true, false⟩, ⟨false, true, true, true⟩⟩⟩])) (.leaf ([⟨false, ⟨true, true, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩, ⟨true, ⟨false, true, true, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩, ⟨true, ⟨false, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨false, false, true, true⟩⟩⟩])) (.leaf ([⟨false, ⟨false, false, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨false, true, true, true⟩⟩⟩, ⟨true, ⟨false, false, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨false, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨true, true, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, false, true⟩⟩⟩, ⟨true, ⟨true, true, false, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([⟨true, ⟨true, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([])))) (.node (.node (.leaf ([⟨false, ⟨true, false, true, false⟩, ⟨⟨true, false, true, false⟩, ⟨true, true, true, true⟩⟩⟩, ⟨false, ⟨false, true, true, false⟩, ⟨⟨true, false, false, false⟩, ⟨true, true, false, true⟩⟩⟩, ⟨false, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩, ⟨true, ⟨true, false, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨false, true, true, false⟩, ⟨⟨false, false, true, false⟩, ⟨true, true, true, false⟩⟩⟩, ⟨true, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, false, true⟩⟩⟩, ⟨true, ⟨false, true, false, true⟩, ⟨⟨true, false, true, false⟩, ⟨false, false, true, true⟩⟩⟩])) (.leaf ([⟨false, ⟨false, true, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨false, true, true, false⟩, ⟨⟨true, false, true, true⟩, ⟨true, false, false, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨true, false, true, true⟩, ⟨true, false, false, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨true, false, true, true⟩, ⟨false, false, true, true⟩⟩⟩])) (.leaf ([⟨false, ⟨false, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, false, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨false, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨false, true, true, true⟩⟩⟩, ⟨true, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, false, true⟩⟩⟩, ⟨true, ⟨false, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, false, true⟩⟩⟩])) (.leaf ([⟨false, ⟨true, true, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, false, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨true, false, false, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, false, false⟩⟩⟩, ⟨false, ⟨true, true, true, true⟩, ⟨⟨false, false, true, true⟩, ⟨false, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([])) (.leaf ([]))))) (.node (.node (.node (.leaf ([⟨false, ⟨true, false, false, false⟩, ⟨⟨false, false, false, false⟩, ⟨false, false, false, false⟩⟩⟩, ⟨false, ⟨false, true, false, false⟩, ⟨⟨false, false, false, true⟩, ⟨false, false, false, true⟩⟩⟩, ⟨true, ⟨true, false, false, false⟩, ⟨⟨false, false, false, false⟩, ⟨false, false, false, false⟩⟩⟩, ⟨true, ⟨false, true, false, false⟩, ⟨⟨true, false, false, false⟩, ⟨true, false, false, false⟩⟩⟩])) (.leaf ([⟨false, ⟨true, true, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨false, true, true, true⟩⟩⟩, ⟨true, ⟨true, false, true, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨true, true, false, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, false, false, true⟩⟩⟩, ⟨true, ⟨true, true, false, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, false, false, true⟩⟩⟩, ⟨true, ⟨true, true, false, false⟩, ⟨⟨false, false, true, true⟩, ⟨false, false, true, true⟩⟩⟩])) (.leaf ([⟨true, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, false, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨true, false, true, false⟩, ⟨⟨true, false, true, false⟩, ⟨true, true, true, true⟩⟩⟩, ⟨false, ⟨true, true, true, false⟩, ⟨⟨true, false, true, false⟩, ⟨true, true, true, false⟩⟩⟩, ⟨false, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩, ⟨false, ⟨false, true, false, true⟩, ⟨⟨true, false, false, false⟩, ⟨true, true, true, true⟩⟩⟩, ⟨false, ⟨true, true, false, true⟩, ⟨⟨true, false, true, false⟩, ⟨true, false, true, true⟩⟩⟩, ⟨true, ⟨true, false, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨false, true, false, true⟩, ⟨⟨false, false, true, false⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([⟨false, ⟨false, true, true, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, false, true, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨false, true, true, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨false, true, true, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨false, true, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, false⟩⟩⟩, ⟨true, ⟨true, false, true, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([⟨false, ⟨true, true, true, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, false, true, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([])))) (.node (.node (.leaf ([⟨false, ⟨true, false, false, false⟩, ⟨⟨true, false, true, false⟩, ⟨true, false, true, false⟩⟩⟩, ⟨false, ⟨true, true, false, false⟩, ⟨⟨true, false, false, false⟩, ⟨true, false, false, false⟩⟩⟩, ⟨true, ⟨true, false, false, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, false, false, true⟩⟩⟩, ⟨true, ⟨false, true, false, false⟩, ⟨⟨true, false, true, false⟩, ⟨true, false, true, false⟩⟩⟩, ⟨true, ⟨true, true, false, false⟩, ⟨⟨false, false, true, false⟩, ⟨false, false, true, false⟩⟩⟩])) (.leaf ([⟨false, ⟨true, true, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, false, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, false, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨true, false, true, false⟩, ⟨⟨true, false, true, false⟩, ⟨true, true, true, true⟩⟩⟩, ⟨false, ⟨true, true, true, false⟩, ⟨⟨true, false, false, false⟩, ⟨true, true, false, true⟩⟩⟩, ⟨false, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩, ⟨true, ⟨true, false, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨false, false, true, false⟩, ⟨true, true, true, false⟩⟩⟩, ⟨true, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, false, true⟩⟩⟩, ⟨true, ⟨false, true, false, true⟩, ⟨⟨true, false, true, false⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, false, true⟩, ⟨⟨true, false, true, false⟩, ⟨false, false, true, true⟩⟩⟩])) (.leaf ([⟨false, ⟨false, true, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, false, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩, ⟨true, ⟨false, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩, ⟨true, ⟨false, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, false, true, true⟩⟩⟩])) (.leaf ([⟨false, ⟨false, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨true, true, true, false⟩, ⟨⟨true, false, true, true⟩, ⟨true, false, false, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨true, false, true, true⟩, ⟨true, false, false, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨true, false, true, true⟩, ⟨false, false, true, true⟩⟩⟩])) (.leaf ([⟨false, ⟨true, true, true, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([])))) (.node (.node (.leaf ([⟨false, ⟨false, true, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, false, false⟩⟩⟩, ⟨true, ⟨false, true, true, false⟩, ⟨⟨false, false, true, true⟩, ⟨false, true, true, false⟩⟩⟩, ⟨true, ⟨true, false, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, false, false, true⟩⟩⟩])) (.leaf ([⟨false, ⟨true, false, true, false⟩, ⟨⟨true, false, true, false⟩, ⟨true, true, true, true⟩⟩⟩, ⟨false, ⟨true, true, true, false⟩, ⟨⟨true, false, true, false⟩, ⟨true, true, false, true⟩⟩⟩, ⟨false, ⟨true, true, true, true⟩, ⟨⟨true, false, false, false⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, false, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, false, true⟩⟩⟩, ⟨true, ⟨false, true, false, true⟩, ⟨⟨true, false, true, false⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, false, true⟩, ⟨⟨true, false, true, false⟩, ⟨false, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, true⟩, ⟨⟨false, false, true, false⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨true, false, true, false⟩, ⟨⟨true, false, true, false⟩, ⟨false, true, false, true⟩⟩⟩, ⟨false, ⟨false, true, true, false⟩, ⟨⟨true, false, true, true⟩, ⟨false, true, false, true⟩⟩⟩, ⟨false, ⟨true, false, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨false, true, false, false⟩⟩⟩, ⟨false, ⟨true, false, true, true⟩, ⟨⟨true, false, false, false⟩, ⟨false, true, true, true⟩⟩⟩, ⟨true, ⟨true, false, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨false, true, true, false⟩⟩⟩, ⟨true, ⟨true, false, false, true⟩, ⟨⟨true, false, true, false⟩, ⟨false, true, false, true⟩⟩⟩, ⟨true, ⟨false, true, false, true⟩, ⟨⟨true, false, true, false⟩, ⟨true, true, false, true⟩⟩⟩, ⟨true, ⟨true, false, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨false, false, false, true⟩⟩⟩, ⟨true, ⟨true, false, true, true⟩, ⟨⟨false, false, true, false⟩, ⟨false, true, true, true⟩⟩⟩])) (.leaf ([⟨false, ⟨true, false, false, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, false, false⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨false, true, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨false, true, true, true⟩⟩⟩, ⟨true, ⟨true, false, true, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨false, true, true, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([⟨false, ⟨true, true, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨true, false, true, false⟩, ⟨⟨true, false, true, false⟩, ⟨true, true, true, true⟩⟩⟩, ⟨false, ⟨true, true, true, false⟩, ⟨⟨true, false, true, false⟩, ⟨true, true, true, false⟩⟩⟩, ⟨false, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩, ⟨false, ⟨true, true, false, true⟩, ⟨⟨true, false, true, false⟩, ⟨true, false, true, true⟩⟩⟩, ⟨false, ⟨true, true, false, true⟩, ⟨⟨true, false, false, false⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, false, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨false, true, false, true⟩, ⟨⟨true, false, true, false⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, false, true⟩, ⟨⟨false, false, true, false⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([⟨false, ⟨true, true, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([])))) (.node (.node (.leaf ([⟨false, ⟨false, false, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨false, true, true, false⟩⟩⟩, ⟨true, ⟨false, false, true, true⟩, ⟨⟨false, false, true, true⟩, ⟨false, true, true, false⟩⟩⟩, ⟨true, ⟨false, false, true, true⟩, ⟨⟨true, false, false, true⟩, ⟨false, false, true, true⟩⟩⟩])) (.leaf ([⟨false, ⟨true, true, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨false, true, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, false, true, true⟩⟩⟩])) (.leaf ([⟨false, ⟨true, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, false, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨false, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨false, false, true, true⟩⟩⟩, ⟨true, ⟨true, false, false, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, false, false⟩⟩⟩, ⟨true, ⟨false, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, false, false⟩⟩⟩])) (.leaf ([⟨false, ⟨true, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩, ⟨true, ⟨true, false, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, false, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩, ⟨true, ⟨true, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩, ⟨true, ⟨true, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, false, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([])) (.leaf ([]))))) (.node (.node (.node (.leaf ([⟨false, ⟨true, false, false, false⟩, ⟨⟨true, false, true, false⟩, ⟨true, false, true, false⟩⟩⟩, ⟨false, ⟨false, true, false, false⟩, ⟨⟨true, false, false, false⟩, ⟨true, false, false, false⟩⟩⟩, ⟨true, ⟨true, false, false, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, false, false, true⟩⟩⟩, ⟨true, ⟨false, true, false, false⟩, ⟨⟨false, false, true, false⟩, ⟨false, false, true, false⟩⟩⟩])) (.leaf ([⟨false, ⟨true, false, true, true⟩, ⟨⟨true, false, false, true⟩, ⟨false, true, true, true⟩⟩⟩, ⟨true, ⟨true, false, true, true⟩, ⟨⟨true, false, false, true⟩, ⟨false, true, true, true⟩⟩⟩, ⟨true, ⟨true, false, true, true⟩, ⟨⟨false, false, true, true⟩, ⟨false, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨true, true, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, false, false⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨false, false, true, true⟩, ⟨false, true, true, false⟩⟩⟩, ⟨true, ⟨true, false, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, false, false, true⟩⟩⟩])) (.leaf ([⟨false, ⟨false, true, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨false, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, false, false⟩⟩⟩, ⟨true, ⟨false, true, true, false⟩, ⟨⟨true, false, true, true⟩, ⟨false, true, true, false⟩⟩⟩, ⟨true, ⟨true, false, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, false, false, true⟩⟩⟩])) (.leaf ([⟨false, ⟨true, false, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, false, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨true, false, true, false⟩, ⟨⟨true, false, true, false⟩, ⟨true, true, true, true⟩⟩⟩, ⟨false, ⟨false, true, true, false⟩, ⟨⟨true, false, true, false⟩, ⟨true, true, false, true⟩⟩⟩, ⟨false, ⟨false, true, true, true⟩, ⟨⟨true, false, false, false⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, false, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, false, true⟩⟩⟩, ⟨true, ⟨false, true, false, true⟩, ⟨⟨true, false, true, false⟩, ⟨false, true, true, true⟩⟩⟩, ⟨true, ⟨false, true, true, true⟩, ⟨⟨false, false, true, false⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([⟨false, ⟨true, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, false, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([])))) (.node (.node (.leaf ([⟨false, ⟨true, false, true, false⟩, ⟨⟨false, false, false, false⟩, ⟨false, true, false, true⟩⟩⟩, ⟨false, ⟨false, true, true, false⟩, ⟨⟨false, false, true, true⟩, ⟨false, true, false, true⟩⟩⟩, ⟨false, ⟨true, false, false, true⟩, ⟨⟨false, false, false, true⟩, ⟨false, true, false, false⟩⟩⟩, ⟨false, ⟨false, true, false, true⟩, ⟨⟨false, false, false, true⟩, ⟨true, true, false, true⟩⟩⟩, ⟨true, ⟨true, false, true, false⟩, ⟨⟨false, false, false, false⟩, ⟨false, true, true, false⟩⟩⟩, ⟨true, ⟨true, false, false, true⟩, ⟨⟨true, false, false, false⟩, ⟨false, false, false, true⟩⟩⟩, ⟨true, ⟨false, true, false, true⟩, ⟨⟨true, false, false, false⟩, ⟨true, true, false, true⟩⟩⟩])) (.leaf ([⟨false, ⟨true, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, false, false⟩⟩⟩, ⟨true, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, false, true⟩⟩⟩, ⟨true, ⟨true, true, true, true⟩, ⟨⟨false, false, true, true⟩, ⟨false, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨true, false, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨false, true, true, false⟩⟩⟩, ⟨true, ⟨true, false, true, true⟩, ⟨⟨false, false, true, true⟩, ⟨false, true, true, false⟩⟩⟩, ⟨true, ⟨true, false, true, true⟩, ⟨⟨true, false, false, true⟩, ⟨false, false, true, true⟩⟩⟩])) (.leaf ([⟨false, ⟨true, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, false, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨false, true, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, false, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([⟨true, ⟨false, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨true, true, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, false, true, true⟩⟩⟩])) (.leaf ([⟨false, ⟨true, false, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨false, true, true, true⟩⟩⟩, ⟨true, ⟨true, false, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨false, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([])))) (.node (.node (.leaf ([⟨false, ⟨true, false, true, false⟩, ⟨⟨true, false, true, false⟩, ⟨true, false, true, false⟩⟩⟩, ⟨false, ⟨false, true, true, false⟩, ⟨⟨true, false, true, true⟩, ⟨true, false, false, false⟩⟩⟩, ⟨false, ⟨true, false, false, true⟩, ⟨⟨true, false, true, false⟩, ⟨true, false, true, false⟩⟩⟩, ⟨false, ⟨false, true, false, true⟩, ⟨⟨true, false, false, false⟩, ⟨true, true, true, false⟩⟩⟩, ⟨true, ⟨true, false, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, false, false, true⟩⟩⟩, ⟨true, ⟨false, true, true, false⟩, ⟨⟨true, false, true, true⟩, ⟨false, false, true, false⟩⟩⟩, ⟨true, ⟨false, true, false, true⟩, ⟨⟨false, false, true, false⟩, ⟨true, true, true, false⟩⟩⟩])) (.leaf ([⟨false, ⟨true, false, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨false, true, true, false⟩⟩⟩, ⟨true, ⟨true, false, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨false, true, true, false⟩⟩⟩, ⟨true, ⟨true, false, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨false, false, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨true, true, false, false⟩, ⟨⟨true, false, true, true⟩, ⟨true, false, true, true⟩⟩⟩, ⟨true, ⟨true, true, false, false⟩, ⟨⟨true, false, true, true⟩, ⟨true, false, true, true⟩⟩⟩])) (.leaf ([⟨false, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, false⟩⟩⟩, ⟨true, ⟨true, false, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([⟨false, ⟨true, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, false, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨true, false, true, true⟩, ⟨false, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, false, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨true, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, false, false⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨true, false, true, true⟩, ⟨false, true, true, false⟩⟩⟩, ⟨true, ⟨true, false, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, false, false, true⟩⟩⟩])) (.leaf ([⟨false, ⟨true, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, false, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([])))) (.node (.node (.leaf ([⟨false, ⟨false, true, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨false, false, true, true⟩⟩⟩, ⟨true, ⟨false, true, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, false, false⟩⟩⟩, ⟨true, ⟨true, false, false, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, false, false⟩⟩⟩])) (.leaf ([⟨false, ⟨true, true, true, false⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨true, true, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, false, false, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, false, true⟩⟩⟩])) (.leaf ([⟨true, ⟨true, true, true, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨false, true, false, true⟩, ⟨⟨true, false, false, true⟩, ⟨true, false, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, false, true⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([⟨false, ⟨true, true, true, true⟩, ⟨⟨true, false, true, true⟩, ⟨true, true, false, true⟩⟩⟩])) (.leaf ([])) (.leaf ([]))) (.node (.leaf ([⟨false, ⟨true, true, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, false, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨true, false, false, true⟩, ⟨true, true, true, true⟩⟩⟩, ⟨true, ⟨true, true, true, false⟩, ⟨⟨false, false, true, true⟩, ⟨true, true, true, true⟩⟩⟩])) (.leaf ([])) (.leaf ([])) (.leaf ([])))))

/-- Verified 125-state antichain subset DFA transition table for `L_1`. -/
def k1SubTransTree : Tree4 Row4 :=
  .node (.node (.node (.node (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 94, 64, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨47, 16, 48, 49⟩)) (.leaf (⟨0, 120, 80, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨83, 84, 0, 32⟩)) (.leaf (⟨0, 121, 96, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨95, 94, 48, 102⟩)) (.leaf (⟨0, 121, 112, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)))) (.node (.node (.leaf (⟨12, 13, 4, 14⟩)) (.leaf (⟨0, 94, 68, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨57, 58, 59, 20⟩)) (.leaf (⟨0, 84, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨89, 36, 0, 38⟩)) (.leaf (⟨100, 82, 82, 100⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨0, 99, 105, 52⟩)) (.leaf (⟨0, 124, 0, 116⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)))) (.node (.node (.leaf (⟨24, 25, 26, 8⟩)) (.leaf (⟨0, 91, 0, 72⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨24, 31, 68, 69⟩)) (.leaf (⟨0, 123, 0, 88⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨0, 94, 40, 0⟩)) (.leaf (⟨104, 120, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨108, 84, 0, 56⟩)) (.leaf (⟨0, 120, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)))) (.node (.node (.leaf (⟨12, 36, 37, 38⟩)) (.leaf (⟨0, 79, 0, 76⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨77, 78, 28, 0⟩)) (.leaf (⟨0, 92, 0, 91⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨98, 99, 44, 0⟩)) (.leaf (⟨108, 122, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨89, 60, 0, 62⟩)) (.leaf (⟨0, 124, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))))) (.node (.node (.node (.leaf (⟨2, 3, 4, 5⟩)) (.leaf (⟨95, 92, 112, 65⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨50, 51, 17, 52⟩)) (.leaf (⟨0, 121, 0, 81⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨33, 78, 85, 0⟩)) (.leaf (⟨0, 124, 97, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨0, 91, 0, 49⟩)) (.leaf (⟨0, 124, 113, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)))) (.node (.node (.leaf (⟨15, 16, 17, 5⟩)) (.leaf (⟨100, 94, 68, 69⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨21, 60, 61, 62⟩)) (.leaf (⟨0, 121, 85, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨90, 91, 37, 91⟩)) (.leaf (⟨0, 124, 0, 101⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨106, 78, 53, 0⟩)) (.leaf (⟨0, 121, 0, 117⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)))) (.node (.node (.leaf (⟨9, 27, 28, 29⟩)) (.leaf (⟨73, 87, 0, 117⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨70, 25, 71, 72⟩)) (.leaf (⟨89, 79, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨95, 92, 96, 41⟩)) (.leaf (⟨0, 99, 105, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨57, 78, 85, 0⟩)) (.leaf (⟨0, 121, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)))) (.node (.node (.leaf (⟨39, 13, 40, 41⟩)) (.leaf (⟨77, 78, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨0, 79, 80, 29⟩)) (.leaf (⟨0, 124, 93, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨0, 94, 45, 0⟩)) (.leaf (⟨109, 78, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨90, 91, 61, 91⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))))) (.node (.node (.node (.leaf (⟨2, 6, 7, 8⟩)) (.leaf (⟨66, 84, 113, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨18, 27, 53, 54⟩)) (.leaf (⟨0, 82, 82, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨86, 34, 0, 72⟩)) (.leaf (⟨98, 123, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨50, 87, 0, 103⟩)) (.leaf (⟨114, 123, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)))) (.node (.node (.leaf (⟨18, 6, 19, 20⟩)) (.leaf (⟨70, 78, 0, 115⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨63, 22, 64, 65⟩)) (.leaf (⟨86, 78, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨0, 92, 0, 38⟩)) (.leaf (⟨0, 124, 0, 102⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨0, 79, 107, 54⟩)) (.leaf (⟨118, 120, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)))) (.node (.node (.leaf (⟨30, 31, 10, 32⟩)) (.leaf (⟨118, 74, 64, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨73, 74, 26, 75⟩)) (.leaf (⟨90, 91, 90, 91⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨42, 84, 97, 0⟩)) (.leaf (⟨106, 78, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨109, 58, 0, 72⟩)) (.leaf (⟨0, 122, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)))) (.node (.node (.leaf (⟨42, 43, 44, 14⟩)) (.leaf (⟨0, 78, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨30, 78, 0, 81⟩)) (.leaf (⟨0, 94, 82, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨100, 94, 45, 46⟩)) (.leaf (⟨0, 123, 0, 110⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨0, 92, 0, 62⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))))) (.node (.node (.node (.leaf (⟨9, 3, 10, 11⟩)) (.leaf (⟨114, 99, 67, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨55, 31, 19, 56⟩)) (.leaf (⟨83, 122, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨0, 87, 35, 88⟩)) (.leaf (⟨0, 99, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨104, 51, 40, 0⟩)) (.leaf (⟨0, 124, 0, 115⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)))) (.node (.node (.leaf (⟨21, 22, 7, 23⟩)) (.leaf (⟨95, 94, 71, 116⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨66, 43, 67, 23⟩)) (.leaf (⟨0, 87, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨39, 79, 93, 0⟩)) (.leaf (⟨0, 121, 0, 103⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨55, 78, 0, 81⟩)) (.leaf (⟨0, 99, 119, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)))) (.node (.node (.leaf (⟨33, 34, 35, 11⟩)) (.leaf (⟨0, 99, 119, 75⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨0, 27, 0, 76⟩)) (.leaf (⟨0, 91, 0, 91⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨0, 43, 0, 91⟩)) (.leaf (⟨0, 120, 107, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨0, 87, 59, 110⟩)) (.leaf (⟨0, 123, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)))) (.node (.node (.leaf (⟨15, 31, 45, 46⟩)) (.leaf (⟨0, 79, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨0, 31, 82, 0⟩)) (.leaf (⟨95, 121, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨47, 78, 0, 101⟩)) (.leaf (⟨0, 124, 111, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨63, 79, 111, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)))))

/-- Verified quotient map from the 125-state subset DFA to the 32-state minimal DFA of `L_1`. -/
def k1QuotTree : Tree4 ℕ :=
  .node (.node (.node (.node (.leaf (0)) (.leaf (18)) (.leaf (0)) (.leaf (0))) (.node (.leaf (12)) (.leaf (31)) (.leaf (0)) (.leaf (0))) (.node (.leaf (19)) (.leaf (31)) (.leaf (0)) (.leaf (0))) (.node (.leaf (26)) (.leaf (31)) (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (3)) (.leaf (18)) (.leaf (0)) (.leaf (0))) (.node (.leaf (7)) (.leaf (30)) (.leaf (0)) (.leaf (0))) (.node (.leaf (21)) (.leaf (11)) (.leaf (0)) (.leaf (0))) (.node (.leaf (16)) (.leaf (28)) (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (4)) (.leaf (24)) (.leaf (0)) (.leaf (0))) (.node (.leaf (11)) (.leaf (28)) (.leaf (0)) (.leaf (0))) (.node (.leaf (18)) (.leaf (29)) (.leaf (0)) (.leaf (0))) (.node (.leaf (19)) (.leaf (30)) (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (8)) (.leaf (28)) (.leaf (0)) (.leaf (0))) (.node (.leaf (15)) (.leaf (24)) (.leaf (0)) (.leaf (0))) (.node (.leaf (15)) (.leaf (29)) (.leaf (0)) (.leaf (0))) (.node (.leaf (21)) (.leaf (30)) (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (1)) (.leaf (25)) (.leaf (0)) (.leaf (0))) (.node (.leaf (13)) (.leaf (28)) (.leaf (0)) (.leaf (0))) (.node (.leaf (20)) (.leaf (31)) (.leaf (0)) (.leaf (0))) (.node (.leaf (24)) (.leaf (31)) (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (4)) (.leaf (11)) (.leaf (0)) (.leaf (0))) (.node (.leaf (8)) (.leaf (31)) (.leaf (0)) (.leaf (0))) (.node (.leaf (23)) (.leaf (28)) (.leaf (0)) (.leaf (0))) (.node (.leaf (15)) (.leaf (28)) (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (5)) (.leaf (17)) (.leaf (0)) (.leaf (0))) (.node (.leaf (12)) (.leaf (29)) (.leaf (0)) (.leaf (0))) (.node (.leaf (25)) (.leaf (31)) (.leaf (0)) (.leaf (0))) (.node (.leaf (20)) (.leaf (30)) (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (9)) (.leaf (29)) (.leaf (0)) (.leaf (0))) (.node (.leaf (16)) (.leaf (31)) (.leaf (0)) (.leaf (0))) (.node (.leaf (18)) (.leaf (29)) (.leaf (0)) (.leaf (0))) (.node (.leaf (23)) (.leaf (0)) (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (1)) (.leaf (20)) (.leaf (0)) (.leaf (0))) (.node (.leaf (5)) (.leaf (18)) (.leaf (0)) (.leaf (0))) (.node (.leaf (21)) (.leaf (29)) (.leaf (0)) (.leaf (0))) (.node (.leaf (17)) (.leaf (29)) (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (2)) (.leaf (17)) (.leaf (0)) (.leaf (0))) (.node (.leaf (9)) (.leaf (29)) (.leaf (0)) (.leaf (0))) (.node (.leaf (24)) (.leaf (28)) (.leaf (0)) (.leaf (0))) (.node (.leaf (16)) (.leaf (29)) (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (6)) (.leaf (27)) (.leaf (0)) (.leaf (0))) (.node (.leaf (13)) (.leaf (23)) (.leaf (0)) (.leaf (0))) (.node (.leaf (20)) (.leaf (29)) (.leaf (0)) (.leaf (0))) (.node (.leaf (21)) (.leaf (30)) (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (10)) (.leaf (30)) (.leaf (0)) (.leaf (0))) (.node (.leaf (17)) (.leaf (18)) (.leaf (0)) (.leaf (0))) (.node (.leaf (11)) (.leaf (28)) (.leaf (0)) (.leaf (0))) (.node (.leaf (24)) (.leaf (0)) (.leaf (0)) (.leaf (0))))) (.node (.node (.node (.leaf (2)) (.leaf (15)) (.leaf (0)) (.leaf (0))) (.node (.leaf (6)) (.leaf (29)) (.leaf (0)) (.leaf (0))) (.node (.leaf (22)) (.leaf (30)) (.leaf (0)) (.leaf (0))) (.node (.leaf (27)) (.leaf (28)) (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (3)) (.leaf (26)) (.leaf (0)) (.leaf (0))) (.node (.leaf (10)) (.leaf (30)) (.leaf (0)) (.leaf (0))) (.node (.leaf (20)) (.leaf (28)) (.leaf (0)) (.leaf (0))) (.node (.leaf (17)) (.leaf (31)) (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (7)) (.leaf (16)) (.leaf (0)) (.leaf (0))) (.node (.leaf (14)) (.leaf (24)) (.leaf (0)) (.leaf (0))) (.node (.leaf (24)) (.leaf (31)) (.leaf (0)) (.leaf (0))) (.node (.leaf (22)) (.leaf (30)) (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (11)) (.leaf (30)) (.leaf (0)) (.leaf (0))) (.node (.leaf (18)) (.leaf (29)) (.leaf (0)) (.leaf (0))) (.node (.leaf (17)) (.leaf (31)) (.leaf (0)) (.leaf (0))) (.node (.leaf (20)) (.leaf (0)) (.leaf (0)) (.leaf (0)))))

/-- Verified 32-state minimal DFA transition table for `L_1`. -/
def k1MinTransTree : Tree4 Row4 :=
  .node (.node (.node (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 30, 31, 16⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨11, 12, 13, 4⟩)) (.leaf (⟨20, 30, 31, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨8, 21, 23, 24⟩)) (.leaf (⟨0, 24, 0, 24⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨17, 12, 26, 24⟩)) (.leaf (⟨0, 30, 0, 28⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)))) (.node (.node (.leaf (⟨1, 2, 3, 4⟩)) (.leaf (⟨17, 30, 0, 28⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨5, 14, 15, 16⟩)) (.leaf (⟨29, 21, 0, 24⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨20, 9, 18, 25⟩)) (.leaf (⟨29, 24, 31, 25⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨17, 27, 13, 16⟩)) (.leaf (⟨29, 30, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)))) (.node (.node (.leaf (⟨5, 2, 6, 7⟩)) (.leaf (⟨0, 18, 18, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨17, 18, 6, 19⟩)) (.leaf (⟨0, 30, 22, 28⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨20, 24, 15, 10⟩)) (.leaf (⟨29, 18, 26, 28⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨0, 14, 0, 28⟩)) (.leaf (⟨0, 30, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)))) (.node (.node (.leaf (⟨8, 9, 3, 10⟩)) (.leaf (⟨29, 30, 0, 19⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨20, 21, 22, 7⟩)) (.leaf (⟨23, 24, 23, 24⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨11, 18, 18, 11⟩)) (.leaf (⟨29, 27, 18, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))) (.node (.leaf (⟨29, 30, 15, 0⟩)) (.leaf (⟨0, 30, 31, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩)) (.leaf (⟨0, 0, 0, 0⟩))))

/-- Verified strict non-loop DAG height rank on the 32-state minimal DFA (`rank[1] = 6`, `rank[0] = 0`). -/
def k1RankTree : Tree4 ℕ :=
  .node (.node (.node (.leaf (0)) (.leaf (3)) (.leaf (0)) (.leaf (0))) (.node (.leaf (5)) (.leaf (3)) (.leaf (0)) (.leaf (0))) (.node (.leaf (4)) (.leaf (1)) (.leaf (0)) (.leaf (0))) (.node (.leaf (4)) (.leaf (2)) (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (6)) (.leaf (3)) (.leaf (0)) (.leaf (0))) (.node (.leaf (4)) (.leaf (3)) (.leaf (0)) (.leaf (0))) (.node (.leaf (4)) (.leaf (3)) (.leaf (0)) (.leaf (0))) (.node (.leaf (4)) (.leaf (2)) (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (5)) (.leaf (1)) (.leaf (0)) (.leaf (0))) (.node (.leaf (4)) (.leaf (3)) (.leaf (0)) (.leaf (0))) (.node (.leaf (4)) (.leaf (3)) (.leaf (0)) (.leaf (0))) (.node (.leaf (3)) (.leaf (1)) (.leaf (0)) (.leaf (0)))) (.node (.node (.leaf (5)) (.leaf (3)) (.leaf (0)) (.leaf (0))) (.node (.leaf (4)) (.leaf (2)) (.leaf (0)) (.leaf (0))) (.node (.leaf (2)) (.leaf (3)) (.leaf (0)) (.leaf (0))) (.node (.leaf (3)) (.leaf (2)) (.leaf (0)) (.leaf (0))))

def k1SubStates (u : ℕ) : List K1State := k1SubStatesTree.getNat u
def k1SubTrans (u : ℕ) (a : Fin 4) : ℕ := (k1SubTransTree.getNat u).get a
def k1Quot (u : ℕ) : ℕ := k1QuotTree.getNat u
def k1MinTrans (q : ℕ) (a : Fin 4) : ℕ := (k1MinTransTree.getNat q).get a
def k1MinRank (q : ℕ) : ℕ := k1RankTree.getNat q

def k1SubRun (u : ℕ) (W : List (Fin 4)) : ℕ := W.foldl k1SubTrans u
def k1MinRun (q : ℕ) (W : List (Fin 4)) : ℕ := W.foldl k1MinTrans q

private def allRange (n : ℕ) (f : ℕ → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => f k && allRange k f

private def allFin4 (g : Fin 4 → Bool) : Bool :=
  g 0 && g 1 && g 2 && g 3

private lemma allRange_eq_true {n : ℕ} {f : ℕ → Bool} (h : allRange n f = true) :
    ∀ i, i < n → f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    simp only [allRange, Bool.and_eq_true] at h
    by_cases heq : i = k
    · subst heq; exact h.1
    · exact ih h.2 i (by omega)

private lemma allFin4_eq_true {g : Fin 4 → Bool} (h : allFin4 g = true) (a : Fin 4) :
    g a = true := by
  simp only [allFin4, Bool.and_eq_true] at h
  fin_cases a <;> simp [h]

private lemma k1SubStates_start :
    k1SubStates 1 = [⟨false, Mask4.empty, Mask8.empty⟩, ⟨true, Mask4.empty, Mask8.empty⟩] := by
  decide +kernel

private lemma k1Sub_bounds_check :
    allRange 125 (fun u =>
      decide (k1Quot u < 32) &&
      ((k1SubStates u).isEmpty == (u == 0)) &&
      ((k1Quot u == 0) == (u == 0)) &&
      allFin4 fun a =>
        decide (k1SubTrans u a < 125) &&
        (k1Quot (k1SubTrans u a) == k1MinTrans (k1Quot u) a)) = true := by
  decide +kernel

private lemma k1Sub_step_complete_check :
    allRange 125 (fun u =>
      allFin4 fun a =>
        let dst := k1SubStates (k1SubTrans u a)
        (k1SubStates u).all fun s =>
          (k1NextStates s a).all fun s' =>
            dst.any fun t => t.dom s') = true := by
  decide +kernel

private lemma k1Sub_step_sound_check :
    allRange 125 (fun u =>
      allFin4 fun a =>
        let src := k1SubStates u
        (k1SubStates (k1SubTrans u a)).all fun t =>
          src.any fun s => (k1NextStates s a).contains t) = true := by
  decide +kernel

private lemma k1Min_dag_check :
    (k1Quot 1 == 1) &&
    (k1MinRank 1 == 6) &&
    (allFin4 fun a => k1MinTrans 0 a == 0) &&
    allRange 32 (fun q =>
      allFin4 fun a =>
        let q' := k1MinTrans q a
        decide (q' < 32) &&
        ((q' == q) || decide (k1MinRank q' < k1MinRank q))) = true := by
  decide +kernel

private lemma k1SubTrans_lt {u : ℕ} (hu : u < 125) (a : Fin 4) : k1SubTrans u a < 125 := by
  have h := allRange_eq_true k1Sub_bounds_check u hu
  simp only [Bool.and_eq_true] at h
  have ha := allFin4_eq_true h.2 a
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
  exact ha.1

private lemma k1SubStates_nonempty_iff {u : ℕ} (hu : u < 125) :
    (∃ s ∈ k1SubStates u, True) ↔ u ≠ 0 := by
  have h := allRange_eq_true k1Sub_bounds_check u hu
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hemp : (k1SubStates u).isEmpty = (u == 0) := h.1.1.2
  cases hlist : k1SubStates u with
  | nil =>
    simp only [hlist, List.isEmpty_nil] at hemp
    have hu0 : u = 0 := by simpa using hemp.symm
    simp [hu0]
  | cons s rest =>
    simp only [hlist, List.isEmpty_cons] at hemp
    have hune : u ≠ 0 := by
      intro h0; subst h0; simp at hemp
    simp [hune]

private lemma k1SubRun_lt {u : ℕ} (hu : u < 125) (W : List (Fin 4)) : k1SubRun u W < 125 := by
  induction W generalizing u with
  | nil => exact hu
  | cons a w ih => exact ih (k1SubTrans_lt hu a)

/-- Exact language equivalence between the `k = 1` NFA and the 125-state subset DFA. -/
theorem k1SubRun_ne_zero_iff {u : ℕ} (hu : u < 125) (W : List (Fin 4)) :
    (∃ s ∈ k1SubStates u, nfaAcceptsFrom s.toNfa (W.map k1Letter)) ↔ k1SubRun u W ≠ 0 := by
  induction W generalizing u with
  | nil =>
    simp only [List.map_nil, k1SubRun, List.foldl_nil]
    have hiff := k1SubStates_nonempty_iff hu
    constructor
    · rintro ⟨s, hs, _⟩; exact hiff.1 ⟨s, hs, trivial⟩
    · intro hne; obtain ⟨s, hs, _⟩ := hiff.2 hne; exact ⟨s, hs, nfaAcceptsFrom_nil _⟩
  | cons a w ih =>
    simp only [List.map_cons]
    change (∃ s ∈ k1SubStates u, nfaAcceptsFrom s.toNfa (k1Letter a :: w.map k1Letter)) ↔
      k1SubRun (k1SubTrans u a) w ≠ 0
    have hu' : k1SubTrans u a < 125 := k1SubTrans_lt hu a
    rw [← ih hu']
    constructor
    · rintro ⟨s, hs, sFin, t, hstep, hrun⟩
      obtain ⟨s', hs', rfl⟩ := (k1NextStates_iff s a t).2 hstep
      have hcomp := allFin4_eq_true (allRange_eq_true k1Sub_step_complete_check u hu) a
      simp only [List.all_eq_true, List.any_eq_true] at hcomp
      obtain ⟨t', ht', hdom⟩ := hcomp s hs s' hs'
      exact ⟨t', ht', nfaAcceptsFrom_mono_dom (K1State.dom_sound hdom) ⟨sFin, hrun⟩⟩
    · rintro ⟨t', ht', hacc⟩
      have hsnd := allFin4_eq_true (allRange_eq_true k1Sub_step_sound_check u hu) a
      simp only [List.all_eq_true, List.any_eq_true, List.contains_iff_mem] at hsnd
      obtain ⟨s, hs, hs'⟩ := hsnd t' ht'
      have hstep : nfaStep s.toNfa (k1Letter a) t'.toNfa :=
        (k1NextStates_iff s a t'.toNfa).1 ⟨t', hs', rfl⟩
      obtain ⟨sFin, hrun⟩ := hacc
      exact ⟨s, hs, sFin, t'.toNfa, hstep, hrun⟩

private lemma k1Quot_subRun {u : ℕ} (hu : u < 125) (W : List (Fin 4)) :
    k1Quot (k1SubRun u W) = k1MinRun (k1Quot u) W := by
  induction W generalizing u with
  | nil => rfl
  | cons a w ih =>
    change k1Quot (k1SubRun (k1SubTrans u a) w) = k1MinRun (k1MinTrans (k1Quot u) a) w
    have h := allRange_eq_true k1Sub_bounds_check u hu
    simp only [Bool.and_eq_true] at h
    have ha := allFin4_eq_true h.2 a
    simp only [Bool.and_eq_true, beq_iff_eq] at ha
    rw [ih (k1SubTrans_lt hu a), ha.2]

/-- Exact language equivalence between `wordLang 1` (`L_1`) and the 32-state minimal DFA. -/
theorem mem_wordLang_one_iff_k1MinRun (W : List (Fin 4)) :
    W.map k1Letter ∈ wordLang 1 ↔ k1MinRun 1 W ≠ 0 := by
  have hq1 : k1Quot 1 = 1 := by
    have h := k1Min_dag_check
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.1
  have hq0 : k1MinRun 1 W = 0 ↔ k1SubRun 1 W = 0 := by
    rw [← hq1, ← k1Quot_subRun (by omega : 1 < 125) W]
    have hb := allRange_eq_true k1Sub_bounds_check (k1SubRun 1 W) (k1SubRun_lt (by omega) W)
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    have hEq := hb.1.2
    cases h1 : (k1Quot (k1SubRun 1 W) == 0) <;> cases h2 : (k1SubRun 1 W == 0) <;> simp_all
  rw [ne_eq, hq0, ← ne_eq, ← k1SubRun_ne_zero_iff (by omega : 1 < 125) W,
    mem_wordLang_iff_nfaAccepts]
  unfold nfaAccepts nfaStart
  constructor
  · rintro ⟨s, ⟨hC, hF⟩, hacc⟩
    have hs_eq : s = (K1State.mk (s.1 0) Mask4.empty Mask8.empty).toNfa := by
      rcases s with ⟨yz, C, F⟩
      dsimp only at hC hF
      subst hC; subst hF
      refine Prod.ext (by funext i; fin_cases i; rfl) (Prod.ext ?_ ?_)
      · ext c
        simp only [K1State.toNfa, Finset.notMem_empty, Finset.mem_filter, Finset.mem_univ,
          true_and, false_iff]
        cases c.1 0 <;> cases c.2 0 <;> decide
      · ext f
        simp only [K1State.toNfa, Finset.notMem_empty, Finset.mem_filter, Finset.mem_univ,
          true_and, false_iff]
        cases f.1.1 0 <;> cases f.1.2 0 <;> cases f.2 <;> decide
    rw [hs_eq] at hacc
    refine ⟨⟨s.1 0, Mask4.empty, Mask8.empty⟩, ?_, hacc⟩
    rw [k1SubStates_start]
    cases s.1 0 <;> simp
  · rintro ⟨s, hs, hacc⟩
    rw [k1SubStates_start] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    refine ⟨s.toNfa, ?_, hacc⟩
    rcases hs with rfl | rfl <;> constructor
    · ext c
      simp only [K1State.toNfa, Finset.notMem_empty, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_false]
      cases c.1 0 <;> cases c.2 0 <;> decide
    · ext f
      simp only [K1State.toNfa, Finset.notMem_empty, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_false]
      cases f.1.1 0 <;> cases f.1.2 0 <;> cases f.2 <;> decide
    · ext c
      simp only [K1State.toNfa, Finset.notMem_empty, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_false]
      cases c.1 0 <;> cases c.2 0 <;> decide
    · ext f
      simp only [K1State.toNfa, Finset.notMem_empty, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_false]
      cases f.1.1 0 <;> cases f.1.2 0 <;> cases f.2 <;> decide

/-! ## 3. Exhaustive Pure-Kernel DFS Over All Minimal Non-Words of `L_1` -/

/-- The `35` minimal non-words of `L_1` found by the offline census (the exact count is not
separately proved in Lean), each paired with a `Lab2`
decyclizing witness on `Option (Fin W.length)` (`wit[0]` for `none`, `wit[i+1]` for `some i`). -/
def k1Witnesses : List (List (Fin 4) × List Lab2) :=
[
  ([1, 0, 1, 0], [.c0, .c1, .c1, .c2, .c3]),
  ([1, 0, 1, 2], [.c0, .c1, .c1, .c2, .c3]),
  ([1, 0, 2, 3], [.c0, .c1, .c1, .c3, .c2]),
  ([1, 0, 3, 0], [.c0, .c1, .c1, .c2, .c3]),
  ([1, 0, 3, 1, 3], [.c0, .c1, .c1, .c0, .c2, .c2]),
  ([1, 2, 0, 2], [.c0, .c1, .c1, .c3, .c3]),
  ([1, 2, 1, 0], [.c0, .c1, .c1, .c2, .c3]),
  ([1, 2, 1, 3], [.c0, .c1, .c1, .c2, .c3]),
  ([1, 2, 3, 2], [.c0, .c1, .c1, .c3, .c3]),
  ([1, 3, 0, 3], [.c0, .c1, .c1, .c3, .c3]),
  ([1, 3, 1, 2], [.c0, .c1, .c0, .c2, .c3]),
  ([1, 3, 2, 0], [.c0, .c1, .c2, .c1, .c3]),
  ([2, 0, 1, 2], [.c0, .c0, .c1, .c2, .c3]),
  ([2, 0, 2, 1, 0], [.c0, .c0, .c1, .c1, .c2, .c2]),
  ([2, 0, 3, 0], [.c0, .c1, .c0, .c3, .c2]),
  ([2, 0, 3, 2], [.c0, .c1, .c0, .c3, .c3]),
  ([2, 1, 0, 3], [.c0, .c1, .c2, .c2, .c1]),
  ([2, 1, 2, 0], [.c0, .c0, .c1, .c3, .c3]),
  ([2, 1, 2, 3], [.c0, .c1, .c2, .c2, .c3]),
  ([2, 1, 3, 0, 2], [.c0, .c1, .c2, .c1, .c3, .c2]),
  ([2, 3, 0, 3], [.c0, .c1, .c1, .c3, .c3]),
  ([2, 3, 1, 0], [.c0, .c1, .c1, .c2, .c3]),
  ([2, 3, 1, 2], [.c0, .c1, .c1, .c2, .c2]),
  ([2, 3, 2, 3], [.c0, .c1, .c1, .c2, .c3]),
  ([3, 0, 1, 0], [.c0, .c1, .c1, .c2, .c3]),
  ([3, 0, 1, 3], [.c0, .c1, .c1, .c2, .c2]),
  ([3, 0, 2, 0], [.c0, .c1, .c1, .c2, .c3]),
  ([3, 0, 2, 3], [.c0, .c1, .c1, .c2, .c2]),
  ([3, 1, 0, 2], [.c0, .c1, .c2, .c3, .c2]),
  ([3, 1, 2, 0, 3], [.c0, .c1, .c2, .c2, .c3, .c3]),
  ([3, 1, 3, 0], [.c0, .c1, .c1, .c2, .c3]),
  ([3, 1, 3, 2], [.c0, .c0, .c1, .c3, .c3]),
  ([3, 2, 0, 2], [.c0, .c1, .c0, .c3, .c2]),
  ([3, 2, 1, 3], [.c0, .c0, .c1, .c2, .c3]),
  ([3, 2, 3, 0], [.c0, .c1, .c2, .c2, .c3])
]

private def k1WordEdgeBool (W : List (Fin 4)) (u v : ℕ) : Bool :=
  match u, v with
  | 0, 0 => false
  | 0, j + 1 =>
    match W[j]? with
    | some a => decide (a.val % 2 = 1)
    | none => false
  | i + 1, 0 =>
    match W[i]? with
    | some a => decide (a.val % 2 = 0)
    | none => false
  | i + 1, j + 1 =>
    match W[i]?, W[j]? with
    | some ai, some aj =>
      let dot := decide (ai.val ≥ 2) && decide (aj.val ≥ 2)
      if i < j then !dot else if j < i then dot else false
    | _, _ => false

private def k1FlipWordEdge (W : List (Fin 4)) (wit : List Lab2) (u v : ℕ) : Bool :=
  let lu := wit.getD u .c0
  let lv := wit.getD v .c0
  if lu.dot lv then k1WordEdgeBool W v u else k1WordEdgeBool W u v

private def k1WitValid (W : List (Fin 4)) (wit : List Lab2) : Bool :=
  let n := W.length + 1
  (wit.length == n) &&
  allRange n (fun u =>
    allRange n (fun v =>
      allRange n (fun w =>
        !(k1FlipWordEdge W wit u v && k1FlipWordEdge W wit v w && k1FlipWordEdge W wit w u))))

private def k1WordHasValidWit (W : List (Fin 4)) : Bool :=
  decide (W.length ≤ 5) &&
  k1Witnesses.any fun entry => (entry.1 == W) && k1WitValid W entry.2

private def k1CheckMinWordsDFS (fuel : ℕ) (q : ℕ) (D : List ℕ) (revWord : List (Fin 4)) : Bool :=
  if q == 0 then
    k1WordHasValidWit revWord.reverse
  else match fuel with
  | 0 => false
  | fuel' + 1 =>
    allFin4 fun a =>
      let q' := k1MinTrans q a
      if q' == q then true
      else
        let D' := q :: D.map (fun d => k1MinTrans d a)
        if D'.contains 0 then true
        else k1CheckMinWordsDFS fuel' q' D' (a :: revWord)

private lemma k1CheckMinWordsDFS_valid : k1CheckMinWordsDFS 6 1 [] [] = true := by
  decide +kernel

private lemma k1MinRun_zero (W : List (Fin 4)) : k1MinRun 0 W = 0 := by
  have hz : ∀ a : Fin 4, k1MinTrans 0 a = 0 := by
    have h := k1Min_dag_check
    simp only [Bool.and_eq_true] at h
    intro a
    simpa using allFin4_eq_true h.1.2 a
  induction W with
  | nil => rfl
  | cons a w ih =>
    simp only [k1MinRun, List.foldl_cons, hz a]
    exact ih

private lemma k1MinRun_append (q : ℕ) (u v : List (Fin 4)) :
    k1MinRun q (u ++ v) = k1MinRun (k1MinRun q u) v :=
  List.foldl_append

private lemma k1MinTrans_lt {q : ℕ} (hq : q < 32) (a : Fin 4) : k1MinTrans q a < 32 := by
  have h := k1Min_dag_check
  simp only [Bool.and_eq_true] at h
  have hqa := allFin4_eq_true (allRange_eq_true h.2 q hq) a
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hqa
  exact hqa.1

private lemma k1MinRank_lt {q : ℕ} (hq : q < 32) (a : Fin 4) (hne : k1MinTrans q a ≠ q) :
    k1MinRank (k1MinTrans q a) < k1MinRank q := by
  have h := k1Min_dag_check
  simp only [Bool.and_eq_true] at h
  have hqa := allFin4_eq_true (allRange_eq_true h.2 q hq) a
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hqa
  rcases hqa.2 with heq | hlt
  · exact absurd heq hne
  · exact hlt

private lemma k1CheckMinWordsDFS_sound (suffix : List (Fin 4)) :
    ∀ (fuel q : ℕ) (D : List ℕ) (revWord : List (Fin 4)),
      q < 32 →
      k1MinRank q ≤ fuel →
      k1CheckMinWordsDFS fuel q D revWord = true →
      k1MinRun q suffix = 0 →
      (∀ d ∈ D, k1MinRun d suffix ≠ 0) →
      (∀ i : Fin suffix.length, k1MinRun q (suffix.eraseIdx i.val) ≠ 0) →
      k1WordHasValidWit (revWord.reverse ++ suffix) = true := by
  induction suffix with
  | nil =>
    intro fuel q D revWord _ _ hchk hrun _ _
    simp only [k1MinRun, List.foldl_nil] at hrun
    subst hrun
    cases fuel <;> simp [k1CheckMinWordsDFS] at hchk <;> simpa using hchk
  | cons a rest ih =>
    intro fuel q D revWord hq hrank hchk hrun hD hdel
    have hq_ne0 : q ≠ 0 := by
      intro hq0
      subst hq0
      have h0 := hdel ⟨0, by simp⟩
      simp only [List.eraseIdx_zero, List.tail_cons, k1MinRun_zero] at h0
      exact h0 rfl
    set q' := k1MinTrans q a
    have hq'_ne : q' ≠ q := by
      intro heq
      have h0 := hdel ⟨0, by simp⟩
      simp only [List.eraseIdx_zero, List.tail_cons] at h0
      simp only [k1MinRun, List.foldl_cons] at hrun
      change k1MinRun q' rest = 0 at hrun
      rw [heq] at hrun
      exact h0 hrun
    have hrank' : k1MinRank q' < k1MinRank q := k1MinRank_lt hq a hq'_ne
    have hfuel_pos : 0 < fuel := by omega
    obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    have hq0b : (q == 0) = false := beq_false_of_ne hq_ne0
    simp only [k1CheckMinWordsDFS, hq0b, Bool.false_eq_true, ↓reduceIte] at hchk
    have ha_chk := allFin4_eq_true hchk a
    have hq'b : (q' == q) = false := beq_false_of_ne hq'_ne
    change (if q' == q then true else
      let D' := q :: D.map (fun d => k1MinTrans d a)
      if D'.contains 0 then true else k1CheckMinWordsDFS fuel' q' D' (a :: revWord)) = true at ha_chk
    simp only [hq'b, Bool.false_eq_true, ↓reduceIte] at ha_chk
    set D' := q :: D.map (fun d => k1MinTrans d a)
    have hD'_ok : ∀ d' ∈ D', k1MinRun d' rest ≠ 0 := by
      intro d' hd'
      simp only [D', List.mem_cons, List.mem_map] at hd'
      rcases hd' with rfl | ⟨d, hd, rfl⟩
      · have h0 := hdel ⟨0, by simp⟩
        simpa [List.eraseIdx_zero] using h0
      · have hd_run := hD d hd
        simpa [k1MinRun, List.foldl_cons] using hd_run
    have h0_not_D' : D'.contains 0 = false := by
      cases hc : D'.contains 0
      · rfl
      · exfalso
        have hmem0 : 0 ∈ D' := List.contains_iff_mem.1 hc
        exact hD'_ok 0 hmem0 (k1MinRun_zero rest)
    simp only [h0_not_D', Bool.false_eq_true, ↓reduceIte] at ha_chk
    have hdel' : ∀ i : Fin rest.length, k1MinRun q' (rest.eraseIdx i.val) ≠ 0 := by
      intro i
      have hi := hdel ⟨i.val + 1, by simp⟩
      simpa [k1MinRun, List.foldl_cons, List.eraseIdx_cons_succ] using hi
    have hrun' : k1MinRun q' rest = 0 := by
      simpa [k1MinRun, List.foldl_cons] using hrun
    have hres := ih fuel' q' D' (a :: revWord) (k1MinTrans_lt hq a) (by omega) ha_chk hrun' hD'_ok hdel'
    simpa [List.reverse_cons, List.append_assoc] using hres

private lemma k1WitValid_sound (W : List (Fin 4)) (wit : List Lab2)
    (hval : k1WitValid W wit = true) :
    HasInvLe (wordTournament (W.map k1Letter)) 2 := by
  rw [hasInvLe_iff_labels_no3Cycle]
  let enc : Option (Fin (W.map k1Letter).length) → ℕ
    | none => 0
    | some i => i.val + 1
  let y : Option (Fin (W.map k1Letter).length) → Vec 2 := fun v => (wit.getD (enc v) .c0).toVec
  refine ⟨y, ?_⟩
  simp only [k1WitValid, Bool.and_eq_true, beq_iff_eq] at hval
  have hno3 := hval.2
  have hedge : ∀ u v : Option (Fin (W.map k1Letter).length),
      (wordTournament (W.map k1Letter)).edge u v ↔ k1WordEdgeBool W (enc u) (enc v) = true := by
    intro u v
    cases u with
    | none =>
      cases v with
      | none => simp [wordTournament, k1WordEdgeBool, enc]
      | some j =>
        have hj : j.val < W.length := by simpa using j.isLt
        simp only [wordTournament, k1WordEdgeBool, enc, List.getElem_map, List.getElem?_eq_getElem hj]
        generalize ha : W[j.val] = a
        fin_cases a <;> decide
    | some i =>
      cases v with
      | none =>
        have hi : i.val < W.length := by simpa using i.isLt
        simp only [wordTournament, k1WordEdgeBool, enc, List.getElem_map, List.getElem?_eq_getElem hi]
        generalize ha : W[i.val] = a
        fin_cases a <;> decide
      | some j =>
        have hi : i.val < W.length := by simpa using i.isLt
        have hj : j.val < W.length := by simpa using j.isLt
        simp only [wordTournament, k1WordEdgeBool, enc, List.getElem_map,
          List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
        have hdot : gf2Dot (k1Letter W[i.val]).1 (k1Letter W[j.val]).1 =
            (decide (W[i.val].val ≥ 2) && decide (W[j.val].val ≥ 2)) := by
          generalize ha : W[i.val] = a
          generalize hb : W[j.val] = b
          fin_cases a <;> fin_cases b <;> decide
        rw [hdot]
        by_cases hij : i < j
        · have hijv : i.val < j.val := hij
          simp only [hij, hijv, ↓reduceIte, Bool.not_eq_true']
        · by_cases hji : j < i
          · have hjiv : j.val < i.val := hji
            have hnot : ¬ i.val < j.val := not_lt.2 (le_of_lt hjiv)
            simp [hij, hji, hnot, hjiv]
          · have h1 : ¬ i.val < j.val := hij
            have h2 : ¬ j.val < i.val := hji
            simp [hij, hji, h1, h2]
  have hflip : ∀ u v : Option (Fin (W.map k1Letter).length),
      (invertByLabels (wordTournament (W.map k1Letter)) y).edge u v ↔
        k1FlipWordEdge W wit (enc u) (enc v) = true := by
    intro u v
    simp only [invertByLabels, y, ← Lab2.dot_eq_gf2Dot, k1FlipWordEdge]
    cases (wit.getD (enc u) .c0).dot (wit.getD (enc v) .c0) <;> simp [hedge]
  have henc_lt : ∀ u : Option (Fin (W.map k1Letter).length), enc u < W.length + 1 := by
    intro u
    cases u with
    | none => simp [enc]
    | some i =>
      have hi : i.val < W.length := by simpa using i.isLt
      simp [enc, hi]
  intro u v w ⟨h1, h2, h3⟩
  rw [hflip] at h1 h2 h3
  have hchk := allRange_eq_true (allRange_eq_true (allRange_eq_true hno3 (enc u) (henc_lt u))
    (enc v) (henc_lt v)) (enc w) (henc_lt w)
  simp [h1, h2, h3] at hchk

/-! ## 4. Main Unconditional `L_1` Theorems (`m_2 = 6` and `inv ≤ 3` Conjecture 11) -/

private lemma list_map_eraseIdx {α β : Type*} (l : List α) (f : α → β) (i : ℕ) :
    (l.eraseIdx i).map f = (l.map f).eraseIdx i := by
  induction l generalizing i with
  | nil => rfl
  | cons a t ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.eraseIdx_cons_succ, List.map_cons, ih]

/-- **Unconditional Pure-Kernel `L_1` Census Theorem:**
Every minimal non-word `W` of `wordLang 1` has length at most `5` and `HasInvLe (wordTournament W) 2`. -/
theorem minNonWord_wordLang_one_props (W : List (Letter 1))
    (hmin : IsMinNonWord (wordLang 1) W) :
    W.length ≤ 5 ∧ HasInvLe (wordTournament W) 2 := by
  let Wc : List (Fin 4) := W.map k1CodeOfLetter
  have hmap : Wc.map k1Letter = W := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id W]
    apply List.map_congr_left
    intro a _
    exact k1Letter_k1CodeOfLetter a
  have hlen : Wc.length = W.length := List.length_map _
  have hrun0 : k1MinRun 1 Wc = 0 := by
    by_contra hne
    have hmem := (mem_wordLang_one_iff_k1MinRun Wc).2 hne
    rw [hmap] at hmem
    exact hmin.1 hmem
  have hdel : ∀ i : Fin Wc.length, k1MinRun 1 (Wc.eraseIdx i.val) ≠ 0 := by
    intro i
    rw [← mem_wordLang_one_iff_k1MinRun, list_map_eraseIdx, hmap]
    exact hmin.2 ⟨i.val, hlen ▸ i.isLt⟩
  have hrank1 : k1MinRank 1 = 6 := by
    have h := k1Min_dag_check
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.2
  have hvalid := k1CheckMinWordsDFS_sound Wc 6 1 [] [] (by omega) (by rw [hrank1])
    k1CheckMinWordsDFS_valid hrun0 (fun _ h => nomatch h) hdel
  dsimp only [List.reverse_nil, List.nil_append] at hvalid
  simp only [k1WordHasValidWit, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, beq_iff_eq] at hvalid
  rcases hvalid with ⟨hlen5, entry, _, _, hwit⟩
  refine ⟨hlen ▸ hlen5, ?_⟩
  rw [← hmap]
  exact k1WitValid_sound Wc entry.2 hwit

/-- Unconditional pure-kernel theorem: every bound of `I_1` has at most `6` vertices and
inversion number `2` (`IsInvCritical 2`). -/
theorem bound_one_card_le_and_invNum {V : Type*} [Fintype V] (T : Tournament V)
    (hB : IsBound 1 T) :
    Fintype.card V ≤ 6 ∧ invNum T = 2 ∧ IsInvCritical 2 T := by
  obtain ⟨W, hlen, hmin, ⟨φ⟩⟩ := (isBound_iff_exists_minNonWord 1 T).1 hB
  obtain ⟨hWlen, hW2⟩ := minNonWord_wordLang_one_props W hmin
  have hT2 : HasInvLe T 2 := (HasInvLe.iso φ).2 hW2
  have hinv : invNum T = 2 := by
    rw [invNum_eq_iff]
    exact ⟨hT2, Or.inr hB.1⟩
  exact ⟨by omega, hinv, hB.isInvCritical_of_invNum_eq hinv⟩

/-- Unconditional exact value of Pouzet–Si Kaddour–Thatte Question 3.4 at `k = 1`: `maxBoundOrder 1 = 6`. -/
theorem maxBoundOrder_one : maxBoundOrder 1 = 6 := by
  apply le_antisymm
  · rw [maxBoundOrder_le_iff]
    intro n T hB
    have h := (bound_one_card_le_and_invNum T hB).1
    simpa using h
  · have h := card_le_maxBoundOrder 1 (dijoinC3 2) (isBound_dijoinC3_succ 1)
    simpa using h

/-- Unconditional exact value `m_2 = 6` (`maxInvCriticalOrder 2 = 6`). -/
theorem maxInvCriticalOrder_two : maxInvCriticalOrder 2 = 6 := by
  rw [maxInvCriticalOrder_eq_iff (by omega)]
  refine ⟨⟨dijoinC3 2, isInvCritical_dijoinC3 (by omega)⟩, ?_⟩
  intro n T hC
  have h := (bound_one_card_le_and_invNum T (by simpa using hC.isBound (by omega))).1
  simpa using h

/-- Unconditional sharp BBBP subtournament criterion for `inv(T) ≤ 1`: `6` is exact. -/
theorem hasInvLe_one_iff_subtournaments_le_six {V : Type*} [Fintype V] (T : Tournament V) :
    HasInvLe T 1 ↔ ∀ S : Finset V, S.card ≤ 6 → HasInvLe (T.induceFinset S) 1 := by
  constructor
  · intro h S _
    exact h.induceFinset S
  · intro hall
    by_contra hnot
    obtain ⟨S, hB⟩ := exists_bound_subtournament 1 T hnot
    have hcard : S.card ≤ 6 := by
      have h := (bound_one_card_le_and_invNum (T.induceFinset S) hB).1
      simpa [Fintype.card_coe] using h
    exact hB.1 (hall S hcard)

/-- Unconditional pure-kernel proof of Alon et al. Conjecture 11 for all tournaments with `inv(T) ≤ 3`. -/
theorem conj11_inv_le_three {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (T : Tournament V) (hinv : invNum T ≤ 3) :
    ∃ v : V, invNum T ≤ invNum (T.delete v) + 1 := by
  by_contra hno
  push Not at hno
  have hge2 : 2 ≤ invNum T := by
    obtain ⟨v⟩ := ‹Nonempty V›
    have hv := hno v
    omega
  have hcase : invNum T = 2 ∨ invNum T = 3 := by omega
  rcases hcase with h2 | h3
  · have hB0 : IsBound 0 T := by
      refine ⟨by rw [← lt_invNum_iff, h2]; omega, fun v => ?_⟩
      have hv := hno v
      rw [← invNum_le_iff]
      omega
    have h1 := (bound_zero_card_and_iso T hB0).2.1
    omega
  · have hB1 : IsBound 1 T := by
      refine ⟨by rw [← lt_invNum_iff, h3]; omega, fun v => ?_⟩
      have hv := hno v
      rw [← invNum_le_iff]
      omega
    have h2 := (bound_one_card_le_and_invNum T hB1).2.1
    omega

end InversionCriticalM3
