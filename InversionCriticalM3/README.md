# `InversionCriticalM3`: Exact `m_3 = 10` (Conditional on External `L_2` DFA Census, `2 ≤ n ≤ 9`), Explicit All-`k` `m_k` Upper Bound, Infinite Join Lower Bound `5(k - 1) ≤ m_k`, and Non-Overfull `T13` (`3k + 1 ≤ m_k`)

**Author:** Tyler B. Hughes

Pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization of the inversion-critical tournament results (`m_3 = 10`, all-`k` bounds on `m_k`, and the decycling-matrix join lower bound), addressing Question 4 of Alon–Powierski–Savery–Scott–Wilmer (*SIAM J. Discrete Math.* 38 (2024), arXiv:2212.11969), Problem 1.14 of Bang-Jensen–da Silva–Havet (*DMTCS* 23:2 (2022) #8, arXiv:2105.04137), Question 3.4 of Pouzet–Si Kaddour–Thatte (*DMTCS* 23:2 (2022) #5, arXiv:2105.00206), and Behague–Gaudart-Wifling (arXiv:2509.10232).

## Main Results Formalized

1. **Foundational Tournament & Inversion-Number Theory (`Basic.lean`, `46` declarations, 100% Unconditional):**
   - Tournaments (`Tournament V`), isomorphism (`Iso`), injective pullback (`comap`), induced subtournament (`induce`, `induceFinset`), and vertex deletion (`delete`).
   - Exact GF(2) label characterization of subset inversion (`invertMany_edge_iff_invertByLabels`, `hasInvLe_iff_labels`, `hasInvLe_iff_labels_no3Cycle`).
   - Acyclicity / transitivity / no-3-cycle / linear-ordering equivalences (`isAcyclic_iff_isTransitive`, `isTransitive_iff_hasNo3Cycle`, `isTransitive_iff_hasLinearOrder`).
   - Unconditional `+2` one-vertex addition bound (`hasInvLe_delete_add_two`), canonical `invNum T`, `IsBound k T`, `IsInvCritical k T`, and the unconditional bound sandwich `k + 1 ≤ invNum T ≤ k + 2` (`IsBound.invNum_ge`, `IsBound.invNum_le`).

2. **Word Encoding, `(P2)+(P3)` Characterization, and NFA `N_k` (`WordEncoding.lean`, `17` declarations, 100% Unconditional):**
   - Alphabet `Letter k := Vec k × Bool` (`2^(k+1)` letters), word tournaments `wordTournament W`, one-letter deletion isomorphism `delete_some_iso_eraseIdx`, and encoding completeness `exists_word_iso_of_hasInvLe_delete`.
   - Deletion-closed language `wordLang k` (`L_k`) and exact correspondence between bounds of `I_k` and minimal non-words of `L_k` (`isBound_wordTournament_iff_isMinNonWord`, `isBound_iff_exists_minNonWord`).
   - Exact `(P2)+(P3)` pattern equivalence (`mem_wordLang_iff_p2_p3`), finite-state NFA `N_k` on `2 ^ (k + 3 * 4 ^ k)` states (`card_nfaState`), exact soundness/completeness (`mem_wordLang_iff_nfaAccepts`), and antichain-domination monotonicity (`nfaAcceptsFrom_mono_dom`).

3. **Unconditional All-`k` Explicit Upper Bound (`UpperBound.lean`, `13` declarations, 100% Unconditional):**
   - General residual / up-set strict chain theorem (`minNonWord_length_le_card_states`): for any deletion-closed all-accepting NFA, every minimal non-word has length at most `|Q|`.
   - **Theorem B (`bound_order_le`, `invCritical_order_le`):** Every bound of `I_k` has at most `2 ^ (k + 3 * 4 ^ k) + 1` vertices; every `k`-inversion-critical tournament (`k ≥ 1`) has at most `2 ^ (k - 1 + 3 * 4 ^ (k - 1)) + 1` vertices.
   - Concrete values: `m_1 ≤ 9`, `m_2 ≤ 8193`, `m_3 ≤ 2 ^ 50 + 1`, and `m_4 ≤ 2 ^ 195 + 1`.
   - Explicit subtournament decidability for all `k` (`hasInvLe_iff_subtournaments_le`).

4. **Dijoin Lower Bound `3 * k ≤ m_k` & Unconditional All-`k` Sandwich (`DijoinLowerBound.lean`, `24` declarations, 100% Unconditional):**
   - `k`-fold dijoin `dijoinC3 k` (`[C_3]_k`) and full formalization of Pouzet–Si Kaddour–Thatte (DMTCS 2022) Theorem 3.7 (`le_of_hasInvLe_dijoinC3`, `invNum_dijoinC3`: `invNum (dijoinC3 k) = k`).
   - `k`-inversion-criticality of `[C_3]_k` (`invNum_dijoinC3_delete`, `isInvCritical_dijoinC3`, `isBound_dijoinC3_succ`).
   - Canonical `maxInvCriticalOrder k` (`m_k`) and `maxBoundOrder k` (Pouzet–Si Kaddour–Thatte Question 3.4), with the unconditional all-`k` sandwich `3 * k ≤ maxInvCriticalOrder k ≤ 2 ^ (k - 1 + 3 * 4 ^ (k - 1)) + 1` (`maxInvCriticalOrder_sandwich`), `maxBoundOrder_sandwich`, and concrete bracket `12 ≤ maxInvCriticalOrder 4 ≤ 2 ^ 195 + 1` (`maxInvCriticalOrder_four_sandwich`, sharpened to `13 ≤ maxInvCriticalOrder 4 ≤ 2 ^ 195 + 1` in `T13Critical.lean`).

5. **Small Cases (`k = 0`, BBBP's `V5`) & Unconditional Pure-Kernel `T10` Verification (`SmallCasesAndT10.lean`, `46` declarations, 100% Unconditional):**
   - `k = 0` (`IC_1 = {C_3}`, `m_1 = 3`), BBBP's `V5` (explicitly `V5`, not `T5`), and full unconditional verification of `T10` (`invNum T10 = 3`, `invNum (T10.delete d) = 2`, `10 ≤ m_3`, and all 4 structural invariants: sorted scores `[1, 2, 3, 3, 4, 5, 6, 6, 7, 8]`, `|Aut(T10)| = 1`, primality, and `fas(T10) = 6`).

6. **Unconditional Pure-Kernel `L_1` Automaton Certification (`K1Automaton.lean`, `9` declarations, 100% Unconditional):**
   - Pure-kernel verification of the shipped `125`-state antichain subset DFA and `32`-state quotient DFA of `L_1` (exact language equivalence) and an exhaustive DFS over every minimal non-word of `L_1` (the kernel proves language equivalence of both DFAs with `L_1`, the rank descent, and the exhaustive DFS bounds on every minimal non-word; minimality of the 32-state DFA and the exact count of `35` minimal non-words are computational facts of the shipped tables, checked offline and not separately proved in Lean), proving `maxBoundOrder 1 = 6`, `maxInvCriticalOrder 2 = 6` (`m_2 = 6`), sharp BBBP `≤ 6` criterion, and Conjecture 11 for all tournaments with `inv(T) ≤ 3`.

7. **Unconditional Conjecture 11 Equivalences, Aubian et al. `f_T`, & Parameterized `L_2` Bridge (`ExactM3Bridge.lean`, `23` declarations: `12` Unconditional + `11` Parameterized):**
   - Unconditional (`12` declarations): sharpness witness `subtournaments_le_nine_insufficient`, bounded/global Conjecture 11 equivalences, and Aubian et al.'s `aubianP`/`aubianFT` bounds.
   - Parameterized by `hC : FiniteAutomatonCensusHyp` (`11` declarations, ONLY `L_2`): `m_3 = 10`, `maxBoundOrder 2 = 10`, sharp `≤ 10` criterion, `aubianFT 2 k_2 = k_2 + 20`, and `inv ≤ 4` Conjecture 11.

8. **GF(2) Decycling Matrices, `tmr(T)`, Property Z, Lempel's Theorem, Algebraic `StarProp`, Projection Lemma 1, & Join Lemma 2 (`DecyclingMatrix.lean`, `66` declarations, 100% Unconditional):**
   - Tournament converse (`Tournament.converse`), join (`join T₁ T₂`), iterated join (`joinPow T j`), and overfullness (`IsOverfull T := invNum (join C3 T) = invNum T`).
   - GF(2) decycling matrices (`invertByMatrix`, `IsDecyclingMatrix`), tournament minimum rank (`HasTmrLe`, `tmr`), `PropertyZ`, `IsBadDecyclingMatrix`, and `StarProp` (exact definition of certificate `(*)`).
   - Exact `1×1` and `2×2` Schur-complement rank congruence over `ZMod 2` (`rank_eq_rank_schur1_add_one`, `rank_eq_rank_schur2_add_two`), alternating rank parity (`even_rank_of_isSymm_zero_diag`), Behague–Gaudart-Wifling Lemma 3.1 (`exists_nonsingular_two_by_two_of_two_le_rank`), and Lempel's factorization theorem (`exists_gram_of_isSymm_nonzero_diag`, `exists_gram_succ_of_isSymm`).
   - Sandwich `tmr T ≤ invNum T ≤ tmr T + 1`, `propertyZ_imp_tmr_add_one_le_invNum` (`PropertyZ T → 1 ≤ tmr T → tmr T + 1 ≤ invNum T`), and `two_mul_add_two_le_tmr_of_not_hasInvLe_odd` (`¬ HasInvLe T (2 * r + 1) → 2 * r + 2 ≤ tmr T`).
   - **Zero-computation algebraic characterization of `StarProp` (`hasInvLe_two_of_isBadDecyclingMatrix`, `starProp_of_not_hasInvLe_two`):** every bad decycling matrix factors as a 2-column GF(2) Gram matrix (`HasInvLe O 2`), so every tournament `O` with `¬ HasInvLe O 2` satisfies `StarProp O` unconditionally with zero search.
   - Behague–Gaudart-Wifling Projection Lemma 1 (`decyclingMatrix_schur2_join`), `1×1` Schur projection (`decyclingMatrix_schur1_join`), symmetric rank-extension zero-diagonal lemma (`zero_diag_of_submatrix_rank_eq`), and Join Lemma 2 (`lemma2_join`, `lemma2_join_of_not_hasInvLe_two`).

9. **Infinite Join Family `[T10]_j` & `5(k - 1) ≤ m_k` for Odd `k ≥ 3` (`R22JoinLowerBound.lean`, `25` declarations, 100% Unconditional):**
   - `T10` hyperbolic-plane rank-2 alternating decycling matrix (`t10HypMat`), `tmr T10 = 2`, `PropertyZ T10`, `StarProp T10`, `tmr (T10.delete v) = 2`, and `IsOverfull T10` (`inv(C_3 → T10) = 3`), together with sharpness controls `¬ StarProp C3` and `¬ StarProp V5`.
   - General iterated-join theorem (`joinPow_tmr_propertyZ_invNum`, `hasInvLe_joinPow_delete_of_tmr_two`, `two_mul_le_tmr_joinPow_delete`) holding for any 3-critical factor `O` with `tmr O = 2` whose one-vertex deletions all have `inv = 2` (the criticality conclusion `isCritical_dijoinPow_of_tmr_two` needs this deletion hypothesis), including `T10`. The companion paper reports an external enumeration of 292 other overfull 3-critical classes; that enumeration is not shipped or checked here, and the theorem applies to each such class that has `tmr = 2` and all one-vertex deletions of `inv = 2`.
   - **Iterated-Join Theorem:** for all `j ≥ 1`, `tmr (joinPow T10 j) = 2 * j`, `PropertyZ (joinPow T10 j)`, `invNum (joinPow T10 j) = 2 * j + 1`, `∀ v, invNum ((joinPow T10 j).delete v) = 2 * j`, `IsInvCritical (2 * j + 1) (joinPow T10 j)`, `IsBound (2 * j) (joinPow T10 j)`, **`five_mul_sub_one_le_maxInvCriticalOrder_odd`** (`5 * (k - 1) ≤ maxInvCriticalOrder k` for all odd `k ≥ 3`), `five_mul_le_maxBoundOrder_even`, and concrete corollaries `20 ≤ maxInvCriticalOrder 5` and `30 ≤ maxInvCriticalOrder 7`.

10. **Non-Overfull 13-Vertex 4-Critical `T13` & `3k + 1 ≤ m_k` for All `k ≥ 4` (`T13Critical.lean`, `32` declarations, 100% Unconditional):**
    - Exact `T13 : Tournament (Fin 13)` matching the archived `crit13.txt` line 1 witness (`T13_hex_masks`) and containing `T10` on `0..9` (`T13_sub_T10_iso`).
    - Explicit 4-labelling witness (`hasInvLe_T13_four`), 100% unconditional pure-kernel proof of `not_hasInvLe_T13_three` via `S_3`-canonicalized `Cert13_3` branch-and-bound trees checked by `decide +kernel`, giving `invNum T13 = 4` and `tmr T13 = 4`.
    - Exact deletion characterization `∀ d : Fin 13, invNum (T13.delete d) = 3` (13 explicit `Lab3` witnesses; `¬ HasInvLe · 2` via `T10` for `d ∈ {10, 11, 12}` and 3 compact `Cert13_2` trees for `d ∈ {0..9}`), yielding `IsInvCritical 4 T13`, `IsBound 3 T13`, **`13 ≤ maxInvCriticalOrder 4`**, `13 ≤ maxBoundOrder 3`, and `13 ≤ maxInvCriticalOrder 4 ∧ maxInvCriticalOrder 4 ≤ 2 ^ 195 + 1`.
    - Non-overfullness witness: `invNum (join C3 T13) = 5` (`invNum_join_C3_T13`), `not_isOverfull_T13`, and `refute_R22_2_2`.
    - All-`k ≥ 4` lower bound via `[T13, C_3, ..., C_3]` = `join T13 (dijoinC3 (k - 4))`: `invNum_join_T13_dijoinC3`, `isInvCritical_join_T13_dijoinC3`, **`three_mul_add_one_le_maxInvCriticalOrder`** (`3 * k + 1 ≤ maxInvCriticalOrder k` for every `k ≥ 4`), and `three_mul_add_four_le_maxBoundOrder`.

## File Layout

- `lean/InversionCriticalM3.lean` — Root library importing all ten modules.
- `lean/InversionCriticalM3/Basic.lean` — Tournaments, GF(2) inversion labels, acyclicity equivalences, `+2` bound, `invNum`, `IsBound`, `IsInvCritical` (`46` declarations).
- `lean/InversionCriticalM3/WordEncoding.lean` — Word encoding `T(W)`, `wordLang k`, `(P2)+(P3)`, and `2^(k + 3 * 4^k)`-state NFA `N_k` (`17` declarations).
- `lean/InversionCriticalM3/UpperBound.lean` — General residual / up-set strict chain theorem, all-`k` upper bounds (`m_4 ≤ 2^195 + 1`), subtournament decidability (`13` declarations).
- `lean/InversionCriticalM3/DijoinLowerBound.lean` — `[C_3]_k`, Pouzet–Si Kaddour–Thatte Theorem 3.7, `maxInvCriticalOrder`, `maxBoundOrder`, and unconditional `3k ≤ m_k ≤ 2^(k-1+3*4^(k-1)) + 1` sandwich (`24` declarations).
- `lean/InversionCriticalM3/SmallCasesAndT10.lean` — `k = 0` (`m_1 = 3`), BBBP's `V5`, unconditional pure-kernel `T10` 3-criticality (`10 ≤ m_3`), and all 4 structural invariants (`46` declarations).
- `lean/InversionCriticalM3/K1Automaton.lean` — Unconditional pure-kernel certification of the 125-state subset DFA and 32-state quotient DFA of `L_1` (language equivalence) and an exhaustive minimal-non-word DFS, proving `m_2 = 6` and `inv ≤ 3` Conjecture 11 (`9` declarations).
- `lean/InversionCriticalM3/ExactM3Bridge.lean` — Unconditional Conjecture 11 equivalences and Aubian et al. `f_T` bounds, plus minimal `L_2`-only `FiniteAutomatonCensusHyp` bridge to `m_3 = 10` and `inv ≤ 4` Conjecture 11 (`23` declarations).
- `lean/InversionCriticalM3/DecyclingMatrix.lean` — Joins, GF(2) decycling matrices, `tmr`, `PropertyZ`, `StarProp`, Schur complements, alternating rank parity, Lempel's theorem, algebraic `StarProp` proof, Projection Lemma 1, and Join Lemma 2 (`66` declarations).
- `lean/InversionCriticalM3/R22JoinLowerBound.lean` — `T10` hyperbolic realization, `StarProp` controls, general iterated-join criticality, iterated-join theorem, and `5(k - 1) ≤ m_k` for all odd `k ≥ 3` (`25` declarations).
- `lean/InversionCriticalM3/T13Critical.lean` — Pure-kernel `T13` verification (`invNum T13 = 4`, `tmr T13 = 4`, `invNum (T13 - v) = 3`), `13 ≤ m_4`, non-overfullness (`¬ IsOverfull T13`), and `3k + 1 ≤ m_k` for all `k ≥ 4` (`32` declarations).
- `lean/InversionCriticalM3/Verify.lean` — Complete `#print axioms` audit of `422` declarations: the `301` public `theorem` and `lemma` declarations of the proof modules above plus the `121` declarations of `MainTheorems.lean` (`missing = []`, `extra = []`, `dups = []`).
- `InversionCriticalM3/receipt.json` — Fail-closed verification receipt (`status: "PASS"`, `declarations_verified: 422`, `allow_native_decide: false`; see the pinned receipt file for exact verification digests).

## Unconditional vs Parameterized Theorem Mapping

| Mathematical Result | Lean Declaration(s) | Module | Trust Status |
|---|---|---|---|
| GF(2) label inversion, acyclicity/transitivity/no-3-cycle/linear-order, `+2` bound | `invertMany_edge_iff_invertByLabels`, `isAcyclic_iff_isTransitive`, `isTransitive_iff_hasLinearOrder`, `hasInvLe_delete_add_two` | `Basic.lean` | **100% Unconditional** |
| Word encoding `T(W)`, deletion closure of `L_k`, `(P2)+(P3)`, `2^(k+3*4^k)`-state NFA `N_k` | `exists_word_iso_of_hasInvLe_delete`, `isBound_iff_exists_minNonWord`, `mem_wordLang_iff_p2_p3`, `card_nfaState`, `mem_wordLang_iff_nfaAccepts`, `nfaAcceptsFrom_mono_dom` | `WordEncoding.lean` | **100% Unconditional** |
| Theorem B: every bound of `I_k` has `≤ 2^(k+3*4^k) + 1` vertices; `m_k ≤ 2^(k-1+3*4^(k-1)) + 1`; subtournament decidability | `minNonWord_length_le_card_states`, `bound_order_le`, `invCritical_order_le`, `invCritical_order_le_one/two/three/four`, `hasInvLe_iff_subtournaments_le` | `UpperBound.lean` | **100% Unconditional** |
| Pouzet–Si Kaddour–Thatte Thm 3.7 (`inv([C_3]_k) = k`) & all-`k` sandwich `3k ≤ m_k ≤ 2^(k-1+3*4^(k-1)) + 1` | `invNum_dijoinC3`, `isInvCritical_dijoinC3`, `maxInvCriticalOrder_sandwich`, `maxBoundOrder_sandwich`, `maxInvCriticalOrder_three_sandwich`, `maxInvCriticalOrder_four_sandwich` | `DijoinLowerBound.lean` | **100% Unconditional** |
| `k = 0` classification (`IC_1 = {C_3}`, `m_1 = 3`); BBBP's `V5`; `T10` 3-criticality (`10 ≤ m_3`) & all 4 structural invariants | `bound_zero_card_and_iso`, `maxBoundOrder_zero`, `maxInvCriticalOrder_one`, `invNum_V5`, `isInvCritical_V5`, `not_hasInvLe_T10_two`, `invNum_T10`, `invNum_T10_delete`, `isInvCritical_T10`, `T10_sorted_scores`, `T10_aut_trivial`, `T10_isPrime`, `T10_minFas_eq_six` | `SmallCasesAndT10.lean` | **100% Unconditional** |
| `L_1` 125-state and 32-state DFAs (language equivalence) & exhaustive minimal-non-word DFS (DFA minimality and the count `35` are offline computational facts): `m_2 = 6`, `maxBoundOrder 1 = 6`, BBBP `≤ 6` criterion, `inv ≤ 3` Conjecture 11 | `k1SubRun_ne_zero_iff`, `mem_wordLang_one_iff_k1MinRun`, `minNonWord_wordLang_one_props`, `bound_one_card_le_and_invNum`, `maxBoundOrder_one`, `maxInvCriticalOrder_two`, `hasInvLe_one_iff_subtournaments_le_six`, `conj11_inv_le_three` | `K1Automaton.lean` | **100% Unconditional** |
| Conjecture 11 equivalences, sharpness of `10`, Aubian et al. `p(k)` & `f_T` bounds | `subtournaments_le_nine_insufficient`, `conj11_iff_allBoundsExact`, `allBoundsExact_iff_noIC2Needed`, `conj11_all_iff_allBoundsExact`, `allBoundsExact_all_iff_noIC2Needed`, `allBoundsExactUpTo_one`, `conj11UpTo_three`, `aubianP_le`, `aubianFT_le`, `aubianP_one`, `aubianFT_one` | `ExactM3Bridge.lean` | **100% Unconditional** |
| Theorem A (`m_3 = 10`, `maxBoundOrder 2 = 10`), sharp `≤ 10` criterion, `f_T(2, k_2) = k_2 + 20`, `inv ≤ 4` Conjecture 11 | `bound_two_card_le_and_invNum`, `maxBoundOrder_two_eq_ten`, `maxInvCriticalOrder_three_eq_ten`, `hasInvLe_two_iff_subtournaments_le_ten`, `aubianP_two_eq_ten`, `aubianFT_two_eq_add_twenty`, `allBoundsExactUpTo_two`, `conj11UpTo_four`, `conj11_inv_le_four`, `noIC2NeededUpTo_two`, `hasInvLe_two_iff_no_IC3` | `ExactM3Bridge.lean` | **Parameterized by `FiniteAutomatonCensusHyp` (`L_2` only)** |
| GF(2) decycling matrices, `tmr`, `PropertyZ → tmr + 1 ≤ invNum`, Lempel's factorization, alternating rank parity, algebraic `StarProp` (`¬ HasInvLe O 2 → StarProp O`), Projection Lemma 1, Join Lemma 2 | `even_rank_of_isSymm_zero_diag`, `exists_gram_of_isSymm_nonzero_diag`, `exists_gram_succ_of_isSymm`, `invNum_le_tmr_add_one`, `two_mul_add_two_le_tmr_of_not_hasInvLe_odd`, `propertyZ_imp_tmr_add_one_le_invNum`, `starProp_of_not_hasInvLe_two`, `decyclingMatrix_schur1_join`, `decyclingMatrix_schur2_join`, `zero_diag_of_submatrix_rank_eq`, `lemma2_join`, `lemma2_join_of_not_hasInvLe_two` | `DecyclingMatrix.lean` | **100% Unconditional** |
| Iterated join `[T10]_j`: `tmr(T10) = 2`, `PropertyZ T10`, `StarProp T10`, `IsOverfull T10`, controls (`¬ StarProp C3`, `¬ StarProp V5`), `inv([T10]_j) = 2j + 1`, `inv([T10]_j - v) = 2j`, `5(k - 1) ≤ m_k` for odd `k ≥ 3` | `tmr_T10`, `propertyZ_T10`, `starProp_T10`, `isOverfull_T10`, `not_starProp_C3`, `not_starProp_V5`, `joinPow_tmr_propertyZ_invNum`, `invNum_joinPow_T10`, `invNum_joinPow_T10_delete`, `isInvCritical_joinPow_T10`, `isBound_joinPow_T10`, `five_mul_sub_one_le_maxInvCriticalOrder_odd`, `five_mul_le_maxBoundOrder_even`, `twenty_le_maxInvCriticalOrder_five`, `thirty_le_maxInvCriticalOrder_seven` | `R22JoinLowerBound.lean` | **100% Unconditional** |
| Non-overfull `T13`: `T13` masks, `inv(T13) = 4`, `tmr(T13) = 4`, `inv(T13 - v) = 3`, `13 ≤ m_4 ≤ 2^195 + 1`, `inv(C_3 → T13) = 5` (`¬ IsOverfull T13`), and `3k + 1 ≤ m_k` for all `k ≥ 4` | `T13_hex_masks`, `T13_sub_T10_iso`, `hasInvLe_T13_four`, `not_hasInvLe_T13_three`, `invNum_T13`, `tmr_T13`, `invNum_T13_delete`, `isInvCritical_T13`, `isBound_three_T13`, `thirteen_le_maxInvCriticalOrder_four`, `maxInvCriticalOrder_four_improved_sandwich`, `invNum_join_C3_T13`, `not_isOverfull_T13`, `refute_R22_2_2`, `invNum_join_T13_dijoinC3`, `isInvCritical_join_T13_dijoinC3`, `three_mul_add_one_le_maxInvCriticalOrder`, `three_mul_add_four_le_maxBoundOrder` | `T13Critical.lean` | **100% Unconditional** |

## Reproduction Commands

From the repository root:

```sh
(cd lean && lake build InversionCriticalM3 InversionCriticalM3.Verify)
lake build InversionCriticalM3 InversionCriticalM3.Verify
lake env lean InversionCriticalM3/Verify.lean
```

## Trust Boundary

1. **Pure-Kernel Standard Axioms Only (`0` `sorry`, `0` custom `axiom`, `0` `opaque`, `0` `unsafe`, `0` `partial`, `0` `native_decide`, `0` warnings in the `InversionCriticalM3` library and `Solution.lean`):**
   - Scope: `Challenge.lean` holds the `70` compared statements with `sorry` placeholders by design (each proved in `Solution.lean`), so these counts exclude it. The only `set_option` anywhere is `set_option autoImplicit false`, in `Challenge.lean`, `Statements.lean`, `MainTheorems.lean`, `Sanity.lean` and `Verify.lean`.
   - Specification digest: `fidelity.json` records `spec_sha256` `258e3250bc46cc0de9d3cacf4796967e966a7b5143d01685200e1d8bb6d4089b`, the `Challenge.lean` that the blind statement audit read. The shipped `Challenge.lean` (SHA-256 `c58051c30fab14164709689065280f0cb01a9f8e4553453cbf05b157f6480c93`) differs from it only in one comment, the note that `CensusBound 1 5` is stated as `censusBound_one` and proved in `Solution.lean`; no definition or theorem statement changed, and `receipt.json` (`kernel_fidelity`) re-checks all `70` statements against `Solution.lean` on the shipped file.
   - All `422` audited declarations (the `301` proof-module declarations and the `121` `MainTheorems.lean` declarations) compile cleanly under `autoImplicit = false`, `relaxedAutoImplicit = false`, and default `maxHeartbeats` / `maxRecDepth`, depending solely on Lean's three standard axioms `{propext, Classical.choice, Quot.sound}` (`allow_native_decide: false`).
   - All finite certificate checks (`t10Cert2`, `t10FasDPTree`, `t10PrimeWit`, `L_1` 125-state / 32-state DFA & 133-node DFS, `schur2Delta_*`, `t10HypFlip_no3Cycle`, `T13_hex_masks`, `t13Wit4_no3Cycle`, `t13DelWit3_no3Cycle`, all 20 `S_3`-canonicalized `Cert13_3` refutation trees for `¬ HasInvLe T13 3`, and all 3 `Cert13_2` deletion trees) use `decide +kernel`, checked purely by the Lean 4 C++ kernel with zero compiler-trust axioms.
2. **Unconditionally Proved Inside the Lean Kernel (`290/301` proof-module declarations and `113/121` `MainTheorems.lean` declarations):**
   - `100%` of the all-`k` upper bound and dijoin lower bound (`24 + 13 + 17 + 46` foundational/upper-bound/dijoin decls), `k = 0` and `k = 1` (`m_1 = 3`, `m_2 = 6`, `V5`, `L_1`), `T10` (`10 ≤ m_3` and all 4 invariants), and Conjecture 11 equivalences (`167/178` baseline declarations).
   - **`123/123` (100%) of the decycling-matrix, iterated-join, and `T13` declarations:**
     - Certificate `(*)` (`StarProp T10`) is proved 100% unconditionally via our algebraic theorem `starProp_of_not_hasInvLe_two` (`¬ HasInvLe O 2 → StarProp O`), eliminating the `10! × 1023` brute-force matrix enumeration completely and extending Lemma 2 to every `tmr = 2, inv ≥ 3` left factor.
     - The iterated-join theorem (`inv([T10]_j) = 2j + 1`, `inv([T10]_j - v) = 2j`, `5(k - 1) ≤ m_k` for all odd `k ≥ 3`, including `20 ≤ m_5` and `30 ≤ m_7`) is 100% unconditional.
     - The non-overfull `T13` theorem (`T13` 4-inversion-critical, `inv(T13) = tmr(T13) = 4`, `inv(T13 - v) = 3` for all 13 vertices, `inv(C_3 → T13) = 5` hence `¬ IsOverfull T13`, `13 ≤ m_4 ≤ 2^195 + 1`, and `3k + 1 ≤ m_k` for all `k ≥ 4`) is 100% unconditional.
3. **Explicit External Computational Boundary (`11/301` proof-module declarations in `ExactM3Bridge.lean`, parameterized by `FiniteAutomatonCensusHyp`, and the `8/121` general `MainTheorems.lean` bridges `census_card_le`, `census_isCritical`, `census_maxCritical`, `census_maxBound`, `census_invLe_iff_induced`, `census_invLe_iff_no_critical`, `census_maxCritical_or_pred` and `census_conj11`, which take `CensusBound k b` as an explicit hypothesis):**
   - Executing the `720,067`-state antichain subset DFA / `18,237`-state minimal DFA / `161,956` minimal non-word census of `L_2` (`1,328` isomorphism classes, reported as reproduced by three independent pipelines in a companion verification archive that is not shipped or pinned in this package) is NOT re-executed inside the Lean kernel; its exact two-line output is passed explicitly as `FiniteAutomatonCensusHyp`, never declared as a Lean `axiom`.
   - AI systems generated and checked this Lean 4 formalization. No human mathematician has yet refereed the proof.
