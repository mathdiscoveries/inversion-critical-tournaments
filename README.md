# Inversion-Critical Tournaments: Conditional m_3 = 10 (via L_2 Census), Doubly-Exponential All-k Bounds, Odd-k m_k >= 5(k - 1), and T_13 (m_4 >= 13)

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/inversion-critical-tournaments
- **Repository:** https://github.com/mathdiscoveries/inversion-critical-tournaments
- **License:** Apache-2.0
- **Scope note:** `m_3 = 10` and the `inv <= 4` deletion-drop bound are proved in pure-kernel Lean 4 conditionally on the external `L_2` minimal-DFA census (`CensusBound 2 9`: every minimal non-word `W` of `L_2` has length `|W| <= 9`, corresponding to tournament order `|V(T)| = |W| + 1 <= 10`, with `inv(T(W)) <= 3`); all other main theorems (`m_1 = 3`, `m_2 = 6`, `T_10`, all-`k` sandwich, `m_k >= 5(k - 1)` for odd `k >= 3`, and `T_13` / `m_4 >= 13` / `m_k >= 3k + 1`) are unconditional in pure-kernel Lean 4.

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **N. Alon, E. Powierski, M. Savery, A. Scott, and E. Wilmer**, *"Invertibility of digraphs and tournaments"* (`https://arxiv.org/abs/2212.11969`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Sec. 1, Thms. 4-6, Sec. 6.1: Question 4 on m_k (k >= 3), Conjecture 11 on vertex deletion, Lemma 10 finite-state scan, and forbidden-subtournament criterion for I_j.
- **J. Bang-Jensen, J. C. F. da Silva, and F. Havet**, *"On the inversion number of oriented graphs"* (`https://arxiv.org/abs/2105.04137`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Sec. 1, Thms. 1 and 5, Sec. 6.1: Problem 1.14 asking to describe IC_k or bound m_k ("There is no upper bound on m_k so far").
- **N. Behague, T. Johnston, N. Morrison, and S. Ogden**, *"A note on the invertibility of oriented graphs"* (`https://arxiv.org/abs/2404.10663`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Sec. 1, Sec. 2.2, Sec. 6.1: introduction of tournament minimum rank (tmr) over F_2.
- **M. Pouzet, H. Si Kaddour, and B. D. Thatte**, *"On the Boolean dimension of a graph and other related parameters"* (`https://arxiv.org/abs/2105.00206`) — The paper proves Theorem 3.7 (the k-fold dijoin [C_3]_k of 3-cycles has inversion number k). InversionCriticalM3/DijoinLowerBound.lean formalizes that theorem, following the Section 3.3 construction and the lower-bound argument of Claims 3.9-3.11, and uses it for the all-k lower bound on m_k. The paper's Question 3.4 on inversion-critical tournaments is one of the questions this package addresses.
- **N. Behague and P. Gaudart-Wifling**, *"A case of the dijoin conjecture on inverting oriented graphs"* (`https://arxiv.org/abs/2509.10232`) — The paper proves Lemma 3.2 (Projection Lemma 1 for decycling matrices of a join). InversionCriticalM3/DecyclingMatrix.lean formalizes that lemma as decyclingMatrix_schur2_join and uses the paper's overfull-tournament and GF(2) tournament-minimum-rank (tmr) definitions in the decycling-matrix join lower bound.
- **G. Aubian, F. Havet, F. Hörsch, F. Klingelhoefer, et al.**, *"Problems, proofs, and disproofs on the inversion number"* (`https://arxiv.org/abs/2212.09188`) — Background source for the function f_T and p(k) = max(m_k, m_(k+1)). InversionCriticalM3/ExactM3Bridge.lean defines aubianP and aubianFT following the explicit choice f_T(k_1, k_2) = k_2 + 2 p(k_1) made in the proof of the paper's Theorem 1.13, and proves the bounds aubianP_le and aubianFT_le and the values at k = 1 (and, under the L_2 census hypothesis, at k = 2).
- **H. Belkhechine, M. Bouaziz, I. Boudabbous, and M. Pouzet**, *"Inversions in tournaments"* (`https://doi.org/10.1016/j.crma.2010.06.022`) — Background source (BBBP) for the tournament V5 and the order and inversion bounds for k = 1 that InversionCriticalM3/K1Automaton.lean and SmallCasesAndT10.lean reprove by the L_1 automaton census (cited there as BBBP Theorem 0.4; the theorem numbering has not been rechecked against the published paper).
- **H. Wang, Y. Yang, and M. Lu**, *"The inversion number of dijoins and blow-up digraphs"* (`https://arxiv.org/abs/2404.14937`, 2024) — Direct antecedent cited in the companion paper for Lemma 26 (`inv(C_3 -> T_13) = 5`): Theorem 1.7 proves `inv(C_3 -> D) = inv(D) + 1` whenever `inv(D)` is even. Lean proves the concrete `T_13` instance directly as `invEq_dijoin_C3_T13` without importing the general theorem.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review through the Palomar submission pipeline take place after registry submission and have not yet been performed on this revision.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
