# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/cert/l2_dfa_census.c` | Deterministic from-scratch C verifier for CensusBound(2, 9): 1. | Section 4 | not run for this page |
| `paper/cert/replay_l2_census.sh` | Deterministic replay of the L_2 DFA minimal non-word census (CensusBound 2 9). | Sections 4, 7 | not run for this page |
| `paper/compute.py` | Hermetic exact replay for inversion-critical-tournaments. | Sections 3, 4, 7 | 19 s |
| `paper/figures/make_automaton_and_minwords.py` | Generate Figure 4: Automaton compression (k = 0, 1, 2) and IC_3 census. | not named in the text | 22 s |
| `paper/figures/make_hero_inversion_critical.py` | Generate wide horizontal hero banner (3.8:1 aspect) for inversion-critical-tournaments. | not named in the text | 5 s |
| `paper/figures/make_mk_bounds_landscape.py` | Generate Figure 3: Bounds landscape on m_k and Ding-Kotlov benchmark. | not named in the text | 7 s |
| `paper/figures/make_t10_and_t13_structure.py` | Generate Figure 2: Structural diagrams of extremal T10 and non-overfull T13. | not named in the text | 5 s |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.
The programs in C need a C compiler.

## Copies with changes

Programs of which more than a comment is changed:

- `compute.py`: a copy; the checksums that it expects are those of the copies here. SHA-256 of the original: `886dd77c27de28065b70f28613136b1c74a14ee83e6381bae6c9e9134cd3362b`; of this copy: `d0e30351ceff131568c69478173499ef62406e91c36dbe998722022c393b70cc`.

## What was run again, and what was not

On 25 December 2026, on a Linux machine:

- `cert/replay_l2_census.sh` with `cert/l2_dfa_census.c` ran in full in 40 seconds and gave the recorded numbers again. The census of the 18,237 states, on which the largest order m_3 = 10 rests, comes from it and is not proved in Lean.
- `compute.py` ran in full and gave the recorded numbers again.

These files belong to the edition 2026-12-21-v7 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `lean-inputs/lean-fidelity.json`: the record as the Lean package here holds it. SHA-256 of the original: `6e26278109a76316df063d9e2c2165e8d20e7917c1dbb317475888aaea027a82`; of this copy: `56d84eab33a70e2aec6ce44acefd50d31078f43b2ffe8ee5f4bbe3a16b0414c8`.
- `lean-inputs/lean-receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `ac09be194f60460fc33e10b3d381f81aea366f84c01eb42f121d562a7ece1bbb`; of this copy: `6affb90fdbda72c6a04e6687e959f098da9e4e0fa5eb6b3a3105e916f15af485`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `566ae10be7cd278f72e9f5fca749f91c6201100bb8dd84b4dc219b52a5104ffd`; of this copy: `ed9cd5814401b86bb2f14fbe010583b6b91b84dbbb40e8d243251595cee767af`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
