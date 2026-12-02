# Inversion-Critical Tournaments: Exact m_3 = 10 (Conditional on External L_2 DFA Census), All-k Bounds, [T_10]_j, and T_13

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/inversion-critical-tournaments
- **Repository:** https://github.com/mathdiscoveries/inversion-critical-tournaments
- **License:** Apache-2.0
- **Scope note:** `m_3 = 10` and the `inv <= 4` deletion-drop bound are proved in pure-kernel Lean 4 conditionally on the external `L_2` minimal-DFA census (`CensusBound 2 9`, `2 <= n <= 9`); all other main theorems (`m_1 = 3`, `m_2 = 6`, `T_10`, all-`k` sandwich, `m_k >= 5(k - 1)` for odd `k >= 3`, and `T_13` / `m_4 >= 13` / `m_k >= 3k + 1`) are unconditional in pure-kernel Lean 4.

## Build and Check

```bash
lake build
```

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline.
