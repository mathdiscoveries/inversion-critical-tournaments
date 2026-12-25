#!/usr/bin/env python3
"""Generate Figure 3: Bounds landscape on m_k and Ding-Kotlov benchmark.

Panel (a): Exact values (k <= 3) and pure-kernel Lean 4 linear lower bounds
  [C3]_k (3k), [T13, C3^{k-4}] (3k+1), and [T10]_j (5(k-1) for odd k >= 3).
Panel (b): Base-2 exponent log_2(order - 1) comparing our doubly-exponential
  NFA upper bound 2^(k-1+3*4^(k-1)) + 1, Ding-Kotlov (2006) undirected F_2
  minrank benchmark (2^(k-1)+1)^2, and our best tournament lower bounds.
"""

# Standard Library
import argparse
import math
import pathlib

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

HERE = pathlib.Path(__file__).resolve().parent
DEFAULT_PNG = HERE.joinpath('mk_bounds_landscape.png')
DEFAULT_OUT = HERE.joinpath('mk_bounds_landscape.out')


def build_figure(png_path, out_path):
    """Render Figure 3 at 300 DPI and write deterministic .out receipt."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(13.6, 5.4), dpi=300)
    fig.patch.set_facecolor('white')

    # Panel (a): exact values and Lean 4 lower-bound families (k = 1..9)
    ks_all = list(range(1, 10))
    c3_lb = [3 * k for k in ks_all]
    odd_ks = [3, 5, 7, 9]
    odd_lb = [5 * (k - 1) for k in odd_ks]
    even_ks = [4, 6, 8]
    even_lb = [3 * k + 1 for k in even_ks]
    exact_ks = [1, 2, 3]
    exact_vals = [3, 6, 10]

    ax1.plot(
        ks_all, c3_lb, linestyle='--', color='#64748B', lw=1.7,
        label='Baseline dijoin $[C_3]_k$: $3k$ (all $k \\geq 1$, Lean 4)',
        zorder=2,
    )
    ax1.plot(
        odd_ks, odd_lb, color='#1D4ED8', marker='D', ms=7.2, lw=2.2,
        label='Odd-$k$ dijoin $[T_{10}]_j$: $5(k-1)$ '
              '(odd $k \\geq 3$, Lean 4)',
        zorder=4,
    )
    ax1.scatter(
        even_ks, even_lb, color='#D97706', edgecolor='#92400E', s=68, lw=1.2,
        label='Non-overfull $[T_{13}, C_3^{k-4}]$: $3k+1$ '
              '($k \\geq 4$, Lean 4)',
        zorder=5,
    )
    ax1.scatter(
        exact_ks, exact_vals, color='#15803D', edgecolor='#052E16',
        marker='*', s=175, lw=0.9,
        label='Exact ($m_1 = 3,\\; m_2 = 6$) & conditional $m_3 = 10^*$ ($L_2$ census)',
        zorder=6,
    )

    ann1 = [
        (1, 3, '$m_1 = 3$', (8, -6), '#15803D'),
        (2, 6, '$m_2 = 6$', (8, -11), '#15803D'),
        (3, 10, '$m_3 = 10^*$\n($T_{10}$, $L_2$)', (-26, 16), '#15803D'),
        (4, 13, '$m_4 \\geq 13$\n($T_{13}$)', (5, -24), '#92400E'),
        (5, 20, '$m_5 \\geq 20$\n($[T_{10}]_2$)', (-26, 16), '#1D4ED8'),
        (6, 19, '$m_6 \\geq 19$', (5, -15), '#92400E'),
        (7, 30, '$m_7 \\geq 30$\n($[T_{10}]_3$)', (-26, 16), '#1D4ED8'),
        (8, 25, '$m_8 \\geq 25$', (5, -15), '#92400E'),
        (9, 40, '$m_9 \\geq 40$\n($[T_{10}]_4$)', (-60, 4), '#1D4ED8'),
    ]
    for x, y, txt, off, col in ann1:
        ax1.annotate(
            txt, xy=(x, y), xytext=off, textcoords='offset points',
            fontsize=7.6, fontweight='bold', color=col,
            ha='left', va='center',
        )

    ax1.set_xlim(0.55, 9.65)
    ax1.set_ylim(0, 46)
    ax1.set_xticks(ks_all)
    ax1.set_xlabel('Inversion number $k$', fontsize=9.2, color='#1A242F')
    ax1.set_ylabel('Maximum order $m_k$ (vertices)', fontsize=9.2,
                   color='#1A242F')
    ax1.set_title(
        '(a) Exact ($k \\leq 2$), Conditional $m_3 = 10^*$, and Lean 4 Bounds '
        '($k \\leq 9$)',
        fontsize=9.8, fontweight='bold', color='#0F2233', pad=8,
    )
    ax1.grid(True, linestyle=':', alpha=0.55, color='#94A3B8')
    ax1.legend(
        loc='upper left', fontsize=7.4, frameon=True,
        facecolor='white', edgecolor='#CBD5E1', framealpha=0.96,
    )

    # Panel (b): Base-2 exponent comparison including Ding-Kotlov (2006)
    ks_b = [1, 2, 3, 4, 5]
    nfa_exps = [k - 1 + 3 * (4 ** (k - 1)) for k in ks_b]
    best_lb = [3, 6, 10, 13, 20]
    lb_log2 = [math.log2(v - 1) for v in best_lb]
    # Ding-Kotlov (2006) Thm 3.1 undirected F_2 minrank: (2^(k-1)+1)^2
    dk_vals = [(2 ** (k - 1) + 1) ** 2 for k in ks_b]
    dk_log2 = [math.log2(v - 1) for v in dk_vals]

    ax2.fill_between(
        ks_b, lb_log2, nfa_exps, color='#FEE2E2', alpha=0.55,
        label='Tournament gap (doubly-exponential in $k$)', zorder=1,
    )
    ax2.plot(
        ks_b, nfa_exps, color='#DC2626', marker='s', ms=6.8, lw=2.2,
        label='NFA upper bound exponent $k-1 + 3\\cdot 4^{k-1}$ (Lean 4)',
        zorder=4,
    )
    ax2.plot(
        ks_b, dk_log2, color='#7C3AED', marker='^', ms=6.6, lw=1.9,
        linestyle='-.',
        label='Ding\u2013Kotlov (2006) Thm. 3.1 minrank $\\leq k$: '
              '$(2^{k-1}+1)^2$',
        zorder=4,
    )
    ax2.plot(
        ks_b, lb_log2, color='#0F766E', marker='o', ms=6.6, lw=2.1,
        label='Best tournament lower/exact $\\log_2(m_k^{\\mathrm{lb}} - 1)$',
        zorder=4,
    )

    ub_labels = [
        (1, 3, '$2^3 + 1 = 9$', (10, -8)),
        (2, 13, '$2^{13} + 1 = 8{,}193$', (-42, 16)),
        (3, 50, '$2^{50} + 1$', (-28, 12)),
        (4, 195, '$2^{195} + 1$', (-32, 12)),
        (5, 772, '$2^{772} + 1$', (-46, 12)),
    ]
    for x, y, txt, off in ub_labels:
        ax2.annotate(
            txt, xy=(x, y), xytext=off, textcoords='offset points',
            fontsize=7.6, fontweight='bold', color='#991B1B',
        )

    dk_labels = [
        (3, dk_log2[2], '25', (-4, 8)),
        (4, dk_log2[3], '81', (-6, 8)),
        (5, dk_log2[4], '289', (-12, 8)),
    ]
    for x, y, txt, off in dk_labels:
        ax2.annotate(
            txt, xy=(x, y), xytext=off, textcoords='offset points',
            fontsize=7.2, fontweight='bold', color='#5B21B6',
        )

    lb_labels = [
        (1, lb_log2[0], '$m_1=3$', (4, -14)),
        (2, lb_log2[1], '$m_2=6$', (-6, -15)),
        (3, lb_log2[2], '$m_3=10^*$', (-10, -15)),
        (4, lb_log2[3], '$m_4\\geq 13$', (-14, -15)),
        (5, lb_log2[4], '$m_5\\geq 20$', (-36, -15)),
    ]
    for x, y, txt, off in lb_labels:
        ax2.annotate(
            txt, xy=(x, y), xytext=off, textcoords='offset points',
            fontsize=7.4, fontweight='bold', color='#115E59',
        )

    ax2.set_yscale('log')
    ax2.set_xlim(0.7, 5.42)
    ax2.set_ylim(0.55, 2200)
    ax2.set_xticks(ks_b)
    ax2.set_xlabel('Inversion number $k$', fontsize=9.2, color='#1A242F')
    ax2.set_ylabel(
        'Base-2 exponent $\\log_2(\\mathrm{order} - 1)$ (log scale)',
        fontsize=9.2, color='#1A242F',
    )
    ax2.set_title(
        '(b) Doubly-Exponential NFA Bound vs. Ding\u2013Kotlov & Lower Bounds',
        fontsize=10.2, fontweight='bold', color='#0F2233', pad=8,
    )
    ax2.grid(True, which='both', linestyle=':', alpha=0.5, color='#94A3B8')
    ax2.legend(
        loc='upper left', fontsize=7.2, frameon=True,
        facecolor='white', edgecolor='#CBD5E1', framealpha=0.96,
    )

    plt.tight_layout(pad=1.2)
    fig.savefig(png_path, dpi=300, facecolor='white')
    plt.close(fig)

    receipt = '\n'.join([
        'FIGURE: mk_bounds_landscape.png',
        'DPI: 300',
        f'EXACT_K1_3: {exact_vals}',
        f'ODD_K_LB_3_5_7_9: {odd_lb}',
        f'EVEN_K_LB_4_6_8: {even_lb}',
        f'NFA_EXPS_K1_5: {nfa_exps}',
        f'DING_KOTLOV_K1_5: {dk_vals}',
        'STATUS: OK',
    ]) + '\n'
    out_path.write_text(receipt, encoding='utf-8')


def build_parser():
    """Build CLI parser with single-letter aliases."""
    parser = argparse.ArgumentParser(
        description='Generate Figure 3 (m_k bounds landscape).'
    )
    parser.add_argument(
        '-p', '--png', default=str(DEFAULT_PNG),
        help='Output PNG path.',
    )
    parser.add_argument(
        '-o', '--out', default=str(DEFAULT_OUT),
        help='Output audit receipt path.',
    )
    return parser


def main(argv=None):
    args = build_parser().parse_args(argv)
    build_figure(pathlib.Path(args.png), pathlib.Path(args.out))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
