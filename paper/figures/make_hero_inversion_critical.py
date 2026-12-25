#!/usr/bin/env python3
"""Generate wide horizontal hero banner (3.8:1 aspect) for inversion-critical-tournaments."""

# Standard Library
import argparse
import math
import pathlib

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt

HERE = pathlib.Path(__file__).resolve().parent
DEFAULT_PNG = HERE.joinpath('hero_inversion_critical.png')
DEFAULT_OUT = HERE.joinpath('hero_inversion_critical.out')

T10_BACK = ((5, 0), (5, 1), (6, 1), (8, 3), (8, 4), (9, 4))
COPY_A = {0, 1, 2, 5, 6}


def build_figure(png_path, out_path):
    """Render 3.8:1 hero banner at 300 DPI and write deterministic .out."""
    fig, (ax1, ax2, ax3) = plt.subplots(
        1, 3, figsize=(11.4, 3.0), dpi=300,
        gridspec_kw={'width_ratios': [1.32, 1.04, 1.06], 'wspace': 0.29},
    )
    fig.patch.set_facecolor('white')

    # Panel (a): T10 AAABBAABBB interleaving & 6 backward arcs
    ax1.set_xlim(-0.7, 9.7)
    ax1.set_ylim(-1.15, 1.85)
    ax1.axis('off')
    ax1.set_title(
        r'(a) $T_{10} \in \mathrm{IC}_3$ ($m_3 \geq 10$; $10^*$ via $L_2$)',
        fontsize=9.0, fontweight='bold', color='#0F2233', pad=4,
    )
    ax1.annotate(
        '', xy=(9.45, 0.0), xytext=(-0.45, 0.0),
        arrowprops=dict(arrowstyle='-|>', color='#CBD5E1', lw=1.6),
        zorder=1,
    )
    ax1.add_patch(mpatches.FancyBboxPatch(
        (1.55, -0.45), 2.90, 0.90,
        boxstyle='round,pad=0.03,rounding_size=0.12',
        facecolor='#FEF3C7', edgecolor='#D97706', lw=1.1, ls='--', zorder=1,
    ))
    ax1.add_patch(mpatches.FancyBboxPatch(
        (4.55, -0.45), 2.90, 0.90,
        boxstyle='round,pad=0.03,rounding_size=0.12',
        facecolor='#E0E7FF', edgecolor='#4F46E5', lw=1.1, ls='--', zorder=1,
    ))
    ax1.text(
        3.0, -0.68, r'Label $a$', fontsize=7.6, fontweight='bold',
        color='#92400E', ha='center', va='top',
    )
    ax1.text(
        6.0, -0.68, r'Label $b$', fontsize=7.6, fontweight='bold',
        color='#3730A3', ha='center', va='top',
    )
    for v in range(10):
        is_a = v in COPY_A
        fc = '#1D4ED8' if is_a else '#0F766E'
        ec = '#1E3A8A' if is_a else '#115E59'
        ax1.add_patch(mpatches.Ellipse(
            (v, 0.0), width=0.66, height=0.52,
            facecolor=fc, edgecolor=ec, lw=1.2, zorder=4,
        ))
        ax1.text(
            v, 0.0, str(v), color='white', fontsize=7.8, fontweight='bold',
            ha='center', va='center', zorder=5,
        )
    for src, dst, col, rad in (
        (5, 0, '#DC2626', 0.44),
        (5, 1, '#B91C1C', 0.34),
        (6, 1, '#DC2626', 0.50),
        (8, 3, '#EA580C', 0.48),
        (8, 4, '#C2410C', 0.34),
        (9, 4, '#EA580C', 0.45),
    ):
        ax1.annotate(
            '', xy=(dst + 0.12, 0.24), xytext=(src - 0.12, 0.24),
            arrowprops=dict(
                arrowstyle='-|>,head_width=0.22,head_length=0.34',
                connectionstyle=f'arc3,rad={rad}', color=col, lw=1.45,
            ),
            zorder=3,
        )
    ax1.text(
        4.5, -1.04,
        r'6 back arcs; $\mathrm{tmr}=2$, Prop. Z, overfull',
        fontsize=7.3, color='#334155', ha='center', va='center',
    )

    # Panel (b): Odd-k [T_10]_j & non-overfull T_13 lower bounds
    ks_a = list(range(1, 8))
    c3_lb = [3 * k for k in ks_a]
    odd_ks = [3, 5, 7]
    odd_lb = [5 * (k - 1) for k in odd_ks]
    even_ks = [4, 6]
    even_lb = [3 * k + 1 for k in even_ks]
    ax2.plot(
        ks_a, c3_lb, ls='--', color='#64748B', lw=1.4,
        label=r'$[C_3]_k$: $3k$', zorder=2,
    )
    ax2.plot(
        odd_ks, odd_lb, color='#1D4ED8', marker='D', ms=4.8, lw=1.8,
        label=r'$[T_{10}]_j$: $5(k-1)$', zorder=4,
    )
    ax2.scatter(
        even_ks, even_lb, color='#D97706', edgecolor='#92400E', s=36, lw=1.0,
        label=r'$T_{13}$: $3k+1$', zorder=5,
    )
    ax2.scatter(
        [1, 2, 3], [3, 6, 10], color='#15803D', edgecolor='#052E16',
        marker='*', s=85, lw=0.7, zorder=6,
    )
    for x, y, txt, off, col in (
        (3, 10, '$10$', (-17, 8), '#15803D'),
        (4, 13, '$13$', (5, -10), '#92400E'),
        (5, 20, '$20$', (-18, 8), '#1D4ED8'),
        (7, 30, '$30$', (-24, 5), '#1D4ED8'),
    ):
        ax2.annotate(
            txt, xy=(x, y), xytext=off, textcoords='offset points',
            fontsize=7.3, fontweight='bold', color=col,
        )
    ax2.set_xlim(0.6, 7.5)
    ax2.set_ylim(0, 35)
    ax2.set_xticks(ks_a)
    ax2.set_xlabel('$k$', fontsize=8.0, labelpad=2)
    ax2.set_ylabel('$m_k$ lower bound', fontsize=8.0, labelpad=2)
    ax2.tick_params(labelsize=7.3)
    ax2.set_title(
        r'(b) $[T_{10}]_j$ and $T_{13}$ Families',
        fontsize=9.2, fontweight='bold', color='#0F2233', pad=4,
    )
    ax2.grid(True, ls=':', alpha=0.5, color='#94A3B8')
    ax2.legend(
        loc='upper left', fontsize=6.7, frameon=True,
        facecolor='white', edgecolor='#CBD5E1',
    )

    # Panel (c): Doubly-exponential NFA bound vs Ding-Kotlov & lower bounds
    ks_b = [1, 2, 3, 4, 5]
    nfa_exps = [k - 1 + 3 * (4 ** (k - 1)) for k in ks_b]
    dk_log2 = [math.log2(((2 ** (k - 1)) + 1) ** 2 - 1) for k in ks_b]
    lb_log2 = [math.log2(v - 1) for v in (3, 6, 10, 13, 20)]
    ax3.fill_between(
        ks_b, lb_log2, nfa_exps, color='#FEE2E2', alpha=0.55, zorder=1,
    )
    ax3.plot(
        ks_b, nfa_exps, color='#DC2626', marker='s', ms=4.5, lw=1.7,
        label=r'NFA $2^{k-1+3\cdot 4^{k-1}}+1$', zorder=4,
    )
    ax3.plot(
        ks_b, dk_log2, color='#7C3AED', marker='^', ms=4.3, lw=1.4, ls='-.',
        label=r'Ding--Kotlov ($\mathrm{mr} \leq k$)', zorder=3,
    )
    ax3.plot(
        ks_b, lb_log2, color='#0F766E', marker='o', ms=4.3, lw=1.6,
        label=r'Best lower bound', zorder=4,
    )
    ax3.annotate(
        '$2^{50}+1$', xy=(3, 50), xytext=(-20, 8),
        textcoords='offset points', fontsize=7.0, fontweight='bold',
        color='#991B1B',
    )
    ax3.annotate(
        '$2^{195}+1$', xy=(4, 195), xytext=(-26, 7),
        textcoords='offset points', fontsize=7.0, fontweight='bold',
        color='#991B1B',
    )
    ax3.set_yscale('log')
    ax3.set_xlim(0.7, 5.4)
    ax3.set_ylim(0.55, 2200)
    ax3.set_xticks(ks_b)
    ax3.set_xlabel('$k$', fontsize=8.0, labelpad=2)
    ax3.set_ylabel(r'$\log_2(\mathrm{order}-1)$', fontsize=8.0, labelpad=2)
    ax3.tick_params(labelsize=7.3)
    ax3.set_title(
        r'(c) All-$k$ Tower vs. Lower Bounds',
        fontsize=9.2, fontweight='bold', color='#0F2233', pad=4,
    )
    ax3.grid(True, which='both', ls=':', alpha=0.45, color='#94A3B8')
    ax3.legend(
        loc='upper left', fontsize=6.6, frameon=True,
        facecolor='white', edgecolor='#CBD5E1',
    )

    plt.subplots_adjust(left=0.02, right=0.98, top=0.86, bottom=0.17)
    fig.savefig(png_path, dpi=300, facecolor='white')
    plt.close(fig)

    out_path.write_text(
        'FIGURE: hero_inversion_critical.png\nSIZE: 11.4x3.0 (aspect 3.80)\nSTATUS: OK\n',
        encoding='utf-8',
    )


def build_parser():
    """Build CLI parser with single-letter aliases."""
    p = argparse.ArgumentParser(description='Generate hero banner.')
    p.add_argument('-p', '--png', default=str(DEFAULT_PNG))
    p.add_argument('-o', '--out', default=str(DEFAULT_OUT))
    return p


def main(argv=None):
    args = build_parser().parse_args(argv)
    build_figure(pathlib.Path(args.png), pathlib.Path(args.out))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
