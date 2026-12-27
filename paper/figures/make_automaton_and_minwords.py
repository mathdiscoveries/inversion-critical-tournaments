#!/usr/bin/env python3
"""Generate Figure 3: Automaton compression (k = 0, 1, 2) and IC_3 census.

Panel (a): Log-scale reduction from NFA state count |Q_k| to antichain subset
  DFA, minimal DFA, acyclic non-loop DAG depth, and longest minimal non-word.
Panel (b): Order distribution of all 1,328 isomorphism classes in IC_3,
  decomposed into 293 overfull classes (tmr = 2, Property Z) and 1,035
  non-overfull classes alongside the 161,956 minimal non-words.
"""

# Standard Library
import argparse
import pathlib

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
DEFAULT_PNG = HERE.joinpath('automaton_and_minwords.png')
DEFAULT_OUT = HERE.joinpath('automaton_and_minwords.out')


def build_figure(png_path, out_path):
    """Render Figure 3 at 300 DPI and write deterministic .out receipt."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(13.6, 5.4), dpi=300)
    fig.patch.set_facecolor('white')

    # Panel (a): Automaton compression curves
    stages = [
        'NFA\n$|Q_k|$',
        'Subset DFA\n(antichains)',
        'Minimal\nDFA',
        'Non-loop\nDAG depth',
        'Max min.\nnon-word',
    ]
    xs = np.arange(len(stages))
    y0 = [8, 4, 3, 2, 2]
    y1 = [8192, 125, 32, 6, 5]
    y2 = [2 ** 50, 720067, 18237, 11, 9]

    ax1.plot(
        xs, y0, color='#0F766E', marker='o', ms=6.6, lw=2.0,
        label='$k = 0$ ($L_0$, computed by compute.py)', zorder=3,
    )
    ax1.plot(
        xs, y1, color='#15803D', marker='s', ms=6.6, lw=2.1,
        label='$k = 1$ ($L_1$, computed by compute.py)', zorder=4,
    )
    ax1.plot(
        xs, y2, color='#B45309', marker='D', ms=6.8, lw=2.2,
        label='$k = 2$ ($L_2$, external DFA census$^*$)', zorder=5,
    )

    ann_y2 = [
        (0, y2[0], '$2^{50}$', (0, 10)),
        (1, y2[1], '720,067', (20, 12)),
        (2, y2[2], '18,237', (14, 12)),
        (3, y2[3], '11', (0, 12)),
        (4, y2[4], '9$^*$\n($\\to m_3=10^*$)', (0, 16)),
    ]
    for x, y, txt, off in ann_y2:
        ax1.annotate(
            txt, xy=(x, y), xytext=off, textcoords='offset points',
            fontsize=7.6, fontweight='bold', color='#92400E',
            ha='center', va='bottom',
        )

    ann_y1 = [
        (0, y1[0], '8,192', (0, 10)),
        (1, y1[1], '125', (2, 11)),
        (2, y1[2], '32', (2, 11)),
        (3, y1[3], '6', (-16, -2)),
        (4, y1[4], '5\n($\\to m_2=6$)', (24, -2)),
    ]
    for x, y, txt, off in ann_y1:
        ax1.annotate(
            txt, xy=(x, y), xytext=off, textcoords='offset points',
            fontsize=7.4, fontweight='bold', color='#166534',
            ha='center', va='center',
        )

    ann_y0 = [
        (0, y0[0], '8', (0, -11)),
        (1, y0[1], '4', (0, -11)),
        (2, y0[2], '3', (0, -11)),
        (3, y0[3], '2', (0, -11)),
        (4, y0[4], '2', (0, -11)),
    ]
    for x, y, txt, off in ann_y0:
        ax1.annotate(
            txt, xy=(x, y), xytext=off, textcoords='offset points',
            fontsize=7.3, fontweight='bold', color='#115E59',
            ha='center', va='top',
        )

    ax1.set_yscale('log')
    ax1.set_xlim(-0.38, 4.82)
    ax1.set_ylim(0.14, 3.0e17)
    ax1.set_xticks(xs)
    ax1.set_xticklabels(stages, fontsize=8.0)
    ax1.set_ylabel('State count or word length (log scale)', fontsize=9.2,
                   color='#1A242F')
    ax1.set_title(
        '(a) Finite-Automaton Compression ($k = 0, 1, 2$)',
        fontsize=10.2, fontweight='bold', color='#0F2233', pad=8,
    )
    ax1.grid(True, which='major', linestyle=':', alpha=0.55, color='#94A3B8')
    ax1.legend(
        loc='upper right', fontsize=7.5, frameon=True,
        facecolor='white', edgecolor='#CBD5E1', framealpha=0.96,
    )

    # Panel (b): Complete IC_3 order distribution (1,328 classes)
    orders = ['7', '8', '9', '10', '$\\geq 11$']
    xb = np.arange(len(orders))
    ovf = np.array([0, 280, 12, 1, 0])
    non_ovf = np.array([22, 955, 58, 0, 0])
    totals = ovf + non_ovf
    words = [7700, 150712, 3504, 40, 0]

    ax2.bar(
        xb, ovf, width=0.54, color='#1D4ED8', edgecolor='#1E3A8A', lw=1.0,
        label='Overfull $\\mathrm{IC}_3$ (293; tmr = 2, Prop. Z)', zorder=3,
    )
    ax2.bar(
        xb, non_ovf, width=0.54, bottom=ovf, color='#93C5FD',
        edgecolor='#2563EB', lw=1.0,
        label='Non-overfull $\\mathrm{IC}_3$ (1,035; tmr = 3)', zorder=3,
    )

    bar_labels = [
        (0, totals[0] + 28, '22 cls\n(0 ovf)\n7,700 words', '#1A242F'),
        (1, totals[1] + 28, '1,235 cls\n(280 ovf)\n150,712 words', '#1A242F'),
        (2, totals[2] + 28, '70 cls\n(12 ovf)\n3,504 words', '#1A242F'),
        (3, totals[3] + 28, '1 cls ($T_{10}$)\n(1 ovf)\n40 words', '#1A242F'),
        (4, 28, '0 classes\n(all $n \\geq 11$)\n0 words', '#B91C1C'),
    ]
    for idx, y, txt, col in bar_labels:
        ax2.text(
            idx, y, txt, fontsize=7.6, fontweight='bold', color=col,
            ha='center', va='bottom',
        )

    ax2.text(
        2.95, 760,
        'Certificate ($*$):\nAll 1,328$^*$ classes (in fact\n'
        'all $T$ with inv$\\geq 3$) satisfy ($*$)\n'
        'with zero search (Lean 4).',
        fontsize=7.5, color='#0F5132', ha='center', va='center',
        bbox=dict(
            boxstyle='round,pad=0.35', facecolor='#ECFDF5',
            edgecolor='#15803D', lw=1.1,
        ),
    )

    ax2.set_xlim(-0.55, 4.65)
    ax2.set_ylim(0, 1560)
    ax2.set_xticks(xb)
    ax2.set_xticklabels(orders, fontsize=8.8)
    ax2.set_xlabel('Tournament order $n = |V(T)|$', fontsize=9.2,
                   color='#1A242F')
    ax2.set_ylabel('Isomorphism classes in $\\mathrm{IC}_3$', fontsize=9.2,
                   color='#1A242F')
    ax2.set_title(
        '(b) External $\\mathrm{IC}_3$ Census$^*$: '
        '1,328 Classes & 161,956 Minimal Non-Words',
        fontsize=9.8, fontweight='bold', color='#0F2233', pad=8,
    )
    ax2.grid(True, axis='y', linestyle=':', alpha=0.55, color='#94A3B8')
    ax2.legend(
        loc='upper right', fontsize=7.5, frameon=True,
        facecolor='white', edgecolor='#CBD5E1', framealpha=0.96,
    )

    plt.tight_layout(pad=1.2)
    fig.savefig(png_path, dpi=300, facecolor='white')
    plt.close(fig)

    receipt = '\n'.join([
        'FIGURE: automaton_and_minwords.png',
        'DPI: 300',
        f'L0_CURVE: {y0}',
        f'L1_CURVE: {y1}',
        f'L2_CURVE: {y2}',
        f'IC3_CLASSES: {totals.tolist()} (sum={int(totals.sum())})',
        f'IC3_OVERFULL: {ovf.tolist()} (sum={int(ovf.sum())})',
        f'IC3_NON_OVERFULL: {non_ovf.tolist()} (sum={int(non_ovf.sum())})',
        f'L2_MIN_WORDS: {words} (sum={sum(words)})',
        'STATUS: OK',
    ]) + '\n'
    out_path.write_text(receipt, encoding='utf-8')


def build_parser():
    """Build CLI parser with single-letter aliases."""
    parser = argparse.ArgumentParser(
        description='Generate Figure 3 (automaton compression & IC_3 census).'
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
