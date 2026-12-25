#!/usr/bin/env python3
"""Generate Figure 2: Structural diagrams of extremal T10 and non-overfull T13.

Panel (a): T10 AAABBAABBB interleaving of two V5 copies, 6 backward arcs,
  hyperbolic-plane labelling, and pure-kernel Lean 4 invariants (including
  tmr = 2, Property Z, algebraic StarProp, and IsOverfull).
Panel (b): T13 18-backward-arc adjacency matrix showing T10 < U12 < T13 and
  pure-kernel Lean 4 certification (T13Critical.lean).
"""

# Standard Library
import argparse
import pathlib

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt
import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
DEFAULT_PNG = HERE.joinpath('t10_and_t13_structure.png')
DEFAULT_OUT = HERE.joinpath('t10_and_t13_structure.out')

T10_BACK = ((5, 0), (5, 1), (6, 1), (8, 3), (8, 4), (9, 4))
T13_BACK = (
    (5, 0), (5, 1), (6, 1), (10, 2), (11, 2), (8, 3),
    (11, 3), (8, 4), (9, 4), (11, 4), (11, 5), (11, 6),
    (10, 8), (11, 8), (12, 8), (10, 9), (11, 9), (12, 9),
)
COPY_A = {0, 1, 2, 5, 6}
OUT_DEGS_T10 = (8, 6, 7, 5, 3, 6, 4, 2, 3, 1)


def draw_t10_panel(ax):
    """Draw Panel (a): linear layout of T10 with zero label collisions."""
    ax.set_xlim(-0.7, 9.7)
    ax.set_ylim(-2.65, 2.55)
    ax.axis('off')
    ax.set_title(
        '(a) Extremal 3-Critical $T_{10}$: '
        'AAABBAABBB Merge of Two $V_5$ Copies',
        fontsize=11.0, fontweight='bold', color='#0F2233', pad=8,
    )

    # Forward baseline arrow
    ax.annotate(
        '', xy=(9.48, 0.0), xytext=(-0.48, 0.0),
        arrowprops=dict(arrowstyle='-|>', color='#CBD5E1', lw=2.0),
        zorder=1,
    )

    # Hyperbolic-plane label regions
    box_a = mpatches.FancyBboxPatch(
        (1.56, -0.66), 2.88, 1.32,
        boxstyle='round,pad=0.04,rounding_size=0.14',
        facecolor='#FEF3C7', edgecolor='#D97706', linewidth=1.35,
        linestyle='--', zorder=1,
    )
    box_b = mpatches.FancyBboxPatch(
        (4.56, -0.66), 2.88, 1.32,
        boxstyle='round,pad=0.04,rounding_size=0.14',
        facecolor='#E0E7FF', edgecolor='#4F46E5', linewidth=1.35,
        linestyle='--', zorder=1,
    )
    ax.add_patch(box_a)
    ax.add_patch(box_b)
    ax.text(
        2.9, -0.94, 'Label $a = e_1 + e_2$',
        fontsize=8.8, fontweight='bold', color='#92400E',
        ha='center', va='top',
    )
    ax.text(
        6.1, -0.94, 'Label $b = e_2 + e_3$',
        fontsize=8.8, fontweight='bold', color='#3730A3',
        ha='center', va='top',
    )

    # Vertex nodes (aspect-matched circles)
    for v in range(10):
        is_a = v in COPY_A
        fc = '#1D4ED8' if is_a else '#0F766E'
        ec = '#1E3A8A' if is_a else '#115E59'
        circ = mpatches.Ellipse(
            (v, 0.0), width=0.68, height=0.58,
            facecolor=fc, edgecolor=ec, lw=1.6, zorder=4,
        )
        ax.add_patch(circ)
        ax.text(
            v, 0.0, str(v), color='white', fontsize=10.0, fontweight='bold',
            ha='center', va='center', zorder=5,
        )
        tag = f'A ({OUT_DEGS_T10[v]})' if is_a else f'B ({OUT_DEGS_T10[v]})'
        ax.text(
            v, -0.43, tag, color=ec, fontsize=7.8, fontweight='bold',
            ha='center', va='top', zorder=5,
        )

    # Backward arcs with labels anchored right on each arc crest
    arc_specs = [
        (5, 0, '#DC2626', 0.44, 1.55, 1.07),
        (5, 1, '#B91C1C', 0.34, 2.75, 0.86),
        (6, 1, '#DC2626', 0.50, 3.35, 1.32),
        (8, 3, '#EA580C', 0.48, 5.75, 1.30),
        (8, 4, '#C2410C', 0.34, 6.20, 0.86),
        (9, 4, '#EA580C', 0.45, 7.50, 1.09),
    ]
    for src, dst, col, rad, lx, ly in arc_specs:
        ax.annotate(
            '', xy=(dst + 0.14, 0.30), xytext=(src - 0.14, 0.30),
            arrowprops=dict(
                arrowstyle='-|>,head_width=0.26,head_length=0.40',
                connectionstyle=f'arc3,rad={rad}',
                color=col, lw=2.0,
            ),
            zorder=3,
        )
        ax.text(
            lx, ly, f'{src}\u2192{dst}',
            fontsize=8.5, fontweight='bold', color=col,
            ha='center', va='center', zorder=6,
            bbox=dict(
                boxstyle='round,pad=0.16', facecolor='white',
                edgecolor=col, lw=0.95,
            ),
        )

    # Copy legend
    ax.text(
        1.95, 2.08, 'Copy A = {0, 1, 2, 5, 6} $\\cong V_5$ (3 red arcs)',
        fontsize=9.0, fontweight='bold', color='#1D4ED8', ha='center',
    )
    ax.text(
        7.10, 2.08, 'Copy B = {3, 4, 7, 8, 9} $\\cong V_5$ (3 orange arcs)',
        fontsize=9.0, fontweight='bold', color='#0F766E', ha='center',
    )
    ax.text(
        4.5, -1.32,
        'All other 39 of 45 arcs (every A\u2013B cross arc) run left '
        '\u2192 right; labels show copy & out-degree.',
        fontsize=8.3, style='italic', color='#475569', ha='center',
    )

    # Pure-kernel Lean 4 invariants box (updated with R22JoinLowerBound.lean!)
    inv_box = mpatches.FancyBboxPatch(
        (-0.55, -2.52), 10.10, 1.00,
        boxstyle='round,pad=0.05,rounding_size=0.14',
        facecolor='#ECFDF5', edgecolor='#15803D', lw=1.3, zorder=2,
    )
    ax.add_patch(inv_box)
    ax.text(
        4.5, -1.65,
        'Verified Invariants of $T_{10}$ (Lean 4 Pure Kernel):',
        fontsize=8.9, fontweight='bold', color='#14532D', ha='center',
    )
    ax.text(
        4.5, -2.00,
        'inv = 3, inv($T_{10}-v$) = 2 ($\\forall v$), '
        'tmr = 2, Property Z, certificate (*), overfull,',
        fontsize=8.5, color='#1A242F', ha='center',
    )
    ax.text(
        4.5, -2.33,
        'scores (1, 2, 3, 3, 4, 5, 6, 6, 7, 8), '
        '|Aut($T_{10}$)| = 1, prime, min feedback arc set fas = 6.',
        fontsize=8.5, color='#1A242F', ha='center',
    )


def draw_t13_panel(ax):
    """Draw Panel (b): T13 backward-arc matrix highlighting T10 < U12 < T13."""
    n = 13
    grid = np.zeros((n, n, 3), dtype=float)
    for r in range(n):
        for c in range(n):
            if r == c:
                grid[r, c] = (0.89, 0.91, 0.94)
            elif r > c:
                grid[r, c] = (0.95, 0.97, 0.99)
            else:
                grid[r, c] = (0.985, 0.990, 0.996)

    for src, dst in T13_BACK:
        if src < 10:
            grid[src, dst] = (0.86, 0.15, 0.15)  # T10 block
        elif src < 12:
            grid[src, dst] = (0.15, 0.39, 0.92)  # U12 vertices 10-11
        else:
            grid[src, dst] = (0.49, 0.23, 0.93)  # Vertex 12

    ax.imshow(grid, origin='upper', aspect='equal')
    for src, dst in T13_BACK:
        ax.text(
            dst, src, '\u2190', color='white', fontsize=8.8,
            fontweight='bold', ha='center', va='center',
        )

    # Grid lines
    ax.set_xticks(range(n))
    ax.set_yticks(range(n))
    ax.set_xticklabels([str(i) for i in range(n)], fontsize=8.8)
    ax.set_yticklabels([str(i) for i in range(n)], fontsize=8.8)
    ax.set_xticks(np.arange(-0.5, n, 1), minor=True)
    ax.set_yticks(np.arange(-0.5, n, 1), minor=True)
    ax.grid(which='minor', color='#CBD5E1', linestyle='-', linewidth=0.55)
    ax.tick_params(which='minor', bottom=False, left=False)

    # Highlight nested sub-blocks T10 (0..9) and U12 (0..11)
    ax.add_patch(mpatches.Rectangle(
        (-0.48, -0.48), 9.96, 9.96, fill=False,
        edgecolor='#B91C1C', lw=2.0, zorder=4,
    ))
    ax.add_patch(mpatches.Rectangle(
        (-0.48, -0.48), 11.96, 11.96, fill=False,
        edgecolor='#1D4ED8', lw=1.8, linestyle='--', zorder=4,
    ))

    ax.set_xlabel(
        'Head vertex $i$ (backward arcs $j \\to i$ in lower triangle)',
        fontsize=9.2, color='#1A242F', labelpad=5,
    )
    ax.set_ylabel('Tail vertex $j$', fontsize=9.2, color='#1A242F')
    ax.set_title(
        '(b) Non-Overfull 4-Critical $T_{13}$: '
        '18 Backward Arcs ($T_{10} \\subset U_{12} \\subset T_{13}$)',
        fontsize=11.0, fontweight='bold', color='#0F2233', pad=8,
    )

    handles = [
        mpatches.Patch(color='#DC2626', label='$T_{10}$ block 0..9 (6 arcs)'),
        mpatches.Patch(
            color='#2563EB',
            label='$U_{12}$ vertices 10\u201311 (10 arcs; tmr=2)',
        ),
        mpatches.Patch(
            color='#7C3AED',
            label='Vertex 12: 12\u21928, 12\u21929 (tmr 2\u21924)',
        ),
    ]
    ax.legend(
        handles=handles, loc='upper right', fontsize=8.4,
        frameon=True, facecolor='white', edgecolor='#94A3B8', framealpha=0.96,
    )

    ax.text(
        5.8, 14.55,
        'Lean 4 Kernel: inv = tmr = 4, inv($T_{13}-v$) = 3 ($\\forall v$),\n'
        'inv($C_3\\Rightarrow T_{13}$) = 5 (non-overfull), $m_4 \\geq 13$',
        fontsize=8.3, fontweight='bold', color='#1E3A8A',
        ha='center', va='center',
        bbox=dict(
            boxstyle='round,pad=0.28', facecolor='#EFF6FF',
            edgecolor='#2563EB', lw=1.1,
        ),
    )


def build_figure(png_path, out_path):
    """Render Figure 2 at 300 DPI and write deterministic .out receipt."""
    fig = plt.figure(figsize=(12.8, 5.9), dpi=300)
    gs = fig.add_gridspec(1, 2, width_ratios=[1.16, 1.0], wspace=0.14)
    ax_a = fig.add_subplot(gs[0, 0])
    ax_b = fig.add_subplot(gs[0, 1])
    draw_t10_panel(ax_a)
    draw_t13_panel(ax_b)
    fig.patch.set_facecolor('white')
    plt.subplots_adjust(left=0.025, right=0.985, top=0.91, bottom=0.165)
    fig.savefig(png_path, dpi=300, facecolor='white')
    plt.close(fig)

    receipt = '\n'.join([
        'FIGURE: t10_and_t13_structure.png',
        'DPI: 300',
        f'T10_BACK_ARCS: {len(T10_BACK)}',
        f'T13_BACK_ARCS: {len(T13_BACK)}',
        'T10_LEAN_MODULES: SmallCasesAndT10.lean + R22JoinLowerBound.lean',
        'T13_LEAN_MODULE: T13Critical.lean',
        'STATUS: OK',
    ]) + '\n'
    out_path.write_text(receipt, encoding='utf-8')


def build_parser():
    """Build CLI parser with single-letter aliases."""
    parser = argparse.ArgumentParser(
        description='Generate Figure 2 (T10 and T13 structure).'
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
