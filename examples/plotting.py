"""Draw the two convergence plots, with a table of costs to the right."""

from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np

PLOTS = Path(__file__).parent / "plots"
PROJECTION = r"$\mathcal{P}_{\mathcal{C}}(x)$"
FOOTNOTE = (
    "Reached once the relative violation and the\n"
    "relative error to the optimal value $p^\\star$ both\n"
    "stay at or below the tolerance.\n"
    "Times include setup. The cost of a step\n"
    "differs between solvers, so compare times."
)


def _uses(solver):
    return f"{'with' if solver.uses_projection else 'w/o'} {PROJECTION}"


def _plot_curves(ax, title, solvers, curves):
    for solver in solvers:
        curve = curves[solver.name]
        # A log scale cannot show zero, so exact zeros are drawn at 1e-16.
        ax.semilogy(
            np.arange(1, len(curve) + 1),
            np.maximum(curve, 1e-16),
            color=solver.color,
            label=f"{solver.name} ({_uses(solver)})",
        )
    ax.set_title(title, fontsize=10)
    ax.set_xlabel("Iteration", color="#666666")
    ax.tick_params(colors="#666666", labelsize=8)
    ax.grid(color="#e7e7e7", linewidth=0.6)
    ax.spines[["top", "right"]].set_visible(False)
    ax.legend(frameon=False, fontsize=8.5)


def _cell(cost, problems):
    steps, seconds, reached = cost
    count = "" if reached == problems else f" ({reached}/{problems})"
    if not np.isfinite(steps):
        return "not reached" + count
    return f"{steps:.0f} steps\n{seconds:.2f} s{count}"


def _draw_table(ax, solvers, summaries, tolerances, problems):
    rows = [
        [f"$10^{{{int(np.log10(tolerance))}}}$"]
        + [_cell(summaries[solver.name].costs[i], problems) for solver in solvers]
        for i, tolerance in enumerate(tolerances)
    ]
    ax.axis("off")
    ax.set_title("Steps and time to reach a tolerance", fontsize=10)
    table = ax.table(
        cellText=rows,
        colLabels=["Tolerance", *(f"{s.name}\n({_uses(s)})" for s in solvers)],
        colWidths=[0.19, 0.27, 0.27, 0.27],
        cellLoc="center",
        bbox=[0, 0.28, 1, 0.67],
        edges="horizontal",
    )
    table.auto_set_font_size(False)
    table.set_fontsize(9)
    for (row, _), cell in table.get_celld().items():
        cell.set_edgecolor("#e7e7e7")
        if row == 0:
            cell.set_text_props(weight="bold", fontsize=8.5)
    ax.text(
        0.5, 0.09, FOOTNOTE, transform=ax.transAxes,
        ha="center", va="center", fontsize=8, color="#666666",
    )


def plot(title, violation_label, solvers, summaries, tolerances, problems, filename):
    fig, (violation_ax, error_ax, table_ax) = plt.subplots(
        1, 3, figsize=(15, 3.6), gridspec_kw={"width_ratios": [1, 1, 1.15]}
    )
    _plot_curves(
        violation_ax,
        f"Relative constraint violation  {violation_label}",
        solvers,
        {name: summary.violation for name, summary in summaries.items()},
    )
    _plot_curves(
        error_ax,
        r"Relative objective error  $|\,\|x\|_1 - p^\star| \,/\, p^\star$",
        solvers,
        {name: summary.error for name, summary in summaries.items()},
    )
    _draw_table(table_ax, solvers, summaries, tolerances, problems)
    fig.suptitle(title, fontsize=11)
    fig.tight_layout()
    PLOTS.mkdir(exist_ok=True)
    fig.savefig(PLOTS / filename, dpi=160)
    plt.close(fig)
    print(f"Saved plots/{filename}")
