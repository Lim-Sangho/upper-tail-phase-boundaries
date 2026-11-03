"""Draw a conceptual cost diagram, with no computed phase-boundary data."""
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

plt.rcParams.update({
    "font.family": "serif", "mathtext.fontset": "cm",
    "font.size": 11, "pdf.fonttype": 42, "svg.fonttype": "none",
})
fig, axes = plt.subplots(1, 2, figsize=(9, 3.65))
fig.subplots_adjust(left=.075, right=.98, bottom=.19, top=.83, wspace=.28)
x = np.linspace(0, 3.4, 500)
blue, red, gray = "#235789", "#A33D32", "#616161"

for ax in axes:
    ax.set(xlim=(-.10, 3.55), ylim=(-.10, 3.70), xticks=[], yticks=[])
    for spine in ax.spines.values():
        spine.set_visible(False)
    ax.annotate("", (3.5, 0), (0, 0),
                arrowprops={"arrowstyle": "->", "color": "black", "lw": .8})
    ax.annotate("", (0, 3.65), (0, 0),
                arrowprops={"arrowstyle": "->", "color": "black", "lw": .8})
    ax.set_xlabel(r"Edge-density deficit $a=r-e(W)$", labelpad=8)
    ax.text(-.06, 3.66, r"$I_r(W)$", ha="right", va="center")
    ax.scatter([0], [0], color="black", s=15, zorder=5)
    ax.text(-.04, -.08, r"$0$", ha="right", va="top")

axes[0].set_title(r"(a) Equal cost ratios", pad=15)
axes[0].plot(x, .65*x + .13*x*x, color=blue, lw=2)
axes[0].plot(x, .65*x, color=gray, lw=1.4, ls="--")
axes[0].text(1.05, .48, r"Slope $\kappa_H=\kappa_H^*$", color=gray)
axes[0].text(.8, 2.72, "Schematic cost profile", color=blue)

a0, global_slope, local_slope = 2.4, .65, 1.30
cost = global_slope*x + (local_slope-global_slope)/a0**2*x*(x-a0)**2
axes[1].set_title(r"(b) A strict gap", pad=15)
axes[1].plot(x, cost, color=blue, lw=2)
axes[1].plot(x, global_slope*x, color=gray, lw=1.4, ls="--")
axes[1].plot(x[x<2.3], local_slope*x[x<2.3], color=red, lw=1.2, ls=":")
axes[1].text(.28, 2.2, r"Local slope $\kappa_H^*$", color=red)
axes[1].text(1.55, .63, r"Slope $\kappa_H$", color=gray)
axes[1].scatter([a0], [global_slope*a0], color=blue, s=28, zorder=6)
axes[1].annotate(r"Boundary minimizer $W_0$",
                 (a0, global_slope*a0), (1.20, 3.05),
                 arrowprops={"arrowstyle": "->", "color": blue, "lw": .9},
                 color=blue, ha="left", va="center")
axes[1].plot([a0,a0], [0,global_slope*a0], color=gray, lw=.7, ls=":")
axes[1].text(a0, -.10, r"$a_0>0$", ha="center", va="top")

out = Path(__file__).resolve().parent
fig.savefig(out / "cost_geometry.pdf", bbox_inches="tight")
fig.savefig(out / "cost_geometry.png", dpi=160, bbox_inches="tight")
plt.close(fig)
