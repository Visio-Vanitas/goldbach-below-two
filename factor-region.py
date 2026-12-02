"""Draw the ordered prime-factor region in Figure 1."""
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon

b = 0.699998
cross = (b / (1 + b), 1 / (1 + b))

plt.rcParams.update({"font.family": "serif", "mathtext.fontset": "stix", "font.size": 11,
                     "pdf.fonttype": 42, "axes.linewidth": 0.7})
fig, ax = plt.subplots(figsize=(5.1, 2.9))
fig.subplots_adjust(left=0.05, right=0.99, top=0.97, bottom=0.06)
ax.add_patch(Polygon([(0, 0), (0, 1), cross], facecolor="#edf3f5", edgecolor="none"))
ax.add_patch(Polygon([(0, 0), cross, (0.5, 0.5)], facecolor="#dbba9b", edgecolor="none"))
ax.plot([0, 0.5, 0], [1, 0.5, 0], color="#353d42", lw=1)
ax.plot([0, cross[0]], [0, cross[1]], color="#874719", lw=1.35)
ax.plot(*cross, marker="+", ms=9, mew=1.2, color="#362e29")
ax.annotate("", (0.62, 0), (-.005, 0), arrowprops={"arrowstyle": "->", "lw": .8})
ax.annotate("", (0, 1.10), (0, -.012), arrowprops={"arrowstyle": "->", "lw": .8})
ax.text(.64, -.012, r"$\log r\,/\,\log N$", va="center")
ax.text(-.014, 1.12, r"$\log q\,/\,\log N$", va="bottom")
ax.text(-.012, -.031, "$0$", ha="right", va="top")
ax.text(.18, .855, "$rq=N$", rotation=-22)
ax.text(.14, .56, r"$r<q^b$", ha="center", color="#36454d")
ax.annotate(r"$r=q^b$", xy=(.28,.28/b), xytext=(.09,.31),
            arrowprops={"arrowstyle":"-", "lw":.7, "color":"#874719"}, color="#68391b")
ax.annotate(r"$q^b<r\leq q$", xy=(.34,.395), xytext=(.51,.29),
            arrowprops={"arrowstyle":"-", "lw":.7, "color":"#593e28"})
ax.text(.50, .425, "$r=q$", ha="left")
ax.set(xlim=(-.045,.82), ylim=(-.09,1.24))
ax.axis("off")
fig.savefig(Path(__file__).with_name("factor-region.pdf"), bbox_inches="tight", pad_inches=.02)
