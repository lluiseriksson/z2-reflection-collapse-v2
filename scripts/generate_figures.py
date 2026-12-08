"""Generate publication-quality vector figures for ARR-2026-223XBWQ8PQ8Z2RDS (v2)."""
from __future__ import annotations

import math
import pathlib
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

FIG_DIR = pathlib.Path(__file__).resolve().parent.parent / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "figure.dpi": 300,
})


def make_fig1() -> None:
    """Figure 1: Walsh-Hadamard extreme eigenvalues & Bond vs Site Reflection Phase Diagram."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.1))

    betas = np.linspace(-0.9, 0.9, 400)
    colors = {1: "#1f4e79", 2: "#2e7d32", 3: "#b25000", 4: "#7b1fa2"}
    for L in (1, 2, 3, 4):
        lmin = []
        for b in betas:
            if b >= 0:
                val = (2.0 * math.sinh(b)) ** L
            else:
                val = (2.0 ** L) * (math.cosh(b) ** (L - 1)) * math.sinh(b)
            # Normalize by 2^L cosh(beta)^L = lambda_max so all L sit cleanly on [-1, 1]
            lmax = (2.0 * math.cosh(b)) ** L
            lmin.append(val / lmax)
        ax1.plot(betas, lmin, label=rf"$L={L}$", color=colors[L], linewidth=1.9)

    ax1.axhline(0.0, color="#333333", linestyle="--", linewidth=0.9)
    ax1.axvline(0.0, color="#333333", linestyle=":", linewidth=1.0)
    ax1.axvspan(-0.9, 0.0, color="#fce8e6", alpha=0.55, label=r"Bond RP fails ($\beta<0$)")
    ax1.axvspan(0.0, 0.9, color="#e8f5e9", alpha=0.45, label=r"Bond & Site RP hold ($\beta\geq 0$)")
    ax1.set_xlim(-0.9, 0.9)
    ax1.set_ylim(-0.85, 0.85)
    ax1.set_xlabel(r"Temporal coupling $\beta$")
    ax1.set_ylabel(r"Normalized minimum eigenvalue $\lambda_{\min}(K)/\lambda_{\max}(K)$")
    ax1.set_title(r"(a) Exact normalized $\lambda_{\min}(K)$ across $L=1,\dots,4$")
    ax1.annotate(
        r"$\lambda_{\min}/\lambda_{\max} = \tanh\beta < 0$" + "\n" + r"(all $L\geq 1$, mult. $L$)",
        xy=(-0.45, math.tanh(-0.45)),
        xytext=(-0.86, -0.74),
        arrowprops=dict(arrowstyle="->", color="#9a1c1c", lw=0.9),
        fontsize=8.0,
        color="#7a1212",
    )
    ax1.annotate(
        r"$(\tanh\beta)^L \geq 0$" + "\n" + r"(rank-1 at $\beta=0$)",
        xy=(0.45, math.tanh(0.45) ** 2),
        xytext=(0.12, 0.52),
        arrowprops=dict(arrowstyle="->", color="#1b5e20", lw=0.9),
        fontsize=8.0,
        color="#1b5e20",
    )
    ax1.legend(loc="upper left", frameon=True, framealpha=0.9, ncol=2)

    # Panel (b): OS Hilbert-space dimensions dim H_site vs dim H_bond across L and beta regimes
    Ls = np.array([0, 1, 2, 3, 4])
    x = np.arange(len(Ls))
    width = 0.26
    dim_site = 2 ** Ls
    dim_bond_pos = 2 ** Ls
    dim_bond_zero = np.ones_like(Ls)

    ax2.bar(x - width, dim_site, width, color="#1f4e79", label=r"$\dim \mathcal{H}_{\mathrm{site}}$ (all $\beta\in\mathbb{R}$)")
    ax2.bar(x, dim_bond_pos, width, color="#2e7d32", label=r"$\dim \mathcal{H}_{\mathrm{bond}}$ ($\beta > 0$)")
    ax2.bar(x + width, dim_bond_zero, width, color="#c62828", label=r"$\dim \mathcal{H}_{\mathrm{bond}}$ ($\beta = 0$, rank-1 collapse)")

    for i, val in enumerate(dim_site):
        ax2.text(x[i] - width, val + 0.35, str(val), ha="center", va="bottom", fontsize=7.8)
        ax2.text(x[i] + width, 1 + 0.35, "1", ha="center", va="bottom", fontsize=7.8, color="#8e0000")

    ax2.set_xticks(x)
    ax2.set_xticklabels([rf"$L={L}$" for L in Ls])
    ax2.set_ylim(0, 19.5)
    ax2.set_xlabel(r"Spatial slice width $L$ ($|\Omega_L| = 2^L$)")
    ax2.set_ylabel(r"Reconstructed Hilbert-space dimension")
    ax2.set_title(r"(b) OS Quotient Dimensions & Critical $\beta=0$ Collapse")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.9)

    fig.tight_layout(pad=1.2)
    fig.savefig(FIG_DIR / "fig1_spectral_and_hilbert_dims.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    """Figure 2: Architectural comparison of Open Bond, Open Site, and Periodic Two-Boundary Collapse."""
    fig, ax = plt.subplots(figsize=(10.2, 3.6))
    ax.axis("off")
    ax.set_xlim(0, 10)
    ax.set_ylim(0, 3.6)

    def draw_row(y: float, title: str, nodes_left: list[str], nodes_right: list[str],
                 bridge_label: str, color: str, shared: bool = False, periodic: bool = False) -> None:
        ax.text(0.1, y + 0.38, title, fontsize=9.5, fontweight="bold", color=color, va="center")
        # Left half nodes
        lx = [0.6, 1.5, 2.4]
        for i, lbl in enumerate(nodes_left):
            circ = plt.Circle((lx[i], y - 0.12), 0.21, facecolor="#eef3f8", edgecolor=color, lw=1.4)
            ax.add_patch(circ)
            ax.text(lx[i], y - 0.12, lbl, ha="center", va="center", fontsize=8.0)
            if i < len(nodes_left) - 1:
                ax.plot([lx[i] + 0.21, lx[i + 1] - 0.21], [y - 0.12, y - 0.12], color="#555555", lw=1.3)

        if shared:
            # Shared middle slice at x=2.4
            ax.plot([2.4, 2.4], [y - 0.50, y + 0.24], color="#c62828", linestyle="--", lw=1.5)
            rx = [3.3, 4.2]
            ax.plot([2.4 + 0.21, rx[0] - 0.21], [y - 0.12, y - 0.12], color="#555555", lw=1.3)
            for i, lbl in enumerate(nodes_right):
                circ = plt.Circle((rx[i], y - 0.12), 0.21, facecolor="#fdf2f2", edgecolor=color, lw=1.4)
                ax.add_patch(circ)
                ax.text(rx[i], y - 0.12, lbl, ha="center", va="center", fontsize=8.0)
                if i < len(nodes_right) - 1:
                    ax.plot([rx[i] + 0.21, rx[i + 1] - 0.21], [y - 0.12, y - 0.12], color="#555555", lw=1.3)
        else:
            rx = [3.5, 4.4, 5.3]
            # Reflection plane between 2.4 and 3.5
            ax.plot([2.95, 2.95], [y - 0.50, y + 0.24], color="#c62828", linestyle="--", lw=1.5)
            ax.plot([2.4 + 0.21, rx[0] - 0.21], [y - 0.12, y - 0.12], color="#c62828", lw=2.0)
            for i, lbl in enumerate(nodes_right):
                circ = plt.Circle((rx[i], y - 0.12), 0.21, facecolor="#fdf2f2", edgecolor=color, lw=1.4)
                ax.add_patch(circ)
                ax.text(rx[i], y - 0.12, lbl, ha="center", va="center", fontsize=8.0)
                if i < len(nodes_right) - 1:
                    ax.plot([rx[i] + 0.21, rx[i + 1] - 0.21], [y - 0.12, y - 0.12], color="#555555", lw=1.3)
            if periodic:
                # Wrap-around arc from lx[0] to rx[-1]
                xs_arc = np.linspace(lx[0], rx[-1], 80)
                ys_arc = (y - 0.35) - 0.22 * np.sin(np.pi * (xs_arc - lx[0]) / (rx[-1] - lx[0]))
                ax.plot(xs_arc, ys_arc, color="#7b1fa2", lw=1.6, linestyle="-")
                ax.text(2.95, y - 0.68, r"wrap bond $K(a_0,b_0)$", ha="center", va="center", fontsize=7.5, color="#7b1fa2")

        # Arrow to collapsed formula box
        ax.annotate("", xy=(6.05, y - 0.12), xytext=(5.58, y - 0.12),
                    arrowprops=dict(arrowstyle="->", color=color, lw=1.5))
        ax.text(6.15, y - 0.12, bridge_label, ha="left", va="center", fontsize=8.3,
                bbox=dict(boxstyle="round,pad=0.32", facecolor="#fafafa", edgecolor=color, lw=1.0))

    draw_row(
        2.95,
        r"1. Open Bond Reflection ($N=2m+2$, disjoint halves)",
        [r"$a_0$", r"$\cdots$", r"$a_m$"],
        [r"$b_m$", r"$\cdots$", r"$b_0$"],
        r"$\langle \Phi_m F, K \Phi_m G\rangle = \langle \Phi_m F, \widetilde{T}\Phi_m G\rangle_{w^{-1}}$"
        + "\n" + r"PSD $\Leftrightarrow \beta \geq 0$ (for $L\geq 1$)",
        "#1f4e79",
    )
    draw_row(
        1.80,
        r"2. Open Site Reflection ($N=2m+1$, fibred product $a_m = b_m = \sigma$)",
        [r"$a_0$", r"$\cdots$", r"$\sigma$"],
        [r"$\cdots$", r"$b_0$"],
        r"$\sum_\sigma \overline{(\Phi_m F)(\sigma)}(\Phi_m G)(\sigma)/w(\sigma)$"
        + "\n" + r"PSD for ALL $\beta\in\mathbb{R}$ (uses $K=K^T$, $w>0$)",
        "#2e7d32",
        shared=True,
    )
    draw_row(
        0.72,
        r"3. Periodic Bond Reflection ($N=2m+2$, two crossing bonds)",
        [r"$a_0$", r"$\cdots$", r"$a_m$"],
        [r"$b_m$", r"$\cdots$", r"$b_0$"],
        r"$\langle \Phi^{\mathrm{per}}_m F, (K\otimes K)\Phi^{\mathrm{per}}_m G\rangle$"
        + "\n" + r"Single-bdry fails; $K\otimes K$ PSD $\Leftrightarrow \beta\geq 0$",
        "#7b1fa2",
        periodic=True,
    )

    fig.tight_layout(pad=0.5)
    fig.savefig(FIG_DIR / "fig2_reflection_geometries.pdf", bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    make_fig1()
    make_fig2()
    print("Generated fig1_spectral_and_hilbert_dims.pdf and fig2_reflection_geometries.pdf")


if __name__ == "__main__":
    main()
