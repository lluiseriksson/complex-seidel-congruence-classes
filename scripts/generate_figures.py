#!/usr/bin/env python3
"""Generate publication-quality 300-DPI 2-panel figure for
'Congruence Classes of Characteristic Polynomials of Complex Seidel Matrices
 and an Infinite Frobenius Law'."""
import pathlib
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def main():
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.labelsize": 10,
        "axes.titlesize": 10.5,
        "legend.fontsize": 8.0,
        "xtick.labelsize": 8.8,
        "ytick.labelsize": 8.8,
        "axes.linewidth": 0.9,
        "savefig.dpi": 300,
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.45), gridspec_kw={"width_ratios": [1.15, 1.0]})
    fig.subplots_adjust(left=0.065, right=0.985, bottom=0.14, top=0.88, wspace=0.26)

    # --- PANEL (a): Log-base-p exponent growth vs modulus exponent e = 1..9 ---
    e = np.arange(1, 10)
    odd_prime = (e - 1) ** 2
    gauss_odd = np.array([0 if k < 2 else (k - 1) ** 2 - (k - 2) // 2 for k in e])
    gauss_even = np.array([0 if k < 2 else (k - 2) * (k - 1) for k in e])
    real_odd = np.array([0 if k < 3 else (k - 2) * (k - 3) // 2 + 1 for k in e])
    real_even = np.array([0 if k < 2 else (k - 2) * (k - 3) // 2 for k in e])

    ax1.fill_between(e, gauss_odd, odd_prime, color="#d95f02", alpha=0.18,
                     label=r"Frobenius deficit $\lfloor(e-2)/2\rfloor$")
    ax1.plot(e, odd_prime, "-o", color="#1b9e77", lw=2.0, ms=5.0,
             label=r"Odd prime $\mu_p$ (all $N$): $(e-1)^2$")
    ax1.plot(e, gauss_odd, "-s", color="#d95f02", lw=2.0, ms=5.0,
             label=r"Gaussian $\mu_4$ (odd $N$): $(e-1)^2 - \lfloor(e-2)/2\rfloor$")
    ax1.plot(e, gauss_even, "-^", color="#7570b3", lw=2.0, ms=5.2,
             label=r"Gaussian $\mu_4$ (even $N$): $(e-2)(e-1)$")
    ax1.plot(e, real_odd, "--D", color="#e7298a", lw=1.6, ms=4.2,
             label=r"Real $\mu_2$ (odd $N$, GYP): $\binom{e-2}{2}+1$")
    ax1.plot(e, real_even, ":v", color="#444444", lw=1.6, ms=4.2,
             label=r"Real $\mu_2$ (even $N$, GYP): $\binom{e-2}{2}$")

    # Annotate exact deficit at e = 8 (49 vs 46, deficit = 3) in clear lower-right whitespace
    ax1.annotate(
        "Deficit = 3 bits\n(b7, b11, b15 locked)",
        xy=(8.0, 47.0), xytext=(6.45, 22.0),
        fontsize=8.2, color="#a63603", fontweight="bold",
        arrowprops=dict(arrowstyle="->", color="#a63603", lw=1.15),
        bbox=dict(boxstyle="round,pad=0.28", fc="#fff7ec", ec="#d95f02", lw=0.85),
    )
    ax1.set_title(r"(a) Exact Congruence Exponent $\log_p |\mathcal{C}_N(\mu_q, \mathfrak{p}^e)|$", pad=8)
    ax1.set_xlabel(r"Modulus exponent $e$")
    ax1.set_ylabel(r"Exponent $\log_p |\mathcal{C}_N|$")
    ax1.set_xticks(e)
    ax1.set_ylim(-2.5, 68)
    ax1.grid(True, ls=":", alpha=0.45)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.95, edgecolor="#cccccc")

    # --- PANEL (b): Finite-N phase transition of |C_N(mu_4, 16)| for odd N = 3..15 ---
    Ns = np.array([3, 5, 7, 9, 11, 13, 15])
    counts = np.array([3, 31, 128, 192, 256, 256, 256])
    colors = ["#9ecae1", "#6baed6", "#3182bd", "#e6550d", "#31a354", "#31a354", "#31a354"]

    bars = ax2.bar(Ns, counts, width=1.25, color=colors, edgecolor="#222222", linewidth=0.85, zorder=3)
    ax2.axhline(256, color="#31a354", ls="--", lw=1.2, zorder=2)
    ax2.axhline(512, color="#888888", ls=":", lw=1.1, zorder=2)

    # Bar value labels
    for x, y in zip(Ns, counts):
        va_off = 9 if y < 250 else 9
        lbl = f"{y}" if x != 9 else "192\n(3 x 64)"
        weight = "bold" if x in (7, 9, 11) else "normal"
        col = "#b22222" if x == 9 else "#111111"
        ax2.text(x, y + va_off, lbl, ha="center", va="bottom", fontsize=8.3, fontweight=weight, color=col)

    # Clean annotations in clear whitespace (zero overlap with bar labels)
    ax2.text(15.6, 520, "Newton ceiling = 512 (2^9)", ha="right", va="bottom", fontsize=8.1, color="#555555")
    ax2.text(15.6, 302, "Frobenius ceiling = 256 (2^8)", ha="right", va="bottom", fontsize=8.1, color="#1b7837", fontweight="bold")

    ax2.annotate(
        "Non-power-of-2 anomaly:\nb11 = 0 locks b6 iff b3 = 0\n(12/32 bit patterns -> 192)",
        xy=(9.0, 245), xytext=(2.7, 365),
        fontsize=8.0, color="#992200",
        arrowprops=dict(arrowstyle="->", color="#992200", lw=1.1, connectionstyle="arc3,rad=-0.12"),
        bbox=dict(boxstyle="round,pad=0.3", fc="#fff5eb", ec="#e6550d", lw=0.85),
    )

    ax2.set_title(r"(b) Finite-$N$ Transition of $|\mathcal{C}_N(\mu_4, 16)|$ (odd $N$)", pad=8)
    ax2.set_xlabel(r"Matrix order $N$ (odd)")
    ax2.set_ylabel(r"Exact congruence classes mod $16$")
    ax2.set_xticks(Ns)
    ax2.set_ylim(0, 565)
    ax2.grid(True, axis="y", ls=":", alpha=0.45, zorder=0)

    out_dir = pathlib.Path(__file__).resolve().parent.parent.joinpath("figures")
    out_dir.mkdir(parents=True, exist_ok=True)
    pdf_path = out_dir.joinpath("congruence_growth_and_frobenius.pdf")
    png_path = out_dir.joinpath("congruence_growth_and_frobenius.png")
    fig.savefig(pdf_path, bbox_inches="tight")
    fig.savefig(png_path, dpi=300, bbox_inches="tight")
    print(f"FIGURES_WRITTEN: {pdf_path} and {png_path}")


if __name__ == "__main__":
    main()
