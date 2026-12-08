# Congruence Classes of Characteristic Polynomials of Complex Seidel Matrices and an Infinite Frobenius Law

Standalone Lean 4.36.0 formalization (`Init`-only, zero Mathlib, `50/50` choice-free theorems), AST-audited zero-float stdlib Python verification suite (`67,614` exact assertions), adversarial `pytest` suite, publication figures, and LaTeX manuscript for:

> **Lluís Eriksson**, *Congruence Classes of Characteristic Polynomials of Complex Seidel Matrices and an Infinite Frobenius Law* (2026).

## Main Theorems

For sufficiently large order $N \ge N_0(e)$ and every modulus exponent $e \ge 1$:

| Family | Order $N$ | Ring / Ideal | Exact Count $|\mathcal{C}_N|$ | Hidden Deficit |
|---|---|---|---|---|
| Odd prime $\mu_p$ (Theorem 1) | All $N$ | $\mathcal{O}_p^+/\mathfrak{p}_+^e$ | $p^{(e-1)^2}$ | $0$ |
| Gaussian $\mu_4$ (Theorem 4) | Even $N$ | $\mathbb{Z}/2^e\mathbb{Z}$ | $2^{(e-2)(e-1)}$ ($e \ge 2$) | $0$ |
| Gaussian $\mu_4$ (Theorems 2 & 3) | Odd $N$ | $\mathbb{Z}/2^e\mathbb{Z}$ | $2^{(e-1)^2 - \lfloor(e-2)/2\rfloor}$ ($e \ge 2$) | $\lfloor(e-2)/2\rfloor$ |

- **Infinite Frobenius Law (Theorem 2):** For every odd $N$ and every $A \in \mathcal{S}_N(\mu_4)$, the normalized parity bits $b_j = (c_j/2^{\lfloor j/2\rfloor}) \bmod 2$ depend solely on the simple graph $G$ of $\pm i$-edges and satisfy $y A(y) B(y) = E(y) + P(y) + 1 \pmod 2$ in $\mathbb{F}_2[[y]]$ (proved via Cayley's Pfaffian minor theorem and a symmetric-difference matching involution).
- **Finite-$N$ Non-Power-of-2 Anomaly (Corollary 4.1):** Degree truncation ($b_{11} = 0$) forces $|\mathcal{C}_7(\mu_4, 16)| = 128$ and $|\mathcal{C}_9(\mu_4, 16)| = 192 = 3 \cdot 2^6$.
- **All-$k$ Complex Trace Towers (Theorem 5)** & **50% Frobenius Spectral Elimination for $\mu_4$ Equiangular Lines at $\alpha = 1/\sqrt{5}$ (Theorem 6)** for all even $d = 2t \ge 4$, $N = 2d - 3$.

## Reproducibility

```bash
# 1. Exact zero-float stdlib Python verification + adversarial pytest
python3 scripts/verify_congruences.py
pytest -q tests/test_verify.py

# 2. Standalone Lean 4.36.0 build + axiom audit (0 sorryAx, 0 Classical.choice)
cd lean
lake build ComplexSeidelCongruences
lake env lean AuditAxioms.lean
```

## License

MIT License (see `LICENSE`).
