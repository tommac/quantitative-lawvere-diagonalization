# Quantitative Lawvere Diagonalization: Orbit-Capacity Minimax Laws, Automorphism Collapse, and Bounded-Collision Self-Reference

**Tom Maciejewski** · Preprint, 2026 · [Read the paper (PDF)](paper.pdf) · [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25213784.svg)](https://doi.org/10.5281/zenodo.25213784)

## Abstract

Lawvere's 1969 fixed-point theorem unifies Cantor's diagonal argument, Russell's paradox, and Turing–Godel self-reference: if $\Phi : A \to Y^A$ is weakly point-surjective, every endomorphism $\tau : Y \to Y$ admits a fixed point. On finite sets $|A| = n \ge 1$ and $|Y| = q \ge 2$, fixed-point-free maps $\tau$ force positive Hamming representation error, yet single-diagonalization $h(x) = \tau(\Phi(x)(x))$ certifies defect only $1$ out of $n$. We determine the exact quantitative power of generalized Lawvere diagonalization $h_{\tau,g}(x) = \tau(\Phi(g(x))(x))$ as $g$ varies over subfamilies of $\operatorname{End}(A)$. First, across all $n!$ automorphisms $g \in \operatorname{Aut}(A)$, an explicit majority-escape matrix traps the worst-case Hamming defect at $1$ for every $n \ge 1$, $q \ge 2$, and fixed-point-free $\tau$. Second, full endomap self-reference $g \in \operatorname{End}(A)$ restores coding-theoretic capacity: the endomap-diagonal defect $D_{\mathrm{End}}(E,\tau)$ equals the Hamming covering radius $R_{\mathrm{cov}}(E)$ pointwise for all $E \in Y^{n \times n}$ if and only if $\tau$ is a transitive $q$-cycle or $n < m_{\min}(\tau)$, where $m_{\min}(\tau)$ is the minimum cycle length of $\tau$; across all $E \in Y^{n \times n}$ and arbitrary endomorphisms $\tau : Y \to Y$, $\min_E D_{\mathrm{End}}(E,\tau) = R^*(n, m_{\min}(\tau))$. Third, for $k$-to-$1$ bounded-collision maps $\mathcal{G}_k(A)$, we prove $\min_E D_{\mathcal{G}_k}(E,\tau) \le \min(k, R^*(n, m_{\min}(\tau)))$, prove exact equality $\min_E D_{\mathcal{G}_k}(E,\tau) = k$ when $m_{\min}(\tau) > n$, establish binary Hall-capacity saturation for $k \ge n - R_{\mathrm{cov}}(E)$, and formulate two open conjectures for $2 \le m_{\min}(\tau) \le n$. Core theorems and conjecture benchmarks are machine-checked in Lean 4.35.0.

## What was done

- Automorphism Collapse (Theorem 5(1)-(2)): proves that across all n! permutations g in Aut(A), an explicit majority-escape matrix traps the worst-case Hamming defect of generalized Lawvere diagonalization h_{tau, g}(x) = tau(E(g(x), x)) at 1 for every n >= 1, q >= 2, and fixed-point-free tau : Y -> Y.
- Pointwise Lawvere-Covering Equivalence and Orbit-Capacity Minimax Law (Theorems 3-4): proves D_End(E, tau) = R_cov(E) for all E in Y^(n x n) iff m_min(tau) = q or n < m_min(tau), exhibits the explicit n - ceil(n / m_min(tau)) < n invariant-subspace drop when m_min(tau) < q and n >= m_min(tau), and establishes min_E D_End(E, tau) = R*(n, m_min(tau)) for arbitrary endomorphisms tau.
- Bounded-Collision Sub-Cycle and Hall-Capacity Laws (Theorem 5(3)-(4)) & Open Conjectures 6-7: proves min_E D_{G_k}(E, tau) = k throughout m_min(tau) > n, proves binary Hall-capacity saturation for k >= n - R_cov(E), and tests Conjectures 6-7 exhaustively through all 52,360 symmetry-reduced 5-row binary codes.
- Zero-dependency Lean 4.35.0 formalization (`anc/lean/`, package `LawvereQuant`, 22 audited theorems, core `Init` only, zero custom axioms) with `#print axioms` audit (`AxiomAudit-output.txt`) and standalone stdlib Python 3 verifier (`anc/verify.py`).

## Contents

| File | What it is |
|---|---|
| [`paper.pdf`](paper.pdf) | The paper (10 pages) |
| [`paper.tex`](paper.tex) | Its LaTeX source |
| [`anc/lean/`](anc/lean/) | Zero-dependency Lean 4.35.0 formalization (`LawvereQuant`, 22 audited theorems) and `#print axioms` audit (`AxiomAudit.lean`, `AxiomAudit-output.txt`). |
| [`anc/verify.py`](anc/verify.py) | Standalone Python 3 verification suite (standard library only; RuntimeError guards; ~11 seconds) checking pointwise covering equivalence, orbit-capacity minimax laws, automorphism collapse, sub-cycle bounded-fiber thresholds, and exhaustive n = 5 binary code searches. |
| [`anc/verification-output.txt`](anc/verification-output.txt) | What the scripts printed when this version was built |

## Checking the computations

```bash
python3 anc/verify.py
```

## Citing this paper

```bibtex
@misc{maciejewski2026lawvere,
  author = {Maciejewski, Tom},
  title  = {Quantitative {Lawvere} {Diagonalization}: {Orbit-Capacity} {Minimax} {Laws}, {Automorphism} {Collapse}, and {Bounded-Collision} {Self-Reference}},
  year   = {2026},
  note   = {Preprint},
  doi    = {10.5281/zenodo.25213784},
}
```

## Status

This is a preprint and has not been peer reviewed. If you find an error, please open an issue.

## License

The paper is licensed under [CC BY 4.0](LICENSE). The code in `anc/` is under the [MIT License](LICENSE-CODE).
