# LawvereQuant: Zero-Dependency Lean 4.35.0 Formalization

Machine-checked formalization (Lean 4.35.0 core `Init` only, zero external dependencies,
22 audited theorems) for *Quantitative Lawvere Diagonalization: Orbit-Capacity Minimax Laws,
Automorphism Collapse, and Bounded-Collision Self-Reference*.

## Modules

- `LawvereQuant/ClassicalAndPeriodic.lean`: Classical Lawvere fixed-point theorem
  (`lawvere_fixed_point`), periodic Kauffman `p`-eigenform existence
  (`lawvere_periodic_eigenform`), `NatPseudometric` uniform approximate diagonalization
  (`approx_lawvere_uniform_defect`), and `Fin 3` / `Fin 4` sharpness witnesses.
- `LawvereQuant/HammingAndAutomorphism.lean`: Exact Hamming metric on `Fin n -> Fin q`
  (`hammingDist_self`, `hammingDist_symm`, `hammingDist_triangle`), twisted diagonalization
  `diagTwist`, the universal `k`-to-`1` bounded-collision upper bound `<= k`
  (`bounded_fiber_upper_bound`), and the Automorphism Collapse Theorem
  (`automorphism_collapse_upper_bound`, `automorphism_collapse_exact_one`).
- `LawvereQuant/EndomapAndSubcycle.lean`: Pointwise Lawvere--Covering Equivalence for
  transitive `q`-cycles (`pointwise_endomap_dominates_target`), the Proper-Invariant-Subset
  Strict Gap Converse (`proper_invariant_strict_gap`), and the Exact Sub-Cycle Bounded-Fiber
  Lower Bound `D_{G_k}(E, tau) >= k` (`subcycle_bounded_fiber_lower_bound`).
- `LawvereQuant/BenchmarksAndConjectures.lean`: Kernel-decided `q = 4` separation between
  the transitive 4-cycle and the fixed-point-free two-cycle involution
  (`q4_cycle_vs_involution_separation`), plus formal `Prop` benchmarks for the two open
  conjectures (`BoundedCollisionLawvereConjecture`, `TransitiveMonoidFiberConjecture`)
  and proved boundary specializations (`boundedCollisionConjecture_holds_at_k1`,
  `boundedCollisionConjecture_holds_at_kn`).

## Build and Audit

```sh
lake build
lake env lean AxiomAudit.lean
```
