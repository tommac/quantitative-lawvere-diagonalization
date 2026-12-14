import LawvereQuant

/-!
  Run `lake env lean AxiomAudit.lean`.
  Every theorem below must report either `does not depend on any axioms` or a subset of
  Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

open LawvereQuant

-- Classical Lawvere, periodic Kauffman eigenforms, and pseudometric approximation
#print axioms lawvere_fixed_point
#print axioms lawvere_periodic_eigenform
#print axioms no_weak_surjection_of_period_free
#print axioms approx_lawvere_uniform_defect
#print axioms approx_lawvere_sharp_fin3

-- Hamming metric laws, bounded-collision upper bound, and Automorphism Collapse
#print axioms hammingDist_self
#print axioms hammingDist_symm
#print axioms hammingDist_triangle
#print axioms hammingDist_le_len
#print axioms boundedFiber_one_of_injective
#print axioms single_diag_defect_pos
#print axioms bounded_fiber_upper_bound
#print axioms automorphism_collapse_upper_bound
#print axioms automorphism_collapse_exact_one

-- Pointwise Lawvere-Covering Equivalence, Invariant-Subspace Gap, and Sub-Cycle Exact k
#print axioms pointwise_endomap_dominates_target
#print axioms proper_invariant_strict_gap
#print axioms prefixFiber_full_implies_all_eq
#print axioms subcycle_bounded_fiber_lower_bound

-- Finite kernel-certified separation and proved cases of BoundedCollisionLawvereConjecture
#print axioms q4_cycle_vs_involution_separation
#print axioms no_fixed_point_of_noProperInvariant
#print axioms boundedCollisionConjecture_holds_at_k1
#print axioms boundedCollisionConjecture_holds_at_kn
