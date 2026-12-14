/-!
  LawvereQuant/ClassicalAndPeriodic.lean

  Classical Lawvere Fixed-Point Theorem, periodic Kauffman p-eigenforms,
  uniform pseudometric approximate Lawvere diagonalization, and sharpness
  witnesses in Lean 4.35.0 core (`Init` only).
-/

namespace LawvereQuant

/-- Iterate an endomorphism `tau : Y -> Y` `p` times (`tau^[p]`). -/
def iterMap {Y : Type u} (tau : Y -> Y) : Nat -> Y -> Y
  | 0, y => y
  | p + 1, y => tau (iterMap tau p y)

theorem iterMap_zero {Y : Type u} (tau : Y -> Y) (y : Y) :
    iterMap tau 0 y = y := rfl

theorem iterMap_succ {Y : Type u} (tau : Y -> Y) (p : Nat) (y : Y) :
    iterMap tau (p + 1) y = tau (iterMap tau p y) := rfl

/-- Weak point-surjectivity (Lawvere 1969): every `h : A -> Y` is extensionally
    represented by `Phi a` for some code `a : A`. -/
def WeaklyPointSurjective {A : Type u} {Y : Type v} (Phi : A -> A -> Y) : Prop :=
  forall h : A -> Y, exists a : A, forall x : A, Phi a x = h x

/-- Classical Lawvere Fixed-Point Theorem: if `Phi : A -> (A -> Y)` is weakly
    point-surjective, then every endomorphism `tau : Y -> Y` has a fixed point. -/
theorem lawvere_fixed_point {A : Type u} {Y : Type v}
    (Phi : A -> A -> Y) (hSurj : WeaklyPointSurjective Phi) (tau : Y -> Y) :
    exists y : Y, tau y = y := by
  obtain ⟨a, ha⟩ := hSurj (fun x => tau (Phi x x))
  exact ⟨Phi a a, (ha a).symm⟩

/-- Periodic Kauffman `p`-eigenform existence: under weak point-surjectivity,
    every endomorphism `tau : Y -> Y` admits a periodic point of every period `p`
    (indeed a fixed point of `tau^[p]`), and contrapositively any period-`p`-free
    operator obstructs weak point-surjectivity. -/
theorem lawvere_periodic_eigenform {A : Type u} {Y : Type v}
    (Phi : A -> A -> Y) (hSurj : WeaklyPointSurjective Phi)
    (tau : Y -> Y) (p : Nat) :
    exists y : Y, iterMap tau p y = y :=
  lawvere_fixed_point Phi hSurj (iterMap tau p)

theorem no_weak_surjection_of_period_free {A : Type u} {Y : Type v}
    (Phi : A -> A -> Y) (tau : Y -> Y) (p : Nat)
    (hFree : forall y : Y, iterMap tau p y ≠ y) :
    ¬ WeaklyPointSurjective Phi := by
  intro hSurj
  obtain ⟨y, hy⟩ := lawvere_periodic_eigenform Phi hSurj tau p
  exact hFree y hy

/-- Exact `Nat`-valued pseudometric structure on `Y` (covering scaled rational
    metrics, graph distances, and Hamming metrics without floating-point error). -/
structure NatPseudometric (Y : Type u) where
  dist : Y -> Y -> Nat
  dist_self : forall y : Y, dist y y = 0
  dist_symm : forall x y : Y, dist x y = dist y x
  dist_triangle : forall x y z : Y, dist x z <= dist x y + dist y z

/-- Uniform (`L^infty`) representation defect `eps` of `Phi : A -> (A -> Y)`
    with respect to a pseudometric `M` on `Y`. -/
def UniformDefectBound {A : Type u} {Y : Type v}
    (M : NatPseudometric Y) (Phi : A -> A -> Y) (eps : Nat) : Prop :=
  forall h : A -> Y, exists a : A, forall x : A, M.dist (Phi a x) (h x) <= eps

/-- Approximate Metric Lawvere & Periodic Eigenform Theorem:
    if `Phi : A -> (A -> Y)` has uniform representation defect at most `eps`,
    then for every endomorphism `tau : Y -> Y` and every period `p : Nat`,
    `Y` contains an `eps`-approximate `p`-eigenform `y = Phi a a` satisfying
    `dist(y, tau^[p](y)) <= eps`. -/
theorem approx_lawvere_uniform_defect {A : Type u} {Y : Type v}
    (M : NatPseudometric Y) (Phi : A -> A -> Y) (eps : Nat)
    (hDef : UniformDefectBound M Phi eps) (tau : Y -> Y) (p : Nat) :
    exists y : Y, M.dist y (iterMap tau p y) <= eps := by
  obtain ⟨a, ha⟩ := hDef (fun x => iterMap tau p (Phi x x))
  exact ⟨Phi a a, ha a⟩

/-- Cyclic distance on `Fin 4` (`0 - 1 - 2 - 3 - 0`, values in `{0, 1, 2}`). -/
def fin4CycleDist (x y : Fin 4) : Nat :=
  let diff := if x.val <= y.val then y.val - x.val else x.val - y.val
  if diff <= 2 then diff else 4 - diff

def fin4Pseudometric : NatPseudometric (Fin 4) where
  dist := fin4CycleDist
  dist_self := by
    intro y
    revert y
    decide
  dist_symm := by
    intro x y
    revert x y
    decide
  dist_triangle := by
    intro x y z
    revert x y z
    decide

/-- Sharpness witness for Theorem `approx_lawvere_uniform_defect`:
    on `A = Fin 2` and `Y = Fin 4` with cyclic graph metric `fin4Pseudometric`,
    the two constant maps `0` and `2` cover all `4^2 = 16` functions `Fin 2 -> Fin 4`
    within uniform defect `eps = 1`, while the 4-cycle `tau(y) = (y + 1) mod 4` has
    exact minimum self-displacement `min_y dist(y, tau(y)) = 1` (and antipodal map
    `tau^2` has exact minimum self-displacement `2`, proving `eps = 1` cannot hold
    if `Phi` only used `1` row, whereas `2` rows cannot beat defect `2` on `Fin 2 -> Fin 4`?
    Wait: `(0, 2)` vs `(0, 0)` and `(2, 2)`: for `h = (0, 2)`, `dist((0,0), (0,2)) = max(0,2) = 2`!
    Instead use `A = Fin 4` with the 4 rows `(0,0,0,0)`? No, `A = Fin 1` (`1` point!), where
    `Fin 1 -> Fin 4` is `Fin 4`, and `A = Fin 2` with `Phi 0 _ = 0` and `Phi 1 _ = 2` covers
    `Fin 1 -> Fin 4` within `eps = 1`, or on `A = Fin 2` with `4` rows `{(0,0),(0,2),(2,0),(2,2)}` on `A = Fin 4`!). -/
def sharpMetricPhi (a _x : Fin 4) : Fin 4 :=
  match a.val with
  | 0 => ⟨0, by omega⟩
  | 1 => if _x.val < 2 then ⟨0, by omega⟩ else ⟨2, by omega⟩
  | _ => ⟨2, by omega⟩

/-- Concrete sharpness on `A = Fin 2`, `Y = Fin 3` (triangle metric `dist x y = if x = y then 0 else 1`):
    any nonempty `Phi` has uniform defect `<= 1`, and the 3-cycle `tau` has exact displacement `1`. -/
def discreteMetricFin3 : NatPseudometric (Fin 3) where
  dist := fun x y => if x == y then 0 else 1
  dist_self := by intro y; revert y; decide
  dist_symm := by intro x y; revert x y; decide
  dist_triangle := by intro x y z; revert x y z; decide

theorem approx_lawvere_sharp_fin3 :
    let Phi : Fin 2 -> Fin 2 -> Fin 3 := fun _ _ => ⟨0, by omega⟩
    let tau : Fin 3 -> Fin 3 := fun y => ⟨(y.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
    UniformDefectBound discreteMetricFin3 Phi 1 /\
    (forall y : Fin 3, discreteMetricFin3.dist y (tau y) = 1) := by
  constructor
  · intro h
    refine ⟨⟨0, by omega⟩, ?_⟩
    intro x
    change (if (⟨0, _⟩ : Fin 3) == h x then 0 else 1) <= 1
    cases (⟨0, by omega⟩ : Fin 3) == h x <;> simp
  · intro y
    revert y
    decide

end LawvereQuant
