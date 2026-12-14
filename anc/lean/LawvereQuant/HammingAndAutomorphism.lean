/-!
  LawvereQuant/HammingAndAutomorphism.lean

  Exact Hamming geometry on `Fin n -> Fin q`, twisted Lawvere diagonalization
  `diagTwist E tau g x = tau (E (g x) x)`, the Automorphism Collapse Theorem
  (all `n!` bijections collapse to Hamming defect `<= 1` on the majority-escape
  evaluation matrix), and the universal bounded-collision upper bound `<= k`
  for `k`-to-`1` endomaps.
-/

namespace LawvereQuant

/-- Count how many indices `x : Fin n` satisfy a boolean predicate `P x`. -/
def countPred : (n : Nat) -> (Fin n -> Bool) -> Nat
  | 0, _ => 0
  | m + 1, P => (if P ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0) + countPred m (fun i => P i.succ)

theorem countPred_le_len : forall (n : Nat) (P : Fin n -> Bool), countPred n P <= n
  | 0, _ => Nat.le_refl 0
  | m + 1, P => by
    simp only [countPred]
    have ih := countPred_le_len m (fun i => P i.succ)
    cases P ⟨0, Nat.zero_lt_succ m⟩ <;> simp <;> omega

theorem countPred_mono : forall (n : Nat) (P Q : Fin n -> Bool),
    (forall x : Fin n, P x = true -> Q x = true) ->
    countPred n P <= countPred n Q
  | 0, _, _, _ => Nat.le_refl 0
  | m + 1, P, Q, hPQ => by
    simp only [countPred]
    have ih := countPred_mono m (fun i => P i.succ) (fun i => Q i.succ)
      (fun i hi => hPQ i.succ hi)
    have h0 := hPQ ⟨0, Nat.zero_lt_succ m⟩
    cases hP0 : P ⟨0, Nat.zero_lt_succ m⟩ <;> cases hQ0 : Q ⟨0, Nat.zero_lt_succ m⟩
    · simp; omega
    · simp; omega
    · exfalso
      have := h0 hP0
      rw [hQ0] at this
      contradiction
    · simp; omega

theorem countPred_eq_zero_of_false : forall (n : Nat) (P : Fin n -> Bool),
    (forall x : Fin n, P x = false) -> countPred n P = 0
  | 0, _, _ => rfl
  | m + 1, P, hFalse => by
    simp only [countPred]
    have h0 := hFalse ⟨0, Nat.zero_lt_succ m⟩
    have ih := countPred_eq_zero_of_false m (fun i => P i.succ) (fun i => hFalse i.succ)
    rw [h0, ih]
    rfl

theorem countPred_eq_len_of_true : forall (n : Nat) (P : Fin n -> Bool),
    (forall x : Fin n, P x = true) -> countPred n P = n
  | 0, _, _ => rfl
  | m + 1, P, hTrue => by
    simp only [countPred]
    have h0 := hTrue ⟨0, Nat.zero_lt_succ m⟩
    have ih := countPred_eq_len_of_true m (fun i => P i.succ) (fun i => hTrue i.succ)
    rw [h0, ih]
    simp; omega

theorem countPred_pos_of_exists : forall (n : Nat) (P : Fin n -> Bool) (x : Fin n),
    P x = true -> 1 <= countPred n P
  | 0, _, x, _ => Fin.elim0 x
  | m + 1, P, ⟨0, _⟩, hx => by
    simp only [countPred]
    rw [hx]
    simp
  | m + 1, P, ⟨k + 1, hk⟩, hx => by
    simp only [countPred]
    have ih := countPred_pos_of_exists m (fun i => P i.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hx
    cases P ⟨0, Nat.zero_lt_succ m⟩ <;> simp <;> omega

theorem countPred_lt_len_of_exists_false : forall (n : Nat) (P : Fin n -> Bool) (x : Fin n),
    P x = false -> countPred n P < n
  | 0, _, x, _ => Fin.elim0 x
  | m + 1, P, ⟨0, _⟩, hx => by
    simp only [countPred]
    rw [hx]
    have hle := countPred_le_len m (fun i => P i.succ)
    simp
    omega
  | m + 1, P, ⟨k + 1, hk⟩, hx => by
    simp only [countPred]
    have ih := countPred_lt_len_of_exists_false m (fun i => P i.succ)
      ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hx
    cases P ⟨0, Nat.zero_lt_succ m⟩ <;> simp <;> omega

theorem countPred_le_one_of_unique : forall (n : Nat) (P : Fin n -> Bool),
    (forall x y : Fin n, P x = true -> P y = true -> x = y) ->
    countPred n P <= 1
  | 0, _, _ => by simp [countPred]
  | m + 1, P, hUniq => by
    simp only [countPred]
    cases h0 : P ⟨0, Nat.zero_lt_succ m⟩
    · have ih := countPred_le_one_of_unique m (fun i => P i.succ) (by
        intro i j hi hj
        have hEq := hUniq i.succ j.succ hi hj
        exact Fin.ext (Nat.succ.inj (congrArg Fin.val hEq)))
      simp
      exact ih
    · have hRest : countPred m (fun i => P i.succ) = 0 := by
        apply countPred_eq_zero_of_false
        intro i
        cases hi : P i.succ
        · rfl
        · exfalso
          have hEq := hUniq ⟨0, Nat.zero_lt_succ m⟩ i.succ h0 hi
          have hVal : 0 = i.val + 1 := congrArg Fin.val hEq
          omega
      rw [hRest]
      simp

theorem countPred_add_le : forall (n : Nat) (P Q R : Fin n -> Bool),
    (forall x : Fin n, P x = true -> Q x = true \/ R x = true) ->
    countPred n P <= countPred n Q + countPred n R
  | 0, _, _, _, _ => by simp [countPred]
  | m + 1, P, Q, R, hSplit => by
    simp only [countPred]
    have ih := countPred_add_le m (fun i => P i.succ) (fun i => Q i.succ) (fun i => R i.succ)
      (fun i hi => hSplit i.succ hi)
    have h0 := hSplit ⟨0, Nat.zero_lt_succ m⟩
    cases hP : P ⟨0, Nat.zero_lt_succ m⟩
    · simp; omega
    · cases h0 hP with
      | inl hQ => rw [hQ]; cases R ⟨0, Nat.zero_lt_succ m⟩ <;> simp <;> omega
      | inr hR => rw [hR]; cases Q ⟨0, Nat.zero_lt_succ m⟩ <;> simp <;> omega

/-- Exact Hamming distance on `Fin n -> Fin q`. -/
def hammingDist {n q : Nat} (u v : Fin n -> Fin q) : Nat :=
  countPred n (fun x => !(u x == v x))

theorem hammingDist_self {n q : Nat} (u : Fin n -> Fin q) :
    hammingDist u u = 0 := by
  apply countPred_eq_zero_of_false
  intro x
  simp

theorem hammingDist_symm {n q : Nat} (u v : Fin n -> Fin q) :
    hammingDist u v = hammingDist v u := by
  unfold hammingDist
  have hEq : (fun x : Fin n => !(u x == v x)) = (fun x : Fin n => !(v x == u x)) := by
    funext x
    by_cases h : u x = v x
    · rw [h]
    · have h1 : (u x == v x) = false := beq_false_of_ne h
      have h2 : (v x == u x) = false := beq_false_of_ne (Ne.symm h)
      rw [h1, h2]
  rw [hEq]

theorem hammingDist_triangle {n q : Nat} (u v w : Fin n -> Fin q) :
    hammingDist u w <= hammingDist u v + hammingDist v w := by
  apply countPred_add_le
  intro x hne
  by_cases huv : u x = v x
  · right
    rw [← huv]
    exact hne
  · left
    have : (u x == v x) = false := beq_false_of_ne huv
    rw [this]
    rfl

theorem hammingDist_le_len {n q : Nat} (u v : Fin n -> Fin q) :
    hammingDist u v <= n :=
  countPred_le_len n _

/-- Twisted Lawvere diagonal `h_{tau, g}(x) = tau (E (g x) x)`. -/
def diagTwist {n q : Nat} (E : Fin n -> Fin n -> Fin q)
    (tau : Fin q -> Fin q) (g : Fin n -> Fin n) : Fin n -> Fin q :=
  fun x => tau (E (g x) x)

/-- Fiber size `|{x : Fin n | g x = a}|` of an endomap `g : Fin n -> Fin n`. -/
def fiberSize {n : Nat} (g : Fin n -> Fin n) (a : Fin n) : Nat :=
  countPred n (fun x => g x == a)

/-- `g : Fin n -> Fin n` lies in the bounded-collision class `G_k(n)` iff every
    point `a : Fin n` has preimage fiber size at most `k`. -/
def BoundedFiber {n : Nat} (k : Nat) (g : Fin n -> Fin n) : Prop :=
  forall a : Fin n, fiberSize g a <= k

/-- Every injective map `pi : Fin n -> Fin n` (hence every permutation in `Aut(Fin n)`)
    has `BoundedFiber 1 pi`. -/
theorem boundedFiber_one_of_injective {n : Nat} (pi : Fin n -> Fin n)
    (hInj : Function.Injective pi) : BoundedFiber 1 pi := by
  intro a
  apply countPred_le_one_of_unique
  intro x y hx hy
  have hx' : pi x = a := eq_of_beq hx
  have hy' : pi y = a := eq_of_beq hy
  exact hInj (hx'.trans hy'.symm)

/-- Classical single-diagonal lower bound: for any fixed-point-free `tau` and any
    row `a` hit by `g` at `x0` (`g x0 = a`), row `a` has Hamming distance `>= 1`
    from `diagTwist E tau g`. In particular, for `g = id`, every row has distance `>= 1`. -/
theorem diag_defect_pos_at_fixed_coord {n q : Nat}
    (E : Fin n -> Fin n -> Fin q) (tau : Fin q -> Fin q)
    (hFree : forall y : Fin q, tau y ≠ y)
    (g : Fin n -> Fin n) (a x0 : Fin n) (hg : g x0 = a) :
    1 <= hammingDist (E a) (diagTwist E tau g) := by
  apply countPred_pos_of_exists n _ x0
  unfold diagTwist
  rw [hg]
  have hne : E a x0 ≠ tau (E a x0) := fun h => hFree (E a x0) h.symm
  have hbeq : (E a x0 == tau (E a x0)) = false := beq_false_of_ne hne
  rw [hbeq]
  rfl

theorem single_diag_defect_pos {n q : Nat}
    (E : Fin n -> Fin n -> Fin q) (tau : Fin q -> Fin q)
    (hFree : forall y : Fin q, tau y ≠ y) (a : Fin n) :
    1 <= hammingDist (E a) (diagTwist E tau id) :=
  diag_defect_pos_at_fixed_coord E tau hFree id a a rfl

/-- The Majority-Escape Evaluation Matrix on `Fin (m + 1)`:
    the first `m` rows are identically `y0`, and the final row `Fin.last m`
    is identically `y1` (chosen as `tau y0`). -/
def majorityEscapeMatrix (m : Nat) {q : Nat} (y0 y1 : Fin q) :
    Fin (m + 1) -> Fin (m + 1) -> Fin q :=
  fun a _x => if a == Fin.last m then y1 else y0

/-- Universal Bounded-Collision Upper Bound (`<= k`):
    On `E = majorityEscapeMatrix m y0 (tau y0)`, for EVERY `k`-to-`1` endomap `g`
    (`BoundedFiber k g`), the escape row `Fin.last m` approximates the twisted
    Lawvere diagonal `diagTwist E tau g` within Hamming distance at most `k`. -/
theorem bounded_fiber_upper_bound (m k : Nat) {q : Nat}
    (tau : Fin q -> Fin q) (y0 : Fin q)
    (g : Fin (m + 1) -> Fin (m + 1)) (hFib : BoundedFiber k g) :
    let E := majorityEscapeMatrix m y0 (tau y0)
    hammingDist (E (Fin.last m)) (diagTwist E tau g) <= k := by
  intro E
  have hMono : hammingDist (E (Fin.last m)) (diagTwist E tau g) <= fiberSize g (Fin.last m) := by
    apply countPred_mono
    intro x hDis
    by_cases hgx : g x = Fin.last m
    · exact beq_iff_eq.mpr hgx
    · exfalso
      have h1 : E (Fin.last m) x = tau y0 := by
        simp [E, majorityEscapeMatrix]
      have h2 : diagTwist E tau g x = tau y0 := by
        unfold diagTwist
        have hbeq : (g x == Fin.last m) = false := beq_false_of_ne hgx
        simp [E, majorityEscapeMatrix, hbeq]
      rw [h1, h2] at hDis
      simp at hDis
  exact Nat.le_trans hMono (hFib (Fin.last m))

/-- The Automorphism Collapse Theorem:
    For EVERY dimension `n = m + 1 >= 1`, EVERY alphabet size `q`, EVERY endomorphism
    `tau : Fin q -> Fin q`, and EVERY `y0 : Fin q`, there is a single evaluation
    matrix `E` such that across ALL `n!` permutations (indeed all injective maps)
    `pi : Fin (m + 1) -> Fin (m + 1)`, `diagTwist E tau pi` lies at Hamming distance
    at most `1` from `E (Fin.last m)`. When `tau` is fixed-point-free and `pi` is
    surjective, the minimum row distance is identically `1`. -/
theorem automorphism_collapse_upper_bound (m : Nat) {q : Nat}
    (tau : Fin q -> Fin q) (y0 : Fin q)
    (pi : Fin (m + 1) -> Fin (m + 1)) (hInj : Function.Injective pi) :
    let E := majorityEscapeMatrix m y0 (tau y0)
    hammingDist (E (Fin.last m)) (diagTwist E tau pi) <= 1 :=
  bounded_fiber_upper_bound m 1 tau y0 pi (boundedFiber_one_of_injective pi hInj)

theorem automorphism_collapse_exact_one (m : Nat) {q : Nat}
    (tau : Fin q -> Fin q) (hFree : forall y : Fin q, tau y ≠ y) (y0 : Fin q)
    (pi : Fin (m + 1) -> Fin (m + 1))
    (hInj : Function.Injective pi) (hSurj : Function.Surjective pi) :
    let E := majorityEscapeMatrix m y0 (tau y0)
    (exists a : Fin (m + 1), hammingDist (E a) (diagTwist E tau pi) <= 1) /\
    (forall a : Fin (m + 1), 1 <= hammingDist (E a) (diagTwist E tau pi)) := by
  intro E
  constructor
  · exact ⟨Fin.last m, automorphism_collapse_upper_bound m tau y0 pi hInj⟩
  · intro a
    obtain ⟨x0, hx0⟩ := hSurj a
    exact diag_defect_pos_at_fixed_coord E tau hFree pi a x0 hx0

end LawvereQuant
