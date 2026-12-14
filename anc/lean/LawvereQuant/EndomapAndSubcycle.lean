import LawvereQuant.HammingAndAutomorphism

/-!
  LawvereQuant/EndomapAndSubcycle.lean

  Pointwise Lawvere--Covering Equivalence (Theorem 1), the Proper-Invariant-Subset
  Strict Gap Converse, and the Exact Sub-Cycle Bounded-Fiber Theorem (`min_E D_{G_k} = k`
  whenever `m_min(tau) > n`).
-/

namespace LawvereQuant

/-- Helper converting `(u == v) = true` on `Fin r` to `u = v`. -/
theorem fin_eq_of_beq {r : Nat} {u v : Fin r} (h : (u == v) = true) : u = v :=
  eq_of_beq h

theorem fin_beq_self {r : Nat} (u : Fin r) : (u == u) = true :=
  beq_self_eq_true u

/-- Boolean membership test for the image `{E a x | a : Fin n}` of column `x`. -/
def inColImage : {n q : Nat} -> (Fin n -> Fin q) -> Fin q -> Bool
  | 0, _, _, _ => false
  | m + 1, _, col, y => (col ⟨0, Nat.zero_lt_succ m⟩ == y) || inColImage (fun i => col i.succ) y

theorem inColImage_true_iff : forall {n q : Nat} (col : Fin n -> Fin q) (y : Fin q),
    inColImage col y = true <-> exists a : Fin n, col a = y
  | 0, _, _, _ => by
    simp [inColImage]
  | m + 1, _, col, y => by
    simp only [inColImage, Bool.or_eq_true]
    constructor
    · intro h
      cases h with
      | inl h0 =>
        exact ⟨⟨0, Nat.zero_lt_succ m⟩, eq_of_beq h0⟩
      | inr hRest =>
        have ⟨i, hi⟩ := (inColImage_true_iff (fun i => col i.succ) y).mp hRest
        exact ⟨i.succ, hi⟩
    · intro ⟨a, ha⟩
      cases a using Fin.cases with
      | zero =>
        left
        subst ha
        exact beq_self_eq_true _
      | succ i =>
        right
        exact (inColImage_true_iff (fun j => col j.succ) y).mpr ⟨i, ha⟩

/-- `tau : Fin q -> Fin q` has no proper nonempty `tau`-invariant subset:
    for every boolean subset `P : Fin q -> Bool` that is neither empty nor full,
    some element `y` with `P y = true` is mapped outside `P` (`P (tau y) = false`). -/
def NoProperInvariant {q : Nat} (tau : Fin q -> Fin q) : Prop :=
  forall P : Fin q -> Bool,
    (exists y : Fin q, P y = true) ->
    (exists z : Fin q, P z = false) ->
    exists y : Fin q, P y = true /\ P (tau y) = false

/-- Pointwise Lawvere--Covering Domination Theorem:
    If `n >= 1` and `tau : Fin q -> Fin q` is surjective with no proper nonempty
    `tau`-invariant subset (i.e., `tau` is a single transitive `q`-cycle), then
    for EVERY evaluation matrix `E : Fin n -> Fin n -> Fin q` and EVERY target
    vector `h : Fin n -> Fin q`, there exists an endomap `g : Fin n -> Fin n`
    whose twisted Lawvere diagonal `diagTwist E tau g` dominates `h` in Hamming
    distance against ALL rows `a : Fin n` simultaneously:
      `forall a, hammingDist (E a) h <= hammingDist (E a) (diagTwist E tau g)`. -/
theorem pointwise_endomap_dominates_target {m q : Nat}
    (E : Fin (m + 1) -> Fin (m + 1) -> Fin q)
    (tau : Fin q -> Fin q)
    (hNoInv : NoProperInvariant tau)
    (hSurj : Function.Surjective tau)
    (h : Fin (m + 1) -> Fin q) :
    exists g : Fin (m + 1) -> Fin (m + 1),
      forall a : Fin (m + 1),
        hammingDist (E a) h <= hammingDist (E a) (diagTwist E tau g) := by
  have hColChoice : forall x : Fin (m + 1),
      exists b : Fin (m + 1),
        forall a : Fin (m + 1), E a x ≠ h x -> E a x ≠ tau (E b x) := by
    intro x
    let P : Fin q -> Bool := inColImage (fun a => E a x)
    let Q : Fin q -> Bool := inColImage (fun a => tau (E a x))
    by_cases hHit : Q (h x) = true
    · obtain ⟨b, hb⟩ := (inColImage_true_iff (fun a => tau (E a x)) (h x)).mp hHit
      refine ⟨b, ?_⟩
      intro a hne
      rw [hb]
      exact hne
    · have hQfalse : Q (h x) = false := Bool.eq_false_iff.mpr hHit
      -- Then column `x` cannot be full (`exists z, P z = false`), because if `P` were
      -- true everywhere then by surjectivity of `tau`, `Q` would be true at `h x`.
      have hNotFull : exists z : Fin q, P z = false := by
        obtain ⟨z, hz⟩ := hSurj (h x)
        refine ⟨z, ?_⟩
        cases hPz : P z with
        | false => rfl
        | true =>
          obtain ⟨b, hb⟩ := (inColImage_true_iff (fun a => E a x) z).mp hPz
          have hQb : Q (h x) = true :=
            (inColImage_true_iff (fun a => tau (E a x)) (h x)).mpr ⟨b, by rw [hb, hz]⟩
          rw [hQfalse] at hQb
          contradiction
      have hNonempty : exists y : Fin q, P y = true := by
        refine ⟨E ⟨0, Nat.zero_lt_succ m⟩ x, ?_⟩
        exact (inColImage_true_iff (fun a => E a x) _).mpr ⟨⟨0, Nat.zero_lt_succ m⟩, rfl⟩
      obtain ⟨y, hyIn, hyEsc⟩ := hNoInv P hNonempty hNotFull
      obtain ⟨b, hb⟩ := (inColImage_true_iff (fun a => E a x) y).mp hyIn
      refine ⟨b, ?_⟩
      intro a _hne hEq
      have hIn : P (tau (E b x)) = true :=
        (inColImage_true_iff (fun r => E r x) (tau (E b x))).mpr ⟨a, hEq⟩
      rw [hb] at hIn
      rw [hyEsc] at hIn
      contradiction
  let g : Fin (m + 1) -> Fin (m + 1) := fun x => Classical.choose (hColChoice x)
  refine ⟨g, ?_⟩
  intro a
  apply countPred_mono
  intro x hDis
  have hne : E a x ≠ h x := by
    intro hEq
    rw [hEq, beq_self_eq_true] at hDis
    contradiction
  have hSpec := Classical.choose_spec (hColChoice x) a hne
  unfold diagTwist
  have hbeq : (E a x == tau (E (g x) x)) = false := beq_false_of_ne hSpec
  rw [hbeq]
  rfl

/-- Converse Strict-Gap Theorem (`m_min(tau) <= n` and `m_min(tau) < q`):
    Suppose `S` is a nonempty proper `tau`-invariant subset of `Fin q` of size
    `r + 1 <= m + 1 = n`, witnessed by `emb : Fin (r + 1) -> Fin q`, an internal
    action `tauS : Fin (r + 1) -> Fin (r + 1)` with `tau (emb i) = emb (tauS i)`,
    and an outside element `yOut : Fin q` with `forall i, emb i ≠ yOut`.
    Then the explicit evaluation matrix `E` listing the `r + 1` constant vectors
    of `S` (padded by `emb 0`) satisfies:
    (1) Full covering radius `R_cov(E) = m + 1` (witnessed by `h* = fun _ => yOut`),
    (2) Strict endomap-diagonal drop: for EVERY `g : Fin (m + 1) -> Fin (m + 1)`,
        some row `a` of `E` has `hammingDist (E a) (diagTwist E tau g) < m + 1`. -/
def invariantSubspaceMatrix {m r q : Nat} (_hr : r <= m)
    (emb : Fin (r + 1) -> Fin q) : Fin (m + 1) -> Fin (m + 1) -> Fin q :=
  fun a _x =>
    if h : a.val < r + 1 then emb ⟨a.val, h⟩
    else emb ⟨0, Nat.zero_lt_succ r⟩

theorem proper_invariant_strict_gap {m r q : Nat} (hr : r <= m)
    (emb : Fin (r + 1) -> Fin q)
    (tau : Fin q -> Fin q)
    (tauS : Fin (r + 1) -> Fin (r + 1))
    (hCompat : forall i : Fin (r + 1), tau (emb i) = emb (tauS i))
    (yOut : Fin q)
    (hOut : forall i : Fin (r + 1), emb i ≠ yOut) :
    let E := invariantSubspaceMatrix hr emb
    (forall a : Fin (m + 1), hammingDist (E a) (fun _ => yOut) = m + 1) /\
    (forall g : Fin (m + 1) -> Fin (m + 1),
      exists a : Fin (m + 1), hammingDist (E a) (diagTwist E tau g) < m + 1) := by
  intro E
  have hEntryInS : forall a x : Fin (m + 1), exists i : Fin (r + 1), E a x = emb i := by
    intro a x
    unfold E invariantSubspaceMatrix
    by_cases h : a.val < r + 1
    · simp [h]
      exact ⟨⟨a.val, h⟩, rfl⟩
    · simp [h]
      exact ⟨⟨0, Nat.zero_lt_succ r⟩, rfl⟩
  constructor
  · intro a
    apply countPred_eq_len_of_true
    intro x
    obtain ⟨i, hi⟩ := hEntryInS a x
    rw [hi]
    have hbeq : (emb i == yOut) = false := beq_false_of_ne (hOut i)
    rw [hbeq]
    rfl
  · intro g
    let x0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
    obtain ⟨i0, hi0⟩ := hEntryInS (g x0) x0
    let j0 : Fin (r + 1) := tauS i0
    let a0 : Fin (m + 1) := ⟨j0.val, Nat.lt_of_lt_of_le j0.isLt (Nat.succ_le_succ hr)⟩
    refine ⟨a0, ?_⟩
    apply countPred_lt_len_of_exists_false (m + 1) _ x0
    have hEa0 : E a0 x0 = emb j0 := by
      unfold E invariantSubspaceMatrix
      have hj : a0.val < r + 1 := j0.isLt
      simp [hj]
      rfl
    have hDiag0 : diagTwist E tau g x0 = emb j0 := by
      unfold diagTwist
      rw [hi0, hCompat i0]
    rw [hEa0, hDiag0, beq_self_eq_true]
    rfl

/-! ### Exact Sub-Cycle Bounded-Fiber Theorem (`m_min(tau) > n`) -/

/-- Count how many `x : Fin n` satisfy `x.val < k` (for `k <= n`, equals `k`). -/
def firstKPred (n k : Nat) : Fin n -> Bool :=
  fun x => decide (x.val < k)

theorem countPred_firstK : forall (n k : Nat), k <= n ->
    countPred n (firstKPred n k) = k
  | 0, 0, _ => rfl
  | 0, _ + 1, hk => by omega
  | m + 1, 0, _ => by
    apply countPred_eq_zero_of_false
    intro x
    simp [firstKPred]
  | m + 1, j + 1, hk => by
    simp only [countPred]
    have h0 : firstKPred (m + 1) (j + 1) ⟨0, Nat.zero_lt_succ m⟩ = true := by
      simp [firstKPred]
    have hTail : (fun i : Fin m => firstKPred (m + 1) (j + 1) i.succ) = firstKPred m j := by
      funext i
      simp [firstKPred, Fin.succ]
    rw [h0, hTail, countPred_firstK m j (Nat.le_of_succ_le_succ hk)]
    simp
    omega

/-- Prefix fiber count of `b : Fin n -> Fin n` restricted to `x.val < k`. -/
def prefixFiberSize {n : Nat} (k : Nat) (b : Fin n -> Fin n) (a : Fin n) : Nat :=
  countPred n (fun x => decide (x.val < k) && (b x == a))

theorem prefixFiberSize_le_k {n : Nat} (k : Nat) (hk : k <= n)
    (b : Fin n -> Fin n) (a : Fin n) :
    prefixFiberSize k b a <= k := by
  have h1 : prefixFiberSize k b a <= countPred n (firstKPred n k) := by
    apply countPred_mono
    intro x hx
    simp [Bool.and_eq_true] at hx
    simp [firstKPred, hx.1]
  rw [countPred_firstK n k hk] at h1
  exact h1

/-- Disjoint sub-predicate sum bound for `countPred`. -/
theorem countPred_disjoint_add_le : forall (n : Nat) (P Q R : Fin n -> Bool),
    (forall x : Fin n, P x = true -> Q x = true -> False) ->
    (forall x : Fin n, P x = true -> R x = true) ->
    (forall x : Fin n, Q x = true -> R x = true) ->
    countPred n P + countPred n Q <= countPred n R
  | 0, _, _, _, _, _, _ => by simp [countPred]
  | m + 1, P, Q, R, hDisj, hPR, hQR => by
    simp only [countPred]
    have ih := countPred_disjoint_add_le m (fun i => P i.succ) (fun i => Q i.succ)
      (fun i => R i.succ)
      (fun i hp hq => hDisj i.succ hp hq)
      (fun i hp => hPR i.succ hp)
      (fun i hq => hQR i.succ hq)
    let z : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
    cases hP : P z <;> cases hQ : Q z
    · cases R z <;> simp <;> omega
    · have hR : R z = true := hQR z hQ
      rw [hR]; simp; omega
    · have hR : R z = true := hPR z hP
      rw [hR]; simp; omega
    · exfalso; exact hDisj z hP hQ

/-- If `prefixFiberSize k b aStar = k` (with `k <= n`), then EVERY `x : Fin n`
    with `x.val < k` satisfies `b x = aStar`. -/
theorem prefixFiber_full_implies_all_eq {n : Nat} (k : Nat) (hk : k <= n)
    (b : Fin n -> Fin n) (aStar : Fin n)
    (hFull : prefixFiberSize k b aStar = k) :
    forall x : Fin n, x.val < k -> b x = aStar := by
  intro x hx
  by_cases hbx : b x = aStar
  · exact hbx
  · exfalso
    let P : Fin n -> Bool := fun x' => decide (x'.val < k) && (b x' == aStar)
    let Q : Fin n -> Bool := fun x' => x' == x
    let R : Fin n -> Bool := firstKPred n k
    have hDisj : forall x' : Fin n, P x' = true -> Q x' = true -> False := by
      intro x' hp hq
      have hEq : x' = x := eq_of_beq hq
      subst hEq
      simp [P] at hp
      exact hbx hp.2
    have hPR : forall x' : Fin n, P x' = true -> R x' = true := by
      intro x' hp
      simp [P, Bool.and_eq_true] at hp
      simp [R, firstKPred, hp.1]
    have hQR : forall x' : Fin n, Q x' = true -> R x' = true := by
      intro x' hq
      have hEq : x' = x := eq_of_beq hq
      subst hEq
      simp [R, firstKPred, hx]
    have hSum := countPred_disjoint_add_le n P Q R hDisj hPR hQR
    have hP : countPred n P = k := hFull
    have hQ : 1 <= countPred n Q :=
      countPred_pos_of_exists n Q x (beq_self_eq_true x)
    have hR : countPred n R = k := countPred_firstK n k hk
    omega

/-- Sub-cycle escape condition (`m_min(tau) > n`):
    every column `x` of `E` admits an escaping row `b x` whose `tau`-image lies
    outside column `x`'s image `{E a x | a : Fin n}`, and `tau` is fixed-point-free. -/
def SubcycleEscape {n q : Nat} (E : Fin n -> Fin n -> Fin q) (tau : Fin q -> Fin q) : Prop :=
  (forall y : Fin q, tau y ≠ y) /\
  (forall x : Fin n, exists b : Fin n, forall a : Fin n, E a x ≠ tau (E b x))

/-- Exact Sub-Cycle Bounded-Fiber Lower Bound (`D_{G_k}(E, tau) >= k`):
    Whenever `SubcycleEscape E tau` holds (`m_min(tau) > n`), for EVERY `1 <= k <= n`
    there exists a `k`-to-`1` endomap `g` (`BoundedFiber k g`) forcing Hamming
    distance at least `k` against ALL rows `a` of `E` simultaneously. -/
theorem subcycle_bounded_fiber_lower_bound {n q : Nat}
    (E : Fin n -> Fin n -> Fin q) (tau : Fin q -> Fin q)
    (hEsc : SubcycleEscape E tau)
    (k : Nat) (hkPos : 1 <= k) (hkLe : k <= n) :
    exists g : Fin n -> Fin n,
      BoundedFiber k g /\
      (forall a : Fin n, k <= hammingDist (E a) (diagTwist E tau g)) := by
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨id, boundedFiber_one_of_injective id (fun _ _ h => h), ?_⟩
    intro a
    exact single_diag_defect_pos E tau hEsc.1 a
  · have hk2 : 2 <= k := by omega
    have hn2 : 2 <= n := by omega
    let b : Fin n -> Fin n := fun x => Classical.choose (hEsc.2 x)
    have hbSpec : forall x a : Fin n, E a x ≠ tau (E (b x) x) :=
      fun x a => Classical.choose_spec (hEsc.2 x) a
    by_cases hHasFull : exists aStar : Fin n, prefixFiberSize k b aStar = k
    · obtain ⟨aStar, haStar⟩ := hHasFull
      have hAllEq : forall x : Fin n, x.val < k -> b x = aStar :=
        prefixFiber_full_implies_all_eq k hkLe b aStar haStar
      let aAlt : Fin n :=
        if aStar.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hAltNe : aAlt ≠ aStar := by
        unfold aAlt
        by_cases h0 : aStar.val = 0
        · simp [h0]
          intro hEq
          have : 1 = aStar.val := congrArg Fin.val hEq
          omega
        · simp [h0]
          intro hEq
          have : 0 = aStar.val := congrArg Fin.val hEq
          omega
      let g : Fin n -> Fin n := fun x =>
        if x.val < k then b x
        else if x == aStar then aAlt else x
      refine ⟨g, ?_, ?_⟩
      · intro a
        by_cases ha : a = aStar
        · rw [ha]
          have hSub : fiberSize g aStar <= prefixFiberSize k b aStar := by
            apply countPred_mono
            intro x hx
            have hgx : g x = aStar := eq_of_beq hx
            by_cases hlt : x.val < k
            · simp [g, hlt] at hgx
              simp [hlt, hgx]
            · simp [g, hlt] at hgx
              by_cases hxa : x = aStar
              · simp [hxa] at hgx
                exact False.elim (hAltNe hgx)
              · simp [hxa] at hgx
          exact Nat.le_trans hSub (prefixFiberSize_le_k k hkLe b aStar)
        · -- `a ≠ aStar`: zero hits on `x.val < k`, and at most two hits (`a` and `aStar`) on `x.val >= k`!
          let Q1 : Fin n -> Bool := fun x => x == a
          let Q2 : Fin n -> Bool := fun x => x == aStar
          have hSplit : fiberSize g a <= countPred n Q1 + countPred n Q2 := by
            apply countPred_add_le
            intro x hx
            have hgx : g x = a := eq_of_beq hx
            by_cases hlt : x.val < k
            · exfalso
              simp [g, hlt] at hgx
              have := hAllEq x hlt
              exact ha (hgx.symm.trans this)
            · simp [g, hlt] at hgx
              by_cases hxa : x = aStar
              · right; exact beq_iff_eq.mpr hxa
              · left
                simp [hxa] at hgx
                exact beq_iff_eq.mpr hgx
          have h1 : countPred n Q1 <= 1 :=
            countPred_le_one_of_unique n Q1 (fun x y hx hy => (eq_of_beq hx).trans (eq_of_beq hy).symm)
          have h2 : countPred n Q2 <= 1 :=
            countPred_le_one_of_unique n Q2 (fun x y hx hy => (eq_of_beq hx).trans (eq_of_beq hy).symm)
          omega
      · intro a
        have hMono : countPred n (firstKPred n k) <= hammingDist (E a) (diagTwist E tau g) := by
          apply countPred_mono
          intro x hx
          have hlt : x.val < k := of_decide_eq_true hx
          unfold diagTwist
          have hgx : g x = b x := by simp [g, hlt]
          rw [hgx]
          have hbeq : (E a x == tau (E (b x) x)) = false := beq_false_of_ne (hbSpec x a)
          rw [hbeq]
          rfl
        rw [countPred_firstK n k hkLe] at hMono
        exact hMono
    · -- Every `a : Fin n` has `prefixFiberSize k b a < k` (i.e. `<= k - 1`)!
      let g : Fin n -> Fin n := fun x => if x.val < k then b x else x
      refine ⟨g, ?_, ?_⟩
      · intro a
        have hLt : prefixFiberSize k b a < k := by
          have hLe := prefixFiberSize_le_k k hkLe b a
          by_cases hEq : prefixFiberSize k b a = k
          · exact False.elim (hHasFull ⟨a, hEq⟩)
          · omega
        let P1 : Fin n -> Bool := fun x => decide (x.val < k) && (b x == a)
        let P2 : Fin n -> Bool := fun x => x == a
        have hSplit : fiberSize g a <= countPred n P1 + countPred n P2 := by
          apply countPred_add_le
          intro x hx
          have hgx : g x = a := eq_of_beq hx
          by_cases hlt : x.val < k
          · left
            simp [g, hlt] at hgx
            simp [P1, hlt, hgx]
          · right
            simp [g, hlt] at hgx
            exact beq_iff_eq.mpr hgx
        have hP2 : countPred n P2 <= 1 :=
          countPred_le_one_of_unique n P2 (fun x y hx hy => (eq_of_beq hx).trans (eq_of_beq hy).symm)
        change fiberSize g a <= k
        have hP1 : countPred n P1 < k := hLt
        omega
      · intro a
        have hMono : countPred n (firstKPred n k) <= hammingDist (E a) (diagTwist E tau g) := by
          apply countPred_mono
          intro x hx
          have hlt : x.val < k := of_decide_eq_true hx
          unfold diagTwist
          have hgx : g x = b x := by simp [g, hlt]
          rw [hgx]
          have hbeq : (E a x == tau (E (b x) x)) = false := beq_false_of_ne (hbSpec x a)
          rw [hbeq]
          rfl
        rw [countPred_firstK n k hkLe] at hMono
        exact hMono

end LawvereQuant
