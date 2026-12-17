module

public import Joint.Online

@[expose] public section

/-!
# One-step identities for signed training observations

The head of the string is the newest draw. First fix the tail and integrate
the head. A hit replaces the register, a miss leaves it unchanged. Two
different registers cannot both be replaced by the same observation.
-/

noncomputable section
namespace Joint.Online.Training
open scoped Classical

section Expectations
variable {Y : Type} [Fintype Y] (w : Y → ℝ)

theorem mean_add (f g : Y → ℝ) :
    accept w (fun x => f x + g x) = accept w f + accept w g := by
  simp only [accept, tsum_fintype, mul_add, Finset.sum_add_distrib]

theorem mean_sub (f g : Y → ℝ) :
    accept w (fun x => f x - g x) = accept w f - accept w g := by
  simp only [accept, tsum_fintype, mul_sub, Finset.sum_sub_distrib]

omit [Fintype Y] in
theorem mean_mul (c : ℝ) (f : Y → ℝ) :
    accept w (fun x => c * f x) = c * accept w f := by
  simp only [accept, ← tsum_mul_left, mul_left_comm c]

omit [Fintype Y] in
theorem mean_mul' (f : Y → ℝ) (c : ℝ) :
    accept w (fun x => f x * c) = accept w f * c := by
  simp only [accept, ← tsum_mul_right, mul_assoc]

theorem mean_sum {I : Type} [Fintype I] (f : I → Y → ℝ) :
    accept w (fun x => ∑ i, f i x) = ∑ i, accept w (f i) := by
  simp only [accept, tsum_fintype, Finset.mul_sum]
  exact Finset.sum_comm

end Expectations

variable {X : Type} {p q : X → ℝ} {k : ℕ}

abbrev row (p q : X → ℝ) (k : ℕ) := tensor (signed p q) k
abbrev Draws (X : Type) (k : ℕ) := Fin k → Obs X

def hit (p q : X → ℝ) (i : X) := (p i + q i) / 2
def drift (p q : X → ℝ) (i : X) := (p i - q i) / 2

/-- Extend an old statistic by ignoring the newest draw. -/
def past (f : Draws X k → ℝ) (x : Draws X (k+1)) := f (Fin.tail x)

theorem total_succ (i : X) :
    (total i : Draws X (k+1) → ℝ) = fun x => last i x + past (total i) x := by
  funext x
  rw [total, past]

theorem hit_nonneg (hp : Law p) (hq : Law q) (i : X) : 0 ≤ hit p q i :=
  div_nonneg (add_nonneg (hp.1 _) (hq.1 _)) (by norm_num)

theorem hit_le (hp : Law p) (hq : Law q) (i : X) : hit p q i ≤ 1 := by
  unfold hit
  linarith only [(Decision.law_test hp i).2, (Decision.law_test hq i).2]

variable [Fintype X]

theorem row_law (hp : Law p) (hq : Law q) (k : ℕ) : Law (row p q k) :=
  tensor_law (signed_law hp hq) k

theorem hit_pair_le (hp : Law p) (hq : Law q) {i j : X} (hij : i ≠ j) :
    hit p q i + hit p q j ≤ 1 := by
  have pair {v : X → ℝ} (hv : Law v) : v i + v j ≤ 1 := by
    have h := Finset.sum_le_univ_sum_of_nonneg (s := {i,j}) hv.1
    simpa only [Finset.sum_pair hij, Decision.mass hv] using h
  unfold hit
  linarith only [pair hp, pair hq]

/-- Reverse the order of the product sum so the update acts on a fixed state. -/
theorem step (p q : X → ℝ) (f : Draws X (k+1) → ℝ) :
    accept (row p q (k+1)) f =
    accept (row p q k) (fun x => accept (signed p q) fun z => f (Fin.cons z x)) := by
  simp only [accept, tsum_fintype]
  rw [← (Fin.consEquiv (n := k) fun _ => Obs X).sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Fin.consEquiv_apply, row, tensor, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, Finset.mul_sum, mul_assoc, mul_left_comm]

theorem mean_past (hp : Law p) (hq : Law q) (f : Draws X k → ℝ) :
    accept (row p q (k+1)) (past f) = accept (row p q k) f := by
  rw [step]
  simp only [past, Fin.tail_cons, Decision.accept_const (signed_law hp hq)]

private def update (i : X) (u : ℝ) (z : Obs X) :=
  if z.1 = i then tag z.2 else u

omit [Fintype X] in
private theorem last_cons (i : X) (z : Obs X) (x : Draws X k) :
    last i (Fin.cons z x) = update i (last i x) z := by
  rw [last, Fin.cons_zero, Fin.tail_cons, update]

private theorem mean_update (hp : Law p) (hq : Law q) (i : X) (u : ℝ) :
    accept (signed p q) (update i u) = (1 - hit p q i) * u + drift p q i := by
  have h : update i u =
      fun z : Obs X => u + (if z.1 = i then tag z.2 - u else 0) := by
    funext z
    unfold update
    split <;> ring
  rw [h, mean_add, Decision.accept_const (signed_law hp hq)]
  simp only [accept, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool,
    Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, signed, tag, Bool.false_eq_true, ite_false, hit, drift]
  ring

private theorem mean_updates (hp : Law p) (hq : Law q) {i j : X} (hij : i ≠ j) (u v : ℝ) :
    accept (signed p q) (fun z => update i u z * update j v z) =
    (1 - hit p q i - hit p q j) * (u * v) + drift p q i * v + drift p q j * u := by
  have h : (fun z => update i u z * update j v z) =
      fun z => update i u z * v + update j v z * u - u * v := by
    funext z
    by_cases hz : z.1 = i
    · simp only [update, hz, hij, ite_false, ite_true]
      ring
    · simp only [update, hz, ite_false]
      ring
  rw [h, mean_sub, mean_add, mean_mul', mean_mul', mean_update hp hq,
    mean_update hp hq, Decision.accept_const (signed_law hp hq)]
  ring

theorem mean_last_step (hp : Law p) (hq : Law q) (i : X) (k : ℕ) :
    accept (row p q (k+1)) (last i) =
      (1 - hit p q i) * accept (row p q k) (last i) + drift p q i := by
  rw [step]
  simp only [last_cons, mean_update hp hq,
    mean_add, mean_mul, Decision.accept_const (row_law hp hq k)]

theorem mean_last_past (hp : Law p) (hq : Law q) (i : X) (f : Draws X k → ℝ) :
    accept (row p q (k+1)) (fun x => last i x * past f x) =
      (1 - hit p q i) * accept (row p q k) (fun x => last i x * f x) +
      drift p q i * accept (row p q k) f := by
  rw [step]
  simp only [last_cons, past, Fin.tail_cons, mean_mul',
    mean_update hp hq, add_mul, mul_assoc, mean_add, mean_mul]

theorem mean_last_pair (hp : Law p) (hq : Law q) {i j : X} (hij : i ≠ j) (k : ℕ) :
    accept (row p q (k+1)) (fun x => last i x * last j x) =
      (1 - hit p q i - hit p q j) * accept (row p q k) (fun x => last i x * last j x) +
      drift p q i * accept (row p q k) (last j) +
      drift p q j * accept (row p q k) (last i) := by
  rw [step]
  simp only [last_cons, mean_updates hp hq hij,
    mean_add, mean_mul]

end Joint.Online.Training
