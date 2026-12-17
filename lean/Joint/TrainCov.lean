module

public import Joint.TrainMean

@[expose] public section

/-!
# Covariance recurrences for the training process

For a new register and any old statistic, covariance is damped by the
miss probability. For two different registers, simultaneous overwrites
are impossible. This yields a subtraction of the product of their mean
increments from the old covariance times the joint miss probability.
-/

noncomputable section
namespace Joint.Online.Training
open scoped Classical

section Covariance
variable {Y : Type} [Fintype Y] (w : Y → ℝ)

/-- Covariance in raw moment form, for taking one-step expectations. -/
def cov (w f g : Y → ℝ) := accept w (fun x => f x * g x) - accept w f * accept w g

omit [Fintype Y] in
theorem cov_comm (f g : Y → ℝ) : cov w f g = cov w g f := by
  unfold cov
  rw [mul_comm (accept w f), show (fun x => f x * g x) = fun x => g x * f x from
    funext fun x => mul_comm _ _]

theorem cov_add_right (f g h : Y → ℝ) :
    cov w f (fun x => g x + h x) = cov w f g + cov w f h := by
  simp only [cov, mul_add, mean_add]
  ring

theorem cov_add_left (f g h : Y → ℝ) :
    cov w (fun x => f x + g x) h = cov w f h + cov w g h := by
  rw [cov_comm, cov_add_right, cov_comm w h f, cov_comm w h g]

omit [Fintype Y] in
theorem cov_mul (a b : ℝ) (f g : Y → ℝ) :
    cov w (fun x => a * f x) (fun x => b * g x) = a * b * cov w f g := by
  have h : (fun x => a * f x * (b * g x)) = fun x => a * b * (f x * g x) :=
    funext fun x => mul_mul_mul_comm _ _ _ _
  unfold cov
  rw [h, mean_mul, mean_mul, mean_mul]
  ring

theorem cov_sum_right {I : Type} [Fintype I] (f : Y → ℝ) (g : I → Y → ℝ) :
    cov w f (fun x => ∑ i, g i x) = ∑ i, cov w f (g i) := by
  unfold cov
  simp only [Finset.mul_sum, mean_sum w g, mean_sum w (fun i x => f x * g i x),
    Finset.sum_sub_distrib]

theorem cov_sum_left {I : Type} [Fintype I] (f : I → Y → ℝ) (g : Y → ℝ) :
    cov w (fun x => ∑ i, f i x) g = ∑ i, cov w (f i) g := by
  rw [cov_comm, cov_sum_right]
  exact Finset.sum_congr rfl fun i _ => cov_comm w _ _

variable {w}

theorem variance_eq_cov (hw : Law w) (f : Y → ℝ) : variance w f = cov w f f := by
  have h : (fun x => (f x - accept w f)^2) =
      fun x => f x * f x - (2 * accept w f) * f x + (accept w f)^2 := by
    funext x
    ring
  rw [variance, h, mean_add, mean_sub, mean_mul, Decision.accept_const hw, cov]
  ring

theorem cov_bound (hw : Law w) {f : Y → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    cov w f f ≤ C^2 := by
  have h : accept w (fun x => f x * f x) ≤ accept w (fun _ => C^2) := by
    apply Decision.accept_mono hw
    intro x
    rw [← sq]
    exact sq_le_sq.mpr ((hf x).trans (le_abs_self _))
  rw [Decision.accept_const hw] at h
  exact (sub_le_self _ (mul_self_nonneg _)).trans h

theorem variance_sum_le {I : Type} [Fintype I] (hw : Law w) (f : I → Y → ℝ)
    (hoff : ∀ i j, i ≠ j → cov w (f i) (f j) ≤ 0) :
    variance w (fun x => ∑ i, f i x) ≤ ∑ i, cov w (f i) (f i) := by
  rw [variance_eq_cov hw, cov_sum_left w f]
  apply Finset.sum_le_sum
  intro i _
  rw [cov_sum_right w _ f]
  calc
    _ ≤ ∑ j, if j = i then cov w (f i) (f j) else 0 := by
      apply Finset.sum_le_sum
      intro j _
      split
      · exact le_rfl
      · exact hoff i j (Ne.symm ‹j ≠ i›)
    _ = _ := by simp

end Covariance

variable {X : Type} [Fintype X] {p q : X → ℝ} {k : ℕ}

theorem cov_past (hp : Law p) (hq : Law q) (f g : Draws X k → ℝ) :
    cov (row p q (k+1)) (past f) (past g) = cov (row p q k) f g := by
  have h : (fun x => past f x * past g x) = past (fun x => f x * g x) := rfl
  unfold cov
  rw [h, mean_past hp hq, mean_past hp hq, mean_past hp hq]

theorem cov_last_past (hp : Law p) (hq : Law q) (i : X) (f : Draws X k → ℝ) :
    cov (row p q (k+1)) (last i) (past f) =
      (1 - hit p q i) * cov (row p q k) (last i) f := by
  unfold cov
  rw [mean_last_past hp hq, mean_last_step hp hq, mean_past hp hq]
  ring

theorem cov_last_pair (hp : Law p) (hq : Law q) {i j : X} (hij : i ≠ j) (k : ℕ) :
    cov (row p q (k+1)) (last i) (last j) =
      (1 - hit p q i - hit p q j) * cov (row p q k) (last i) (last j) -
      (drift p q i - hit p q i * accept (row p q k) (last i)) *
      (drift p q j - hit p q j * accept (row p q k) (last j)) := by
  unfold cov
  rw [mean_last_pair hp hq hij, mean_last_step hp hq, mean_last_step hp hq]
  ring

theorem cov_last_total (hp : Law p) (hq : Law q) (i j : X) (k : ℕ) :
    cov (row p q (k+1)) (last i) (total j) =
      cov (row p q (k+1)) (last i) (last j) +
      (1 - hit p q i) * cov (row p q k) (last i) (total j) := by
  rw [total_succ, cov_add_right, cov_last_past hp hq]

theorem cov_totals (hp : Law p) (hq : Law q) (i j : X) (k : ℕ) :
    cov (row p q (k+1)) (total i) (total j) =
      cov (row p q (k+1)) (last i) (last j) +
      (1 - hit p q i) * cov (row p q k) (last i) (total j) +
      ((1 - hit p q j) * cov (row p q k) (last j) (total i) +
        cov (row p q k) (total i) (total j)) := by
  rw [total_succ, total_succ, cov_add_left, cov_add_right, cov_add_right, cov_past hp hq,
    cov_last_past hp hq, cov_comm _ (past _) (last _), cov_last_past hp hq]

end Joint.Online.Training
