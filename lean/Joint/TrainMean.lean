module

public import Joint.TrainSteps

@[expose] public section

/-!
# The mean of a last-sign register and of its running average

The expected register is drift times a geometric sum. Keeping that sum
in recursive form avoids any singular formula at a symbol of zero mass.
-/

noncomputable section
namespace Joint.Online
namespace Training

/-- Truncated geometric sum with ratio `1 - b`. -/
def geom (b : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => (1-b) * geom b k + 1

/-- Sum of the first k nonempty truncated geometric sums. -/
def area (b : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => geom b (k+1) + area b k

section Scalar
variable {b : ℝ}

theorem geom_nonneg (hb : b ≤ 1) (k : ℕ) : 0 ≤ geom b k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [geom]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hb) ih) zero_le_one

theorem geom_upper (hb : b ≤ 1) (k : ℕ) : b * geom b k ≤ 1 := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    rw [geom]
    linear_combination mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hb)

theorem geom_lower (hn : 0 ≤ b) (hb : b ≤ 1) (k : ℕ) :
    (k : ℝ) ≤ (1 + k * b) * geom b k := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    have h := mul_nonneg hn (geom_nonneg hb (k+1))
    rw [geom] at h
    rw [Nat.cast_succ, geom]
    linear_combination mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hb) + h

theorem area_nonneg (hb : b ≤ 1) (k : ℕ) : 0 ≤ area b k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact add_nonneg (geom_nonneg hb (k+1)) ih

theorem area_upper (hb : b ≤ 1) (k : ℕ) : b * area b k ≤ k := by
  induction k with
  | zero => simp [area]
  | succ k ih =>
    rw [area, Nat.cast_succ]
    linear_combination ih + geom_upper hb (k+1)

theorem area_lower (hn : 0 ≤ b) (hb : b ≤ 1) (k : ℕ) :
    (k : ℝ)^2 ≤ 2 * (1 + k * b) * area b k := by
  induction k with
  | zero => simp [area]
  | succ k ih =>
    have h := geom_lower hn hb (k+1)
    rw [Nat.cast_succ] at h
    rw [area, Nat.cast_succ]
    linear_combination ih + 2 * h + 2 * mul_nonneg hn (area_nonneg hb k) + zero_le_one (α := ℝ)

end Scalar

variable {X : Type} [Fintype X] {p q : X → ℝ} {k : ℕ}

theorem mean_last (hp : Law p) (hq : Law q) (i : X) (k : ℕ) :
    accept (row p q k) (last i) = drift p q i * geom (hit p q i) k := by
  induction k with
  | zero => simp [last, accept, geom]
  | succ k ih =>
    rw [mean_last_step hp hq, ih, geom]
    ring

/-- The adjusted change has the sign of the drift, including at zero mass. -/
theorem drift_increment (hp : Law p) (hq : Law q) (i : X) (k : ℕ) :
    0 ≤ (p i - q i) * (drift p q i - hit p q i * accept (row p q k) (last i)) := by
  rw [mean_last hp hq]
  unfold drift
  linear_combination (mul_nonneg (sq_nonneg (p i - q i))
    (sub_nonneg.mpr (geom_upper (hit_le hp hq i) k))) / 2

theorem mean_total (hp : Law p) (hq : Law q) (i : X) (k : ℕ) :
    accept (row p q k) (total i) = drift p q i * area (hit p q i) k := by
  induction k with
  | zero => simp [total, accept, area]
  | succ k ih =>
    rw [total_succ, mean_add, mean_past hp hq, mean_last hp hq, ih, area, mul_add]

theorem mean_learn (hp : Law p) (hq : Law q) (i : X) (k : ℕ) :
    accept (row p q k) (fun x => learn x i) = drift p q i * area (hit p q i) k / k := by
  simp only [learn, div_eq_mul_inv, mean_mul', mean_total hp hq]

theorem mean_learn_sq (hp : Law p) (hq : Law q) (hk : 0 < k) (i : X) :
    (p i + q i) * accept (row p q k) (fun x => learn x i) ^ 2 ≤
      (p i - q i) * accept (row p q k) (fun x => learn x i) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h := mul_le_mul_of_nonneg_left (area_upper (hit_le hp hq i) k)
    (mul_nonneg (sq_nonneg (p i - q i)) (area_nonneg (hit_le hp hq i) k))
  rw [mean_learn hp hq]
  unfold drift hit at *
  field_simp
  linarith only [h]

theorem mean_learn_lower (hp : Law p) (hq : Law q) (hk : 0 < k) (i : X) :
    (p i - q i)^2 / (2 * (p i + q i + 2 / (k : ℝ))) ≤
      (p i - q i) * accept (row p q k) (fun x => learn x i) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hr := add_nonneg (hp.1 i) (hq.1 i)
  have h := mul_le_mul_of_nonneg_left
    (area_lower (hit_nonneg hp hq i) (hit_le hp hq i) k) (sq_nonneg (p i - q i))
  rw [mean_learn hp hq]
  unfold drift hit at *
  field_simp
  linarith only [h]

theorem mean_signal (p q : X → ℝ) (k : ℕ) :
    accept (row p q k) (fun x => signal p q (learn x)) =
      ∑ i, (p i - q i) * accept (row p q k) (fun x => learn x i) := by
  unfold signal
  rw [mean_sum (f := fun i x => (p i - q i) * learn x i)]
  simp only [mean_mul]

end Training
open Training

variable {X : Type} [Fintype X] {p q : X → ℝ} {k : ℕ}

/-- The expected trained score dominates the regularized signal energy. -/
theorem train_signal (hp : Law p) (hq : Law q) (hk : 0 < k) :
    energy p q k ≤ accept (tensor (signed p q) k) (fun x => signal p q (learn x)) := by
  rw [mean_signal]
  exact Finset.sum_le_sum fun i _ => mean_learn_lower hp hq hk i

end Joint.Online

#print axioms Joint.Online.train_signal
