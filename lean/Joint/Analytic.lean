module

public import Joint.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Exponential and hyperbolic bounds for the moment kernels

The two first-order remainders at opposite arguments cancel their linear
terms in the even part. For the increment we use the two tangent inequalities
at the upper endpoint, so the factor `x - y` is retained even when it is tiny.
-/

namespace Joint

theorem exp_small {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : Real.exp x - 1 ≤ 2 * x := by
  have h := (abs_le.mp (Real.abs_exp_sub_one_le (x := x) (by rwa [abs_of_nonneg hx]))).2
  rwa [abs_of_nonneg hx] at h

theorem cosh_small {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : Real.cosh x - 1 ≤ x ^ 2 := by
  have hp : |x| ≤ 1 := by rwa [abs_of_nonneg hx]
  have hm : |-x| ≤ 1 := by rwa [abs_neg]
  rw [Real.cosh_eq]
  linarith only [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le hp)).2,
    (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hm)).2]

theorem sinh_small {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : Real.sinh x ≤ 2 * x := by
  rw [Real.sinh_eq]
  linarith only [hx, exp_small hx hx1, Real.one_sub_le_exp_neg x]

private theorem exp_tangent (x y : ℝ) : (y - x + 1) * Real.exp x ≤ Real.exp y := by
  simpa only [← Real.exp_add, sub_add_cancel] using
    mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y - x)) (Real.exp_pos x).le

theorem cosh_diff {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 1) :
    Real.cosh x - Real.cosh y ≤ 2 * x * (x - y) := by
  calc
    _ ≤ Real.sinh x * (x - y) := by
      rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq]
      linarith only [exp_tangent x y, exp_tangent (-x) (-y)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sinh_small (hy.trans hyx) hx) (sub_nonneg.mpr hyx)

theorem min_exp_small {x : ℝ} (hx : 0 ≤ x) :
    min 1 (2 * (Real.exp x - 1)) ≤ min 1 (4 * x) := by
  refine le_min (min_le_left _ _) ?_
  rcases le_total x 1 with h | h
  · exact (min_le_right _ _).trans (by linarith only [exp_small hx h])
  · exact (min_le_left _ _).trans (by linarith only [h])

/-- The logarithmic cutoff gives a square-root bound for every positive scale. -/
theorem exp_log_envelope {B y : ℝ} (hB : 0 < B) (hy : y ≤ (1 + Real.log (1 / B)) / 2) :
    B * Real.exp y ≤ Real.sqrt (Real.exp 1 * B) := by
  rw [Real.log_div one_ne_zero hB.ne', Real.log_one] at hy
  apply Real.le_sqrt_of_sq_le
  calc
    (B * Real.exp y) ^ 2 = Real.exp (Real.log B + y + (Real.log B + y)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hB, sq]
    _ ≤ Real.exp (1 + Real.log B) := Real.exp_le_exp.mpr (by linarith only [hy])
    _ = _ := by rw [Real.exp_add, Real.exp_log hB]

/-- At eight times the logarithmic cutoff the normalized exponential tail is at most `1/e`. -/
theorem exp_neg_log_envelope {B x : ℝ} (hB : 0 < B) (hx : 8 * (1 + Real.log (1 / B)) ≤ x) :
    Real.exp (-x / 8) / B ≤ Real.exp (-1) := by
  rw [Real.log_div one_ne_zero hB.ne', Real.log_one] at hx
  calc
    _ = Real.exp (-x / 8 - Real.log B) := by rw [Real.exp_sub, Real.exp_log hB]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hx])

end Joint

#print axioms Joint.exp_small
#print axioms Joint.cosh_small
#print axioms Joint.sinh_small
#print axioms Joint.cosh_diff
#print axioms Joint.min_exp_small
#print axioms Joint.exp_log_envelope
#print axioms Joint.exp_neg_log_envelope
