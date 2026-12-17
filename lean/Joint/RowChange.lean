module

public import Joint.RowBalance

@[expose] public section

/-!
# One-step change of density

The reference hit probability is c and its conditional sign mean is a.
The incoming null is fair with hit probability (1+e)c. At a selected
step all hit masses are matched exactly after removing the switched
mass. Misses are unchanged by selection.
-/
noncomputable section
namespace Joint.Stage.Rows

def changeAt (c e a : ℝ) (u : Bool) : Entry → ℝ
  | none => -(c*e)/(1-c)
  | some x => if u then 0
      else (e-a*endpoint (some x))/(1+a*endpoint (some x))

variable {c e a : ℝ}

theorem forward_plus (ha : |a| ≤ 1/2) : 1/2 ≤ 1+a := by linarith only [(abs_le.mp ha).1]
theorem forward_minus (ha : |a| ≤ 1/2) : 1/2 ≤ 1-a := by linarith only [(abs_le.mp ha).2]

theorem mul_change_none (hc : c < 1) (e : ℝ) (u : Bool) :
    (1-c)*changeAt c e a u none = -(c*e) := by
  rw [changeAt,mul_div_cancel₀ _ (sub_pos.mpr hc).ne']

theorem mul_change_hit (ha : |a| ≤ 1/2) (c e : ℝ) (x : Bool) :
    (1+a*endpoint (some x))*changeAt c e a false (some x) =
      e-a*endpoint (some x) := by
  have hh : 0 < 1+a*endpoint (some x) := by
    cases x <;> simp [endpoint] <;> linarith only [forward_plus ha,forward_minus ha]
  simp only [changeAt,Bool.false_eq_true,ite_false,mul_div_cancel₀ _ hh.ne']

theorem mean_change (hc : c < 1) (ha : |a| ≤ 1/2) (e : ℝ) (u : Bool) :
    accept (trial c a) (changeAt c e a u) = if u then -(c*e) else 0 := by
  rw [trial_mean,mul_change_none hc]
  cases u
  · have h₁ := mul_change_hit ha c e true
    have h₂ := mul_change_hit ha c e false
    simp only [endpoint,mul_one,mul_neg,←sub_eq_add_neg,sub_neg_eq_add] at h₁ h₂
    rw [ite_eq_right (by simp)]
    linear_combination c/2*h₁ + c/2*h₂
  · simp [changeAt]

theorem step_deviation (hc : c < 1) (ha : |a| ≤ 1/2) (e : ℝ) (z : Entry) :
    trial c a z * (1+changeAt c e a false z) = fair (c*(1+e)) z := by
  cases z with
  | none =>
    change (1-c)*(1+_) = 1-c*(1+e)
    rw [mul_add,mul_change_none hc]
    ring
  | some x =>
    rw [trial_density c a,fair_hit,fair_hit]
    linear_combination c/2*(mul_change_hit ha c e x)

theorem square_miss (hc : c ≤ 1/2) (e a : ℝ) (u : Bool) :
    (1-c)*(changeAt c e a u none)^2 ≤ 2*c^2*e^2 := by
  have he := mul_change_none (a := a) (show c < 1 by linarith) e u
  have hh := congrArg (· ^2) he
  simp only [mul_pow,neg_sq] at hh
  linarith only [hh,mul_nonneg
    (mul_nonneg (show 0 ≤ 1-c by linarith) (show 0 ≤ 1-2*c by linarith))
    (sq_nonneg (changeAt c e a u none))]

theorem square_hit (ha : |a| ≤ 1/2) (c e : ℝ) (x : Bool) :
    (1+a*endpoint (some x))*(changeAt c e a false (some x))^2 ≤
      2*(e-a*endpoint (some x))^2 := by
  have he := mul_change_hit ha c e x
  have hh := congrArg (· ^2) he
  rw [mul_pow] at hh
  have hp : 1/2 ≤ 1+a*endpoint (some x) := by
    cases x <;> simp [endpoint] <;> linarith only [forward_plus ha,forward_minus ha]
  linarith only [hh,mul_nonneg
    (mul_nonneg (show 0 ≤ 1+a*endpoint (some x) by linarith only [hp])
      (show 0 ≤ 2*(1+a*endpoint (some x))-1 by linarith only [hp]))
    (sq_nonneg (changeAt c e a false (some x)))]

def stepVar (c e a : ℝ) (u : Bool) :=
  accept (trial c a) (fun z => (changeAt c e a u z)^2)

theorem selected_variance (hc : c ≤ 1/2) (e a : ℝ) :
    stepVar c e a true ≤ 2*c^2*e^2 := by
  rw [stepVar,trial_mean]
  simpa [changeAt] using square_miss hc e a true

theorem step_variance (hc : 0 ≤ c) (hc' : c ≤ 1/2) (ha : |a| ≤ 1/2)
    (e : ℝ) (u : Bool) : stepVar c e a u ≤ 3*c*e^2 + 2*c*a^2 := by
  have h := mul_nonneg (mul_nonneg hc (show 0 ≤ 1-2*c by linarith)) (sq_nonneg e)
  cases u
  · have h₁ := square_hit ha c e true
    have h₂ := square_hit ha c e false
    simp only [endpoint,mul_one,mul_neg,←sub_eq_add_neg,sub_neg_eq_add] at h₁ h₂
    rw [stepVar,trial_mean]
    linarith only [h,square_miss hc' e a false,mul_le_mul_of_nonneg_left h₁ hc,
      mul_le_mul_of_nonneg_left h₂ hc]
  · linarith only [h,selected_variance hc' e a,mul_nonneg hc (sq_nonneg e),
      mul_nonneg hc (sq_nonneg a)]

end Joint.Stage.Rows
