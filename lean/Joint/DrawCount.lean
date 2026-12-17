module

public import Joint.DrawAverage

@[expose] public section

/-!
# Two elementary bounds for the original prior

An expensive assignment is controlled by its expected mask mass.
A shortage of rows carrying a binary certificate is controlled by
the centered second moment of the independent indicators.
-/

noncomputable section
namespace Joint.Stage.Draw
open Online Decision
open scoped Classical
variable {A : Type} [Fintype A] {w : A → ℝ} {N : ℕ}

theorem union_cost (hw : Law w) (P Q : A → Prop) :
    prob w (fun a => P a ∨ Q a) ≤ prob w P + prob w Q := by
  rw [prob_eq,prob_eq,prob_eq,← avg_add]
  apply accept_mono hw
  intro a
  by_cases hp : P a <;> by_cases hq : Q a <;> simp [hp,hq]

theorem expensive_bound (hw : Law w) {price : A → ℝ} (hp : ∀ z, 0 ≤ price z)
    (hm : (N:ℝ) * accept w price ≤ 1/100) :
    prob (tensor w N) (fun θ => 1/2 < ∑ i, price (θ i)) ≤ 1/50 := by
  rw [prob_eq]
  calc
    _ ≤ accept (tensor w N) (fun θ => 2 * ∑ i, price (θ i)) := by
      apply accept_mono (tensor_law hw N)
      intro θ
      split
      next h => linarith only [h]
      · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hp (θ i))
    _ ≤ _ := by rw [avg_scale,iid_total hw]; linarith only [hm]

/-- If a binary score has mean at least 3/4, its empirical average is
below 1/2 with probability at most 4/N. -/
theorem few_bound (hw : Law w) {score : A → ℝ} (hscore : ∀ z, (score z)^2 = score z)
    (hm : 3/4 ≤ accept w score) (hN : 0 < N) :
    prob (tensor w N) (fun θ => (∑ i, score (θ i)) < (N:ℝ)/2) ≤ 4/(N:ℝ) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hv : accept w (fun a => (score a)^2) - (accept w score)^2 ≤ 1/4 := by
    simp only [hscore]
    nlinarith only [sq_nonneg (accept w score-1/2)]
  apply le_of_mul_le_mul_left _ (show 0 < ((N:ℝ)/4)^2 by positivity)
  rw [prob_eq,← avg_scale]
  calc
    _ ≤ accept (tensor w N) (fun θ =>
        ((∑ i, score (θ i)) + -((N:ℝ) * accept w score))^2) := by
      apply accept_mono (tensor_law hw N)
      intro θ
      split
      next h =>
        rw [mul_one]
        have he : (N:ℝ)/4 ≤ -((∑ i, score (θ i)) + -((N:ℝ) * accept w score)) := by
          linarith only [h,mul_le_mul_of_nonneg_left hm hn.le]
        simpa only [neg_sq] using pow_le_pow_left₀ (by positivity) he 2
      · rw [mul_zero]
        exact sq_nonneg _
    _ ≤ (N:ℝ)*(1/4) := by
      rw [iid_square hw,add_neg_cancel]
      simpa only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]
        using mul_le_mul_of_nonneg_left hv hn.le
    _ = _ := by field_simp

end Joint.Stage.Draw

#print axioms Joint.Stage.Draw.expensive_bound
#print axioms Joint.Stage.Draw.few_bound
