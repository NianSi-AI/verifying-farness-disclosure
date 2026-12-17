module

public import Joint.MarkFactor

@[expose] public section

/-!
# First-order expansion uniform in count and degeneracy
-/

noncomputable section
namespace Joint.Stage.Marks

theorem exp_band {x : ℝ} (hx : |x| ≤ 1) :
    0 ≤ Real.exp x - (1+x) ∧ Real.exp x - (1+x) ≤ x^2 := by
  constructor
  · linarith only [Real.add_one_le_exp x]
  · linarith only [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2]

theorem tilt_band {p x : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : |x| ≤ 1) :
    0 ≤ tilt (2*p-1) x - (1-(2*p-1)*x) ∧
    tilt (2*p-1) x - (1-(2*p-1)*x) ≤ x^2 := by
  obtain ⟨hl,hl'⟩ := exp_band (show |-x| ≤ 1 by rwa [abs_neg])
  obtain ⟨hr,hr'⟩ := exp_band hx
  have h := sub_nonneg.mpr hp'
  rw [avg_tilt,avg]
  constructor
  · linarith only [mul_nonneg hp hl,mul_nonneg h hr]
  · linarith only [mul_le_mul_of_nonneg_left hl' hp,mul_le_mul_of_nonneg_left hr' h]

namespace Active
variable {b w e l : ℝ} (z : Active b w e)
include z

theorem tilt_range (hl : 0 ≤ l) (k : ℕ) :
    0 ≤ tilt (bias b e k) (b*l) ∧ tilt (bias b e k) (b*l) ≤ Real.exp l := by
  have hp : 0 ≤ post b e k := by linarith only [(z.posterior k).1]
  have hq := sub_nonneg.mpr (z.posterior k).2
  rw [bias,avg_tilt,avg]
  constructor
  · exact add_nonneg (mul_nonneg hp (Real.exp_pos _).le) (mul_nonneg hq (Real.exp_pos _).le)
  · have hu := Real.exp_le_exp.mpr (mul_le_of_le_one_left hl z.b1)
    have hv := Real.exp_le_exp.mpr (show -(b*l) ≤ l by
      linarith only [hl,mul_nonneg z.b0 hl])
    linarith only [mul_le_mul_of_nonneg_left hu hq,mul_le_mul_of_nonneg_left hv hp]

theorem factor_range (hl : 0 ≤ l) (k j : ℕ) :
    0 ≤ factor b e l k j ∧ factor b e l k j ≤ Real.exp l := by
  obtain ⟨ha,ha'⟩ := z.tilt_range hl (k+j)
  exact ⟨mul_nonneg (z.weight_pos k j).le ha,
    (mul_le_of_le_one_left ha (sub_nonneg.mp (z.weight_bounds k j).1)).trans ha'⟩

theorem expansion (hl : 0 ≤ l) (hw : w+l ≤ 1/100) (k : ℕ) :
    0 ≤ tilt (bias b e k) (b*l) - (1-bias b e k*(b*l)) ∧
    tilt (bias b e k) (b*l) - (1-bias b e k*(b*l)) ≤ b^2*l^2 := by
  have hx : |b*l| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg z.b0 hl)]
    linarith only [hw,z.w0,mul_le_mul_of_nonneg_right z.b1 hl]
  rw [←mul_pow]
  exact tilt_band (by linarith only [(z.posterior k).1]) (z.posterior k).2 hx

theorem empty_zero (hl : 0 ≤ l) (hw : w+l ≤ 1/100) :
    1 ≤ factor b e l 0 0 ∧ factor b e l 0 0 ≤ 1+7*b^2*l*(w+l) := by
  rw [factor,weight_zero z.b0 z.b1,one_mul]
  obtain ⟨h,h'⟩ := z.correction 0
  simp only [O_zero,F_zero,zero_div,zero_sub] at h h'
  obtain ⟨hg,hg'⟩ := z.expansion hl hw 0
  have ht := mul_nonneg z.b0 hl
  constructor
  · linarith only [hg,mul_nonneg h ht]
  · linarith only [hg',mul_le_mul_of_nonneg_right h' ht,sq_nonneg (b*l)]

theorem empty_one (hl : 0 ≤ l) (hw : w+l ≤ 1/100) :
    |factor b e l 1 0 - Real.exp (-(b^2*l))| ≤ 7*b^2*l*(w+l) := by
  rw [factor,weight_zero z.b0 z.b1,one_mul]
  have hx : |-(b^2*l)| ≤ 1 := by
    rw [abs_neg,abs_of_nonneg (mul_nonneg (sq_nonneg _) hl)]
    have hb : b^2 ≤ 1 := pow_le_one₀ z.b0 z.b1
    linarith only [hw,z.w0,mul_le_mul_of_nonneg_right hb hl]
  have he : (-(b^2*l))^2 ≤ b^2*l^2 := by
    rw [neg_sq,mul_pow]
    rw [sq (b^2)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ z.b0 z.b1))
      (sq_nonneg _)
  obtain ⟨hc,hc'⟩ := z.correction 1
  rw [show O b 1 = b by unfold O; ring,show F b 1 = 1 by unfold F; ring,div_one] at hc hc'
  obtain ⟨ht,ht'⟩ := z.expansion hl hw 1
  obtain ⟨ha,ha'⟩ := exp_band hx
  have hz := mul_nonneg z.b0 hl
  have hu := mul_nonneg (mul_nonneg (sq_nonneg b) hl) z.w0
  rw [abs_le]
  constructor <;> linarith only [ha,ha',he,hu,ht,ht',sq_nonneg (b*l),
    mul_nonneg hc hz,mul_le_mul_of_nonneg_right hc' hz]

end Active
end Joint.Stage.Marks
#print axioms Joint.Stage.Marks.Active.factor_range
#print axioms Joint.Stage.Marks.Active.empty_one
