module

public import Joint.SwitchScalar

@[expose] public section

/-!
# The exceptional public pattern and the terms of order at least three

The archive density is unchanged at zero and one observations. At two
public observations the redirection cancels the full first-order change.
-/
noncomputable section
namespace Joint.Switch
open Tilt

variable {b x : ℝ}

theorem small_b (hb : 0 ≤ b) (hb' : b ≤ 1/2) : b^2 ≤ 1/4 := by nlinarith

theorem no_redirect {u : Counts} (hu : size u ≤ 1) (η : ℝ) : redirect η u = 0 := by
  unfold redirect
  exact ite_eq_right fun h => by rw [h] at hu; norm_num [size] at hu

theorem g_small {u : Counts} (hu : size u ≤ 1) (b : ℝ) : g b u = 1 := by
  rw [← cap_eq_g_of_small b hu]
  unfold size at hu
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu with h|h <;> rw [h] <;> unfold cap <;> ring

theorem infl_one (x b : ℝ) : infl x (b^2) 1 = Real.exp (-(x*b^2)) := by
  simpa using infl_succ (sq_nonneg b) x 0

theorem cancel_two {u : Counts} (hu : size u = 2) (x b : ℝ) :
    (1-redirect (b^2) u)*infl x (b^2) 2 = g b u * Real.exp (-(x*b^2)) := by
  rw [infl_succ (sq_nonneg b) x 1]
  rcases u with ⟨i,j⟩
  change i+j = 2 at hu
  rcases (show (i=0 ∧ j=2) ∨ (i=1 ∧ j=1) ∨ (i=2 ∧ j=0) by omega) with h|h|h
  all_goals
    obtain ⟨rfl,rfl⟩ := h
    norm_num [g,redirect]
  all_goals
    first | ring1 | (field_simp; ring)

theorem g_at_two {u : Counts} (hu : size u = 2) (hb : 0 ≤ b) (hb' : b ≤ 1/2) :
    g b u ≤ 2 := by
  have h : g b u ≤ cap b (size u) := g_le_cap hb hb' u
  rw [hu] at h
  unfold cap at h
  nlinarith only [small_b hb hb',h]

theorem residual_large (hx : 0 ≤ x) (hx' : x ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (u v : Counts) :
    |residual x b u v| ≤ 6 * 2^(size u + size v) * b^2 := by
  have hi := infl_error hx hx' (sq_nonneg b) (small_b hb hb') (size u+size v)
  obtain ⟨hr,hr',hr2⟩ := redirect_range (sq_nonneg b) (small_b hb hb') u
  have hg := g_error hb hb' u
  have hm : (2:ℝ)^size u ≤ 2^(size u+size v) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hp : (1:ℝ) ≤ 2^(size u+size v) := one_le_pow₀ (by norm_num)
  have hh := abs_le.mp hi
  have hf := abs_le.mp hg
  have h₁ := mul_le_mul_of_nonneg_left hh.1 (sub_nonneg.mpr hr')
  have h₂ := mul_le_mul_of_nonneg_left hh.2 (sub_nonneg.mpr hr')
  have h₃ := mul_nonneg hr (show 0 ≤ 2^(size u+size v) * b^2 by positivity)
  have h₄ := mul_le_mul_of_nonneg_right hm (sq_nonneg b)
  have h₅ := mul_le_mul_of_nonneg_right hp (sq_nonneg b)
  unfold residual
  rw [abs_le]
  constructor <;> linarith only [hf.1,hf.2,h₁,h₂,h₃,h₄,h₅,hr,hr2,sq_nonneg b]

theorem residual_zero {u v : Counts} (hm : size u + size v = 0)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1/2) :
    |residual x b u v| ≤ b^2*x^2 := by
  have hu : size u ≤ 1 := by omega
  rw [residual,hm,no_redirect hu,g_small hu,sub_zero,one_mul]
  exact infl_empty hx hx' (sq_nonneg b) (small_b hb hb')

theorem neg_exp_bound (hx : 0 ≤ x) (b : ℝ) :
    |Real.exp (-(x*b^2))-1| ≤ x*b^2 := by
  have h : 0 ≤ x*b^2 := by positivity
  have hl : Real.exp (-(x*b^2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)
  rw [abs_le]
  constructor <;> linarith only [hl,Real.one_sub_le_exp_neg (x*b^2),h]

theorem residual_one {u v : Counts} (hm : size u + size v = 1)
    (hx : 0 ≤ x) (b : ℝ) : |residual x b u v| ≤ x*b^2 := by
  have hu : size u ≤ 1 := by omega
  rw [residual,hm,no_redirect hu,g_small hu,sub_zero,one_mul,infl_one]
  exact neg_exp_bound hx b

theorem residual_public {u v : Counts} (hm : size u + size v = 2)
    (hv : size v = 0) (hx : 0 ≤ x) (hb : 0 ≤ b) (hb' : b ≤ 1/2) :
    |residual x b u v| ≤ 2*(x*b^2) := by
  have hu : size u = 2 := by omega
  rw [residual,hm,cancel_two hu,← mul_sub_one,abs_mul,abs_of_nonneg (g_nonneg hb hb' u)]
  exact mul_le_mul (g_at_two hu hb hb') (neg_exp_bound hx b) (abs_nonneg _) (by norm_num)

theorem residual_special {u v : Counts} (hm : size u + size v = 2) (hv : size v ≠ 0)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1/2) :
    |residual x b u v| ≤ 4*b^2 := by
  have hu : size u ≤ 1 := by omega
  rw [residual,hm,no_redirect hu,g_small hu,sub_zero,one_mul]
  exact (infl_error hx hx' (sq_nonneg b) (small_b hb hb') 2).trans (by norm_num)

end Joint.Switch
#print axioms Joint.Switch.cancel_two
#print axioms Joint.Switch.residual_large
