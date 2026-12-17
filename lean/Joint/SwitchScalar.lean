module

public import Joint.SwitchEnvelope

@[expose] public section

/-!
# Scalar bounds for a light pair

The null mass perturbation uses exactly two subtypes. The history
transfer probability is supported on one public pattern. A blind hit
never triggers it.
-/
noncomputable section
namespace Joint.Switch
open Tilt

variable {b η x : ℝ}

def infl (x η : ℝ) (m : ℕ) : ℝ :=
  (Real.exp (-(x*η)) * (1+η)^m + η * Real.exp x * (if m = 0 then 1 else 0)) / (1+η)

def redirect (η : ℝ) (u : Counts) := if u = (1,1) then 2*η/(1+η) else 0

def residual (x b : ℝ) (u v : Counts) :=
  (1 - redirect (b^2) u) * infl x (b^2) (size u + size v) - g b u

theorem redirect_range (hη : 0 ≤ η) (hη' : η ≤ 1/4) (u : Counts) :
    0 ≤ redirect η u ∧ redirect η u ≤ 1 ∧ redirect η u ≤ 2*η := by
  unfold redirect
  split
  · have h : 0 < 1+η := by positivity
    exact ⟨by positivity,(div_le_one h).mpr (by linarith),
      div_le_self (by positivity) (by linarith)⟩
  · exact ⟨le_rfl,zero_le_one,by positivity⟩

theorem infl_succ (hη : 0 ≤ η) (x : ℝ) (m : ℕ) :
    infl x η (m+1) = Real.exp (-(x*η)) * (1+η)^m := by
  simp only [infl,Nat.succ_ne_zero,ite_false,mul_zero,add_zero,pow_succ]
  field_simp

theorem infl_empty {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hη : 0 ≤ η) (hη' : η ≤ 1/4) :
    |infl x η 0 - 1| ≤ η*x^2 := by
  have hp : |x| ≤ 1 := by rwa [abs_of_nonneg hx]
  have hm : |-(x*η)| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
    nlinarith
  have hh := Real.abs_exp_sub_one_sub_id_le hm
  have hk := Real.abs_exp_sub_one_sub_id_le hp
  have ht : 0 < 1+η := by positivity
  simp only [infl,pow_zero,mul_one,ite_true]
  rw [div_sub_one ht.ne',abs_div,abs_of_pos ht,div_le_iff₀ ht]
  rw [abs_le] at hh hk ⊢
  constructor <;> nlinarith only [hh.1, hh.2,
    mul_le_mul_of_nonneg_left hk.1 hη,mul_le_mul_of_nonneg_left hk.2 hη]

theorem pow_shift (hη : 0 ≤ η) (hη' : η ≤ 1) (m : ℕ) :
    (1+η)^m - 1 ≤ (2:ℝ)^m * η := by
  induction m with
  | zero => simpa using hη
  | succ m ih =>
    rw [pow_succ,pow_succ]
    have h : (1+η)^m ≤ (2:ℝ)^m := pow_le_pow_left₀ (by positivity) (by linarith) m
    nlinarith only [ih,mul_le_mul_of_nonneg_right h hη]

theorem infl_pos_le (hx : 0 ≤ x) (hη : 0 ≤ η) (hη' : η ≤ 1/4) (m : ℕ) :
    0 ≤ infl x η (m+1) ∧ infl x η (m+1) ≤ (2:ℝ)^m := by
  rw [infl_succ hη]
  exact ⟨by positivity, (mul_le_of_le_one_left (by positivity)
    (Real.exp_le_one_iff.mpr (by simp [mul_nonneg hx hη]))).trans
    (pow_le_pow_left₀ (by positivity) (by linarith) m)⟩

theorem infl_error (hx : 0 ≤ x) (hx' : x ≤ 1) (hη : 0 ≤ η) (hη' : η ≤ 1/4)
    (m : ℕ) : |infl x η m - 1| ≤ (2:ℝ)^m * η := by
  cases m with
  | zero =>
    simpa using (infl_empty hx hx' hη hη').trans
      (mul_le_of_le_one_right hη (show x^2 ≤ 1 by nlinarith))
  | succ m =>
    rw [infl_succ hη,abs_le]
    have hi : 1 ≤ (1+η)^m := one_le_pow₀ (by linarith)
    constructor
    · have h₂ : 1 ≤ (2:ℝ)^(m+1) := one_le_pow₀ (by norm_num)
      linarith only [le_mul_of_one_le_right (Real.exp_pos (-(x*η))).le hi,
        Real.one_sub_le_exp_neg (x*η),mul_le_of_le_one_left hη hx',
        le_mul_of_one_le_left hη h₂]
    · have h := mul_le_of_le_one_left (pow_nonneg (show 0 ≤ 1+η by positivity) m)
        (Real.exp_le_one_iff.mpr (show -(x*η) ≤ 0 by simp [mul_nonneg hx hη]))
      rw [pow_succ]
      linarith only [h,pow_shift hη (by linarith) m,show 0 ≤ (2:ℝ)^m * η by positivity]

theorem g_lower (hb : 0 ≤ b) (hb' : b ≤ 1/2) (u : Counts) :
    (1/2:ℝ)^size u ≤ g b u := by
  have h₁ : (1/2:ℝ) ≤ 1+b := by linarith
  have h₂ : (1/2:ℝ) ≤ 1-b := by linarith
  have h (i j : ℕ) {v w : ℝ} (hv : 1/2 ≤ v) (hw : 1/2 ≤ w) :
      (1/2:ℝ)^(i+j) ≤ v^i * w^j := by
    rw [pow_add]
    gcongr
  unfold g size
  linarith only [h u.1 u.2 h₁ h₂, h u.1 u.2 h₂ h₁]

theorem cap_error (hb : 0 ≤ b) (hb' : b ≤ 1/2) (m : ℕ) :
    0 ≤ cap b m - 1 ∧ cap b m - 1 ≤ (2:ℝ)^m*b^2 := by
  induction m with
  | zero => simp [cap]; nlinarith
  | succ m ih =>
    have h := pow_diff_geometric hb hb' m
    have he : cap b (m+1) - 1 =
        cap b m - 1 + b/2*((1+b)^m-(1-b)^m) := by
      unfold cap
      rw [pow_succ,pow_succ]
      ring
    rw [he, pow_succ]
    constructor
    · exact add_nonneg ih.1 (mul_nonneg (by positivity) (pow_diff_nonneg hb hb' m))
    · nlinarith only [ih.2,mul_le_mul_of_nonneg_left h hb, sq_nonneg b]

theorem g_error (hb : 0 ≤ b) (hb' : b ≤ 1/2) (u : Counts) :
    |g b u - 1| ≤ 2*(2:ℝ)^size u * b^2 := by
  have hc := cap_error hb hb' (size u)
  have h := cap_sub_g_le hb hb' u
  change cap b (size u) - g b u ≤ (2:ℝ)^(size u+1)*b^2 at h
  rw [pow_succ] at h
  have hk : g b u ≤ cap b (size u) := g_le_cap hb hb' u
  exact abs_le.mpr ⟨by linarith only [h,hc.1],by linarith only [hk,hc.1,hc.2]⟩

end Joint.Switch
#print axioms Joint.Switch.infl_empty
#print axioms Joint.Switch.g_error
