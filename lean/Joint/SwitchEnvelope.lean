module

public import Joint.Tilt
public import Joint.MissingGap

@[expose] public section

/-!
# A common Poisson envelope for the one-sided switch

Use a pair of unit-intensity fair counts to dominate the squared light
law relative to any of the masks. This is a multiplicative identity,
including for vanishing effort. It avoids separate definitions of
likelihood ratios at zero counts or at events of probability zero.
-/
noncomputable section
namespace Joint.Switch
open Estimate Tilt

def size (u : Counts) := u.1 + u.2
def ref : Counts → ℝ := pair 1 1 0

theorem ref_law : Law ref := pair_law (by norm_num) (by norm_num) (by norm_num)

/-- The factorials of the individual endpoints are independent of the scale. -/
theorem fair_form (t u : ℝ) (c : Counts) :
    pair t u 0 c =
      Real.exp (-(t*u)) * (t*u/2)^size c / ((c.1.factorial : ℝ)*c.2.factorial) := by
  rw [pair_form, size, pow_add]
  simp

theorem envelope_identity {N d : ℝ} (hN : 0 < N) (hd : 0 < d) (t : ℝ) (c : Counts) :
    flat t N c ^ 2 =
      flat t d c * ref c * Real.exp (1+t/d-2*t/N) * (t*d/N^2)^size c := by
  unfold flat ref
  rw [fair_form,fair_form,fair_form]
  have h₁ : ((t*(1/N)/2)^size c) ^ 2 =
      (t*(1/d)/2)^size c * (1*1/2)^size c * (t*d/N^2)^size c := by
    rw [← mul_pow,← mul_pow,← pow_mul,mul_comm (size c),pow_mul]
    congr 1
    field_simp
  have h₂ : Real.exp (-(t*(1/N)))^2 =
      Real.exp (-(t*(1/d))) * Real.exp (-(1*1)) * Real.exp (1+t/d-2*t/N) := by
    rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [div_pow, mul_pow, h₁,h₂]
  ring

theorem envelope {N d t : ℝ} (hN : 0 < N) (hd : 0 < d) (ht : 0 ≤ t)
    (htd : t ≤ d) (c : Counts) :
    flat t N c ^ 2 ≤ flat t d c * ref c * 9 * (t*d/N^2)^size c := by
  have he : Real.exp (1+t/d-2*t/N) ≤ 9 := by
    calc
      _ ≤ Real.exp (1+1) := Real.exp_le_exp.mpr (by
        linarith only [(div_le_one hd).mpr htd, show 0 ≤ 2*t/N by positivity])
      _ ≤ 9 := by
        rw [Real.exp_add, ← sq]
        exact (pow_le_pow_left₀ (Real.exp_pos _).le
          (show Real.exp 1 ≤ 3 by linarith only [exp_small zero_le_one le_rfl]) 2).trans
          (by norm_num)
  rw [envelope_identity hN hd]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (mul_nonneg ((flat_law ht hd).1 c) (ref_law.1 c))) (by positivity)

theorem two_blocks {N d a z : ℝ} (hN : 0 < N) (hd : 0 < d)
    (ha : 0 ≤ a) (hz : 0 ≤ z) (hx : a+z ≤ d) (u v : Counts) :
    (flat a N u * flat z N v)^2 ≤
      (flat a d u * flat z d v) * (ref u * ref v) * 81 *
      ((a*d/N^2)^size u * (z*d/N^2)^size v) := by
  rw [mul_pow]
  have h := envelope hN hd ha (by linarith : a ≤ d) u
  have k := envelope hN hd hz (by linarith : z ≤ d) v
  exact (mul_le_mul h k (sq_nonneg _) ((sq_nonneg _).trans h)).trans_eq (by ring)

end Joint.Switch
#print axioms Joint.Switch.two_blocks
