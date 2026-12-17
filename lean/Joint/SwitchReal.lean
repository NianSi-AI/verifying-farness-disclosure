module

public import Joint.SwitchExact

@[expose] public section

/-!
# The genuine side with an arbitrary short-history mask

No upper bound on the ratio between the archive plus history plus blind
effort and the mask scale is imposed. Its exponential appears explicitly.
-/
noncomputable section
namespace Joint.Switch
open Estimate

variable {a y z d N b : ℝ} (P : Sparse a y z N d d b)
include P

theorem real_mask (hw : a+z+y ≤ N) (hdw : d ≤ a+z+y) :
    Charge (fun i => P.pop.genuine i - P.pop.model.hybrid i) P.pop.model.hybrid
      (200 * (b^4*z*(a+z+y)^2/N^2*Real.exp ((a+z+y)/d)) / N) := by
  have hN := P.hN
  have hd := P.hd
  have hz := P.hz
  have hw0 := add_nonneg (add_nonneg P.ha hz) P.hy
  have hx := P.pop.blind_middle P.middle_pos
    (P.pop.A.blind_middle P.pop.B P.pop.D
      (moments P.ha hN P.hb hd) (moments P.hy hN P.hb hd) (moments hz hN P.hb hd))
  have hh := drift_le hw0 hd P.hdN
  have hd' : drift (a+z+y) N d = drift a N d + drift y N d + drift z N d := by
    unfold drift; ring
  have hi : inc (a+z+y) N d b = inc a N d b + inc y N d b + inc z N d b := by
    unfold inc; ring
  rw [hd'] at hh
  have i₀ := add_nonneg (inc_nonneg P.ha hd N b) (inc_nonneg P.hy hd N b)
  have i₁ := inc_nonneg hz hd N b
  have he := Real.exp_le_exp.mpr hh
  have hi1 : inc a N d b + inc y N d b + inc z N d b ≤ 1 := by
    rw [← hi, inc]
    have hb : b^2 ≤ 1 := by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg b) P.hb.le 2
    refine (div_le_one (by positivity)).mpr ?_
    exact (mul_le_of_le_one_right (by positivity) hb).trans
      ((mul_le_mul hw P.hdN hd.le hN.le).trans_eq (sq _).symm)
  have hc := cosh_diff i₀ (le_add_of_nonneg_right i₁) hi1
  rw [add_sub_cancel_left] at hc
  apply hx.mono
  calc
    _ ≤ Real.exp ((a+z+y)/d) * (2 * (inc a N d b + inc y N d b + inc z N d b) *
        inc z N d b) / P.pop.M :=
      div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right he (by positivity))) P.pop.hM
    _ ≤ _ := by
      rw [← hi]
      change Real.exp _ * (2*inc (a+z+y) N d b * inc z N d b)/(d/(100*N)) ≤ _
      unfold inc
      calc
        _ = 200 * (b^4*z*((a+z+y)*d)/N^2*Real.exp ((a+z+y)/d)) / N := by field_simp; ring
        _ ≤ _ := by rw [sq (a+z+y)]; gcongr

theorem real_long (hx : (a+z)/N ≤ 1/8) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (hy : a+z ≤ y) :
    Charge (fun i => P.pop.genuine i - P.pop.model.hybrid i) P.pop.model.hybrid
      (17 * min (b^2*z) (b^4*z*y/N) / N) := by
  have hz := P.hz
  have hN := P.hN
  have ha := P.ha
  have hy0 := P.hy
  have hz' : z ≤ y := (le_add_of_nonneg_left ha).trans hy
  have hu : b^2*z/N ≤ 1 := by
    calc
      _ ≤ (a+z)/N := div_le_div_of_nonneg_right
        ((mul_le_of_le_one_left hz (by linarith only [small_b hb hb'])).trans
          (le_add_of_nonneg_left ha)) hN.le
      _ ≤ _ := by linarith only [hx]
  apply (P.long_charge hu).mono
  rw [le_div_iff₀ hN,mul_min_of_nonneg _ _ (by norm_num)]
  have h₁ := mul_le_mul_of_nonneg_left hu (show 0 ≤ b^2*z by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hz' (show 0 ≤ b^4*z/N by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (show a+y ≤ 2*y by linarith)
    (show 0 ≤ b^4*z/N by positivity)
  rw [mul_comm _ N,mul_add]
  have hEq : N * (b^2*z/N)^2 = b^4*z/N*z := by field_simp
  have hEq' : b^2*z*(b^2*z/N) = b^4*z/N*z := by ring
  rw [hEq]
  rw [hEq'] at h₁
  apply le_min
  · apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) hN.le) _)
    rw [one_mul,show N*(2*(b^2*z/N))=2*(b^2*z) by field_simp]
    linarith only [h₁,show 0 ≤ b^2*z by positivity]
  · apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) hN.le) _)
    rw [show N*(4*b^2*(a+y)/N*(2*(b^2*z/N)))=8*(b^4*z/N*(a+y)) by field_simp; ring]
    rw [show b^4*z*y/N=b^4*z/N*y by ring]
    linarith only [h₂,h₃]

end Joint.Switch
#print axioms Joint.Switch.real_mask
#print axioms Joint.Switch.real_long
