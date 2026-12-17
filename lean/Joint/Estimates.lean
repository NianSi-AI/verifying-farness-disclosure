module

public import Joint.Block

@[expose] public section

/-!
Uniform estimates for two unknown mass scales. The symbols N,d,q are
inverse pair masses. Efforts can vanish. All constants here are explicit.
-/
noncomputable section
namespace Joint
namespace Estimate

variable {t N j b d q a y z : ℝ}

def flat (t N : ℝ) : Counts → ℝ := pair t (1/N) 0

def lit (ht : 0 ≤ t) (hN : 0 < N) (hb : |b| < 1) : Signal Counts :=
  coins ht (one_div_pos.mpr hN) hb

def drift (t N j : ℝ) : ℝ := t/j * (1-j/N)^2
def inc (t N j b : ℝ) : ℝ := t*j*b^2/N^2

theorem flat_law (ht : 0 ≤ t) (hN : 0 < N) : Law (flat t N) :=
  pair_law ht (one_div_pos.mpr hN) (by norm_num)

theorem moments (ht : 0 ≤ t) (hN : 0 < N) (hb : |b| < 1) (hj : 0 < j) :
    (lit ht hN hb).Moments (flat t j) (drift t N j) (inc t N j b) := by
  have hx := coins_moments ht (one_div_pos.mpr hN) hb (one_div_pos.mpr hj)
  rw [show t * (1/N - 1/j)^2 / (1/j) = drift t N j by unfold drift;field_simp;ring,
      show t * (1/N)^2*b^2/(1/j) = inc t N j b by unfold inc;field_simp] at hx
  exact hx

theorem same (ht : 0 ≤ t) (hN : 0 < N) (hb : |b| < 1) :
    (lit ht hN hb).Moments (flat t N) 0 (b^2*t/N) := by
  have hx := coins_same ht (one_div_pos.mpr hN) hb
  rw [show t*(1/N)*b^2=b^2*t/N by ring] at hx
  exact hx

theorem inc_nonneg (ht : 0 ≤ t) (hj : 0 < j) (N b : ℝ) : 0 ≤ inc t N j b := by
  unfold inc
  positivity

theorem drift_nonneg (ht : 0 ≤ t) (hj : 0 < j) (N : ℝ) : 0 ≤ drift t N j := by
  unfold drift
  positivity

theorem drift_inc_le (ht : 0 ≤ t) (hj : 0 < j) (hjN : j ≤ N) (hb : |b| < 1) :
    drift t N j + inc t N j b ≤ t/j := by
  have hN := hj.trans_le hjN
  have h₁ : b^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg b) hb.le 2
  have h₂ : 0 ≤ j/N := by positivity
  have h₃ : j/N ≤ 1 := (div_le_one hN).mpr hjN
  calc
    _ = t/j * ((1-j/N)^2+(j/N)^2*b^2) := by unfold drift inc; field_simp
    _ ≤ _ := by
      apply mul_le_of_le_one_right (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (j/N)),
        mul_le_mul_of_nonneg_left h₃ h₂]

theorem drift_le (ht : 0 ≤ t) (hj : 0 < j) (hjN : j ≤ N) :
    drift t N j ≤ t/j := by
  simpa [inc] using drift_inc_le ht hj hjN (b := (0:ℝ)) (by norm_num)

theorem archive (ht : 0 ≤ t) (hN : 0 < N) (hb : |b| < 1)
    (hj : 0 < j) (hjN : j ≤ N) (htj : t ≤ j) :
    Charge (fun u => (lit ht hN hb).mix u - flat t N u) (flat t j)
      (3*(inc t N j b)^2) := by
  have hx := (moments ht hN hb hj).archive
  have he := (drift_inc_le ht hj hjN hb).trans ((div_le_one hj).mpr htj)
  have hi := inc_nonneg ht hj N b
  have hd := drift_nonneg ht hj N
  have hd1 : drift t N j ≤ 1 := by linarith only [hi,he]
  have hi1 : inc t N j b ≤ 1 := by linarith only [hd,he]
  exact hx.mono (mul_le_mul (show Real.exp (drift t N j) ≤ 3 by
    linarith only [exp_small hd hd1,hd1]) (cosh_small hi hi1)
      (nonneg_of_mul_nonneg_right hx.nonneg (Real.exp_pos _)) (by norm_num))

theorem archive_same (ht : 0 ≤ t) (hN : 0 < N) (hb : |b| < 1) (htN : t ≤ N) :
    Charge (fun u => (lit ht hN hb).mix u - flat t N u) (flat t N) ((b^2*t/N)^2) := by
  have h := (same ht hN hb).archive
  rw [Real.exp_zero,one_mul] at h
  have h₁ : b^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg b) hb.le 2
  exact h.mono (cosh_small (by positivity)
    ((div_le_one hN).mpr ((mul_le_of_le_one_left ht h₁).trans htN)))

theorem history {X : Type*} (A : Signal X) (ht : 0 ≤ t) (hN : 0 < N) (hb : |b| < 1)
    (hj : 0 < j) (hjN : j ≤ N) (htj : t ≤ j) (i : X) :
    Charge (A.report (lit ht hN hb) i) (flat t j) 3 := by
  have he := (drift_inc_le ht hj hjN hb).trans ((div_le_one hj).mpr htj)
  have h := A.report_charge _ (moments ht hN hb hj) i
  exact h.mono ((Real.exp_le_exp.mpr he).trans (by linarith only [Real.exp_one_lt_d9]))

theorem flat_chi (ht : 0 ≤ t) (hN : 0 < N) (hj : 0 < j)
    {k : ℝ} (h : t*j*(1/N-1/j)^2 ≤ k) (hk : k ≤ 1) :
    Charge (fun i => flat t N i - flat t j i) (flat t j) (2*k) := by
  have hr : Cross (flat t N) (flat t N) (flat t j) (t*j*(1/N-1/j)^2) := by
    rw [show t*j*(1/N-1/j)^2 = t*((1/N-1/j)*(1/N-1/j)+(1/N)*(1/N)*0*0)/(1/j)
      by field_simp;ring]
    exact pair_cross ht (one_div_pos.mpr hN) (one_div_pos.mpr hN) (one_div_pos.mpr hj)
      (by norm_num) (by norm_num)
  have hs := hr.chi (flat_law ht hN) (flat_law ht hj)
    (pair_abs_continuous ht (one_div_pos.mpr hN) (one_div_pos.mpr hj) (by norm_num))
  exact hs.mono ((exp_small (by positivity) (h.trans hk)).trans
    (mul_le_mul_of_nonneg_left h (by norm_num)))

theorem far_chi (hz : 0 ≤ z) (hd : 0 < d) (hdq : d ≤ q)
    (hzq : z*q ≤ d^2) :
    Charge (fun i => flat z d i - flat z q i) (flat z q) (2*(z*q/d^2)) := by
  have hq := hd.trans_le hdq
  refine flat_chi hz hd hq ?_ ((div_le_one (by positivity)).mpr hzq)
  rw [show z*q/d^2 = z*q*(1/d)^2 by ring]
  have hle := one_div_le_one_div_of_le hd hdq
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hle)
    (sub_le_self _ (by positivity)) _) (by positivity)

theorem near_chi (hz : 0 ≤ z) (hd : 0 < d) (hdN : d ≤ N) (hzd : z ≤ d) :
    Charge (fun i => flat z N i - flat z d i) (flat z d) (2*(z/d)) := by
  have hN := hd.trans_le hdN
  refine flat_chi hz hN hd ?_ ((div_le_one hd).mpr hzd)
  rw [sub_sq_comm]
  calc
    _ ≤ z*d*(1/d)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr (one_div_le_one_div_of_le hd hdN))
        (sub_le_self _ (by positivity)) _) (by positivity)
    _ = _ := by field_simp

theorem middle_chi (hz : 0 ≤ z) (hd : 0 < d) (hdq : d ≤ q)
    (hqN : q ≤ N) (hzd : z ≤ d) (hzq : z*q ≤ d^2) :
    Charge (fun i => flat z d i - flat z N i) (flat z q) (8*(z*q/d^2)) := by
  have hq := hd.trans_le hdq
  have h₁ := far_chi hz hd hdq hzq
  have h₂ := near_chi hz hq hqN (hzd.trans hdq)
  have ht := h₁.add2 h₂.neg
  have hx : z/q ≤ z*q/d^2 := by
    apply (div_le_div_iff₀ hq (sq_pos_of_pos hd)).mpr
    rw [mul_assoc,← sq]
    gcongr
  have hk := ht.mono (show 2*(2*(z*q/d^2)+2*(z/q)) ≤ 8*(z*q/d^2) by linarith)
  simpa only [neg_sub,sub_add_sub_cancel] using! hk

end Estimate
end Joint
#print axioms Joint.Estimate.archive
#print axioms Joint.Estimate.history
#print axioms Joint.Estimate.middle_chi
