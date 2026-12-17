module

public import Joint.Filtered

@[expose] public section

/-!
# The cost of an occupancy scale

A missed check can be expensive only near a level at which
x exp(-x/4) is appreciable, with x the training length times the mass.
-/
noncomputable section
namespace Joint.Online.Training

def window (K r : ℝ) := K*r * Real.exp (-(K*r)/4)
variable {X : Type}
def alignment (p q : X → ℝ) [Fintype X] (k l : ℕ) :=
  ∑ i, (p i-q i)^2 * gain k l (hit p q i)
def nuisance (p q : X → ℝ) [Fintype X] (K : ℝ) :=
  ∑ i, (p i+q i) * window K (p i+q i)

variable {r K : ℝ} {k l : ℕ}

theorem window_small (hk : 0 ≤ K) (hr : 0 ≤ r) :
    window K r ≤ K*r := by
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
    have h := mul_nonneg hk hr
    linarith only [h]))

theorem window_large (K r : ℝ) : window K r ≤ 8 * Real.exp (-(K*r)/8) := by
  unfold window
  rw [show -(K*r)/4 = -(K*r)/8+ -(K*r)/8 by ring, Real.exp_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [neg_div,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [Real.add_one_le_exp (K*r/8)]

theorem survival_lower (hr' : r ≤ 1) (k : ℕ) :
    1-(k:ℝ)*r ≤ (1-r)^k := by
  have h := one_add_mul_le_pow (show -2 ≤ -r by linarith) k
  rwa [mul_neg,← sub_eq_add_neg,← sub_eq_add_neg] at h

theorem survival_upper (hr' : r ≤ 1) (k : ℕ) :
    (1-r)^k ≤ Real.exp (-((k:ℝ)*r)) := by
  rw [← mul_neg,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hr') (Real.one_sub_le_exp_neg r) k

theorem pick_nonneg (hr : 0 ≤ r) (hr' : r ≤ 1) (k l : ℕ) :
    0 ≤ pick k l r := by
  have h := sub_nonneg.mpr hr'
  exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ h (sub_le_self _ hr))) (by positivity)

theorem pick_window (hK : K = (k:ℝ)+l) (hl : (k:ℝ) ≤ l)
    (hr : 0 ≤ r) (hr' : r/2 ≤ 1) :
    pick k l (r/2) ≤ window K r ∧ K*r*pick k l (r/2) ≤ window K r := by
  have h0 : 0 ≤ 1-r/2 := by linarith only [hr']
  have hk := Nat.cast_nonneg (α := ℝ) k
  have hK' : 0 ≤ K := by rw [hK]; positivity
  have hs : (1-r/2)^l ≤ Real.exp (-(K*r)/4) := by
    apply (survival_upper hr' l).trans
    apply Real.exp_le_exp.mpr
    rw [hK]
    linarith only [mul_le_mul_of_nonneg_right hl hr]
  have ht : 1-(1-r/2)^k ≤ K*r := by
    have h := survival_lower hr' k
    rw [hK]
    linarith only [h,mul_nonneg hk hr,mul_nonneg (Nat.cast_nonneg (α := ℝ) l) hr]
  unfold pick window
  refine ⟨mul_le_mul ht hs (by positivity) (by positivity),?_⟩
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))).trans hs)
    (by positivity)

theorem gain_nonneg (hr' : r ≤ 1) (k l : ℕ) : 0 ≤ gain k l r :=
  div_nonneg (mul_nonneg (geom_nonneg hr' _) (pow_nonneg (sub_nonneg.mpr hr') _)) (by norm_num)

theorem gain_window (hK : K = (k:ℝ)+l) (hk : K ≤ 3*k)
    (hr : 0 ≤ r) (hr' : r/2 ≤ 1) (hkr : K*r ≤ 1) :
    K/24 ≤ gain k l (r/2) := by
  have hs : 1/2 ≤ (1-r/2)^l := by
    apply le_trans _ (survival_lower hr' l)
    rw [hK,add_mul] at hkr
    linarith only [hkr,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hr]
  have hg : (k:ℝ) / 2 ≤ geom (r/2) k := by
    have ht : 1+(k:ℝ)*(r/2) ≤ 2 := by
      rw [hK,add_mul] at hkr
      linarith only [hkr,mul_nonneg (Nat.cast_nonneg (α := ℝ) l) hr]
    linarith only [geom_lower (by positivity) hr' k,
      mul_le_mul_of_nonneg_right ht (geom_nonneg hr' k)]
  unfold gain
  linarith only [hk,mul_le_mul hg hs (by norm_num) (geom_nonneg hr' k)]

end Joint.Online.Training
#print axioms Joint.Online.Training.pick_window
#print axioms Joint.Online.Training.gain_window
