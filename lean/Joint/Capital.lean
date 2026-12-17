module

public import Joint.Pilot

@[expose] public section

/-!
# One capital process for a panel of signed scores

Both directions of the calculation are one-step inequalities.
The panel can use arbitrary common training data. Under equality
its average signed return has zero conditional mean. Under a fixed
alternative the inverse factor admits an exponential compensation
by the average of the separate quadratic gains.
-/

noncomputable section
namespace Joint.Stage
open Online
variable {I Y X : Type} [Fintype I] [Fintype Y] [Fintype X]

def growth (z : ℝ) := z - z^2/2

def capital (z : ℝ) := 1 + z/4

def panel (π : I → ℝ) (a : I → Y → ℝ) (y : Y) :=
  accept π (fun i => a i y)

def credit (w : Y → ℝ) (a : Y → ℝ) := accept w (fun y => growth (a y))

theorem legal_product {b d : ℝ} (hb : legal b) (hd : |d| ≤ 2) :
    |b*d| ≤ 1 := by
  have h : |b| ≤ 1/2 := abs_le.mpr hb
  rw [abs_mul]
  exact (mul_le_mul h hd (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem gain_credit (w f : Y → ℝ) (c : ℝ) :
    credit w (fun y => c*f y) = gain (accept w f) (raw w f) c := by
  have e (y : Y) : growth (c*f y) = c*f y - (c^2/2)*(f y)^2 := by
    unfold growth
    ring
  unfold credit
  simp_rw [e]
  rw [avg_sub,avg_scale,avg_scale]
  unfold raw gain
  ring

theorem panel_credit {π : I → ℝ} (hπ : Law π) {w : Y → ℝ} (hw : Law w)
    (a : I → Y → ℝ) :
    accept π (fun i => credit w (a i)) ≤ credit w (panel π a) := by
  unfold credit
  rw [avg_comm]
  refine Decision.accept_mono hw fun y => ?_
  have h := raw_mean hπ (fun i => a i y)
  unfold raw at h
  unfold growth panel
  simp only [avg_sub,div_eq_inv_mul,avg_scale]
  linarith only [h]

theorem credit_lower {π : I → ℝ} (hπ : Law π) {w : Y → ℝ} (hw : Law w)
    (f : I → Y → ℝ) (c : I → ℝ) :
    accept π (fun i => gain (accept w (f i)) (raw w (f i)) (c i)) ≤
      credit w (panel π (fun i y => c i * f i y)) := by
  simp_rw [←gain_credit]
  exact panel_credit hπ hw _

omit [Fintype Y] in
theorem panel_range {π : I → ℝ} (hπ : Law π) {a : I → Y → ℝ}
    (ha : ∀ i y, |a i y| ≤ 1) (y : Y) : |panel π a y| ≤ 1 := by
  have h₁ := Decision.accept_mono hπ (fun i => (abs_le.mp (ha i y)).1)
  have h₂ := Decision.accept_mono hπ (fun i => (abs_le.mp (ha i y)).2)
  rw [Decision.accept_const hπ] at h₁
  rw [Decision.accept_const hπ] at h₂
  exact abs_le.mpr ⟨h₁,h₂⟩

theorem capital_pos {z : ℝ} (hz : |z| ≤ 1) : 0 < capital z := by
  unfold capital
  linarith only [(abs_le.mp hz).1]

theorem inverse_step {z : ℝ} (hz : |z| ≤ 1) :
    (capital z)⁻¹ ≤ 1 - (1/4)*growth z := by
  rw [inv_le_iff_one_le_mul₀ (capital_pos hz)]
  unfold growth capital
  have h := mul_nonneg (sq_nonneg z) (sub_nonneg.mpr (abs_le.mp hz).1)
  linarith only [h,sq_nonneg z]

theorem fair_step {w : Y → ℝ} (hw : Law w) {a : Y → ℝ}
    (ha : accept w a = 0) :
    accept w (fun y => capital (a y)) = 1 := by
  simp only [capital,div_eq_inv_mul,avg_add,avg_scale,ha,
    Decision.accept_const hw,mul_zero,add_zero]

theorem panel_fair {π : I → ℝ} (hπ : Law π) {p : X → ℝ} (hp : Law p)
    (Z : I → X → ℝ) (c : I → ℝ) :
    accept (outer p p) (panel π (fun i y => c i*(Z i y.1-Z i y.2))) = 0 := by
  unfold panel
  rw [avg_comm]
  have h (i : I) : accept (outer p p) (fun y => c i * (Z i y.1 - Z i y.2)) = 0 := by
    rw [avg_scale,pair_mean hp hp]
    simp [signal]
  simp_rw [h]
  exact Decision.accept_const hπ _

theorem compensated_step {w : Y → ℝ} (hw : Law w) {a : Y → ℝ}
    (ha : ∀ y, |a y| ≤ 1) {G : ℝ} (hg : G ≤ credit w a) :
    accept w (fun y => Real.exp (G/4)*(capital (a y))⁻¹) ≤ 1 := by
  rw [avg_scale]
  have h := Decision.accept_mono hw (fun y => inverse_step (ha y))
  rw [avg_sub,avg_scale,Decision.accept_const hw] at h
  calc
    _ ≤ Real.exp (G/4)*Real.exp (-(G/4)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      unfold credit at hg
      linarith only [h,hg, Real.add_one_le_exp (-(G/4))]
    _ = 1 := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]

end Joint.Stage
#print axioms Joint.Stage.compensated_step
