module

public import Joint.Stake

@[expose] public section

/-!
# Finite-sample cost of validation

Both empirical moments are estimated on exactly the same validation
pairs. The bound is uniform over the score learned before validation.
-/

noncomputable section
namespace Joint.Stage
open Online

variable {Y : Type} {w : Y → ℝ} {k : ℕ}

def raw (w f : Y → ℝ) := accept w (fun y => (f y)^2)

def emp (f : Y → ℝ) {k : ℕ} (x : Fin k → Y) := (∑ i, f (x i)) / k

def fitted (f : Y → ℝ) {k : ℕ} (x : Fin k → Y) :=
  stake (emp f x) (emp (fun y => (f y)^2) x + 1/k)

def regret (w f : Y → ℝ) (c : ℝ) :=
  oracle (accept w f) (raw w f) - gain (accept w f) (raw w f) c

theorem raw_nonneg (hw : Law w) (f : Y → ℝ) : 0 ≤ raw w f :=
  tsum_nonneg fun y => mul_nonneg (hw.1 y) (sq_nonneg _)

theorem regret_nonneg (hw : Law w) (f : Y → ℝ) {c : ℝ} (hc : legal c) :
    0 ≤ regret w f c := sub_nonneg.mpr (oracle_max _ (raw_nonneg hw _) hc)

theorem fitted_legal (f : Y → ℝ) (x : Fin k → Y) : legal (fitted f x) :=
  stake_legal _ _

variable [Fintype Y]

theorem raw_mean (hw : Law w) (f : Y → ℝ) : (accept w f)^2 ≤ raw w f := by
  have h0 : 0 ≤ accept w (fun y => (f y)^2 - (2*accept w f)*f y + (accept w f)^2) := by
    refine tsum_nonneg fun y => mul_nonneg (hw.1 y) ?_
    linarith only [sq_nonneg (f y - accept w f)]
  rw [avg_add,avg_sub,avg_scale,Decision.accept_const hw] at h0
  unfold raw
  linarith only [h0]

theorem emp_mse (hw : Law w) (f : Y → ℝ) (hk : 0 < k) :
    accept (tensor w k) (fun x => (emp f x - accept w f)^2) ≤ raw w f / k := by
  have hv : (0:ℝ) < k := by exact_mod_cast hk
  have h (x : Fin k → Y) : (emp f x - accept w f)^2 =
      (1/(k:ℝ)^2)*((∑ j, f (x j)) + -(k * accept w f))^2 := by
    unfold emp
    field_simp
    ring
  simp_rw [h]
  rw [avg_scale,iid_square hw]
  unfold raw
  field_simp
  linarith only [sq_nonneg (accept w f)]

theorem pilot_regret (hw : Law w) {f : Y → ℝ} (hf : ∀ y, |f y| ≤ 2) (hk : 0 < k) :
    accept (tensor w k) (fun x => regret w f (fitted f x)) ≤ 9 / k := by
  let U := raw w f
  let L := accept w f
  have hu : 0 ≤ U := raw_nonneg hw _
  have hv : (0:ℝ) < k := by exact_mod_cast hk
  rcases hu.eq_or_lt with hz | hp
  · have hl : L = 0 := by
      have hm : L^2 ≤ U := raw_mean hw f
      nlinarith only [hm,hz]
    have he (x : Fin k → Y) : regret w f (fitted f x) = 0 := by
      change oracle L U - gain L U _ = _
      simp [← hz,hl,gain,oracle]
    simp_rw [he]
    rw [Decision.accept_const (tensor_law hw _)]
    positivity
  let f₂ := fun y => (f y)^2
  have hf₂ : raw w f₂ ≤ 4*U := by
    unfold U raw
    rw [←avg_scale]
    refine Decision.accept_mono hw fun y => ?_
    have h : (f y)^2 ≤ 2^2 := sq_le_sq.mpr (by simpa using hf y)
    change ((f y)^2)^2 ≤ _
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (f y))]
  apply le_of_mul_le_mul_left _ hp
  rw [← avg_scale]
  calc
    _ ≤ accept (tensor w k) (fun x =>
        4*(emp f x-L)^2 + (emp f₂ x-U)^2 + U*(1/k)/4) := by
      apply Decision.accept_mono (tensor_law hw _)
      intro x
      have h : 0 ≤ emp f₂ x := div_nonneg
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg k)
      exact pilot_pointwise L (emp f x) hu h (by positivity)
    _ ≤ _ := by
      rw [avg_add,avg_add,avg_scale,Decision.accept_const (tensor_law hw k)]
      have h₁ : accept (tensor w k) (fun x => (emp f x-L)^2) ≤ U/k := emp_mse hw _ hk
      have h₂ : accept (tensor w k) (fun x => (emp f₂ x-U)^2) ≤ 4*U/k :=
        (emp_mse hw f₂ hk).trans (div_le_div_of_nonneg_right hf₂ hv.le)
      have h₃ : 0 ≤ U / k := by positivity
      simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
      linarith only [h₁,h₂,h₃]

end Joint.Stage
#print axioms Joint.Stage.pilot_regret
