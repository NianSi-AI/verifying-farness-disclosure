module

public import Joint.Eval

@[expose] public section

/-!
# A predictable stake fitted on an independent validation block

Here L and U denote the mean and the raw second moment of a signed
difference in [-2,2]. The projection onto the stake interval also
works when both moments vanish. No division by a true variance is
needed in the pointwise comparison.
-/

noncomputable section
namespace Joint.Stage

def gain (L U c : ℝ) := c * L - c^2 * U / 2

def legal (c : ℝ) := -(1/2) ≤ c ∧ c ≤ 1/2

def stake (L U : ℝ) : ℝ :=
  if U / 2 ≤ L then 1/2 else if L ≤ -(U / 2) then -(1/2) else L / U

def oracle (L U : ℝ) := gain L U (stake L U)

theorem stake_legal (L U : ℝ) : legal (stake L U) := by
  unfold stake legal
  split
  · norm_num
  next hl =>
    split
    · norm_num
    next hr =>
      have hu : 0 < U := by linarith only [hl,hr]
      exact ⟨(le_div_iff₀ hu).mpr (by linarith only [hr]),
        (div_le_iff₀ hu).mpr (by linarith only [hl])⟩

theorem stake_first (L U : ℝ) {c : ℝ} (hc : legal c) :
    0 ≤ (stake L U-c)*(L-stake L U*U) := by
  unfold stake
  split
  next h => exact mul_nonneg (sub_nonneg.mpr hc.2) (by linarith)
  next h =>
    split
    next h' => exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hc.1) (by linarith)
    next h' =>
      have hu : 0 < U := by linarith only [h,h']
      simp [div_mul_cancel₀ _ hu.ne']

theorem stake_gap (L U : ℝ) {c : ℝ} (hc : legal c) :
    U * (stake L U - c)^2 / 2 ≤ oracle L U - gain L U c := by
  unfold oracle gain
  linear_combination stake_first L U hc

theorem oracle_max (L : ℝ) {U c : ℝ} (hu : 0 ≤ U) (hc : legal c) :
    gain L U c ≤ oracle L U := by
  have h := div_nonneg (mul_nonneg hu (sq_nonneg (stake L U-c))) (by norm_num : (0:ℝ) ≤ 2)
  exact sub_nonneg.mp (h.trans (stake_gap L U hc))

theorem oracle_pos (L : ℝ) {U : ℝ} (hu : 0 ≤ U) : 0 ≤ oracle L U := by
  simpa [gain] using oracle_max L hu (show legal 0 by norm_num [legal])

theorem legal.square {c : ℝ} (hc : legal c) : c^2 ≤ 1/4 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hc.1) (sub_nonneg.mpr hc.2)]

theorem legal.add_square {a b : ℝ} (ha : legal a) (hb : legal b) :
    (a+b)^2 ≤ 1 := by
  nlinarith only [ha.square,hb.square,sq_nonneg (a-b)]

private theorem residual_sq {a b : ℝ} (ha : legal a) (hb : legal b) (x y : ℝ) :
    (x - (a+b)*y/2)^2 ≤ 2*x^2 + y^2/2 := by
  have h := mul_le_mul_of_nonneg_right (ha.add_square hb) (sq_nonneg y)
  linarith only [h,sq_nonneg (x+(a+b)*y/2)]

theorem pilot_pointwise (L L' : ℝ) {U U' δ : ℝ}
    (hu : 0 ≤ U) (hv : 0 ≤ U') (hd : 0 ≤ δ) :
    U*(oracle L U - gain L U (stake L' (U'+δ))) ≤
      4*(L'-L)^2 + (U'-U)^2 + U*δ/4 := by
  let a := stake L U
  let b := stake L' (U'+δ)
  let r := gain L U a - gain L U b
  let D := (L-L') - (a+b)*(U-U')/2
  have ha : legal a := stake_legal _ _
  have hb : legal b := stake_legal _ _
  have hr : U*(a-b)^2/2 ≤ r := stake_gap L U hb
  have hopt : gain L' (U'+δ) a ≤ gain L' (U'+δ) b :=
    oracle_max L' (add_nonneg hv hd) ha
  have herr : r ≤ D*(a-b) + δ/8 := by
    unfold r D gain
    unfold gain at hopt
    linarith only [hopt,mul_le_mul_of_nonneg_right ha.square hd,
      mul_nonneg (sq_nonneg b) hd]
  have hD : D^2 ≤ 2*(L-L')^2 + (U-U')^2/2 := residual_sq ha hb _ _
  change U*r ≤ _
  linarith only [mul_le_mul_of_nonneg_left herr hu, mul_le_mul_of_nonneg_left hr hu,
    sq_nonneg (D-U*(a-b)/2),hD]

end Joint.Stage
#print axioms Joint.Stage.pilot_pointwise
