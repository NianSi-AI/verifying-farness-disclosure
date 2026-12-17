module

public import Joint.TrainCov

@[expose] public section

/-!
# Off-diagonal signs and diagonal bounds for learned coordinates

Cross-covariances have a sign **after** weighting both registers by their
respective source differences. On the diagonal, the two estimates come
from boundedness and from decay of the covariance with an old total.
All decay estimates are multiplied through by the hit probability, which
is allowed to vanish.
-/

noncomputable section
namespace Joint.Online.Training

variable {X : Type} {k : ℕ}

theorem last_bound (i : X) (x : Draws X k) : |last i x| ≤ 1 := by
  induction k with
  | zero => simp [last]
  | succ k ih =>
    rw [last]
    split
    · unfold tag
      split <;> norm_num
    · exact ih _

theorem total_bound (i : X) (x : Draws X k) : |total i x| ≤ k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total, Nat.cast_succ, add_comm (k : ℝ)]
    exact (abs_add_le _ _).trans (add_le_add (last_bound i _) (ih _))

variable [Fintype X] {p q : X → ℝ} {i j : X}

section OffDiagonal

theorem cov_last_nonpos (hp : Law p) (hq : Law q) (hij : i ≠ j) (k : ℕ) :
    (p i - q i) * (p j - q j) * cov (row p q k) (last i) (last j) ≤ 0 := by
  induction k with
  | zero => simp [cov, last, accept]
  | succ k ih =>
    have h : 0 ≤ 1 - hit p q i - hit p q j := by
      linarith only [hit_pair_le hp hq hij]
    rw [cov_last_pair hp hq hij]
    linear_combination mul_nonpos_of_nonneg_of_nonpos h ih +
      mul_nonneg (drift_increment hp hq i k) (drift_increment hp hq j k)

theorem cov_mixed_nonpos (hp : Law p) (hq : Law q) (hij : i ≠ j) (k : ℕ) :
    (p i - q i) * (p j - q j) * cov (row p q k) (last i) (total j) ≤ 0 := by
  induction k with
  | zero => simp [cov, total, accept]
  | succ k ih =>
    rw [cov_last_total hp hq]
    linear_combination cov_last_nonpos hp hq hij (k+1) +
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hit_le hp hq i)) ih

theorem cov_totals_nonpos (hp : Law p) (hq : Law q) (hij : i ≠ j) (k : ℕ) :
    (p i - q i) * (p j - q j) * cov (row p q k) (total i) (total j) ≤ 0 := by
  induction k with
  | zero => simp [cov, total, accept]
  | succ k ih =>
    rw [cov_totals hp hq]
    linear_combination cov_last_nonpos hp hq hij (k+1) + ih +
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hit_le hp hq i))
        (cov_mixed_nonpos hp hq hij k) +
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hit_le hp hq j))
        (cov_mixed_nonpos hp hq hij.symm k)

end OffDiagonal

section Diagonal

theorem cov_last_bound (hp : Law p) (hq : Law q) (i : X) (k : ℕ) :
    cov (row p q k) (last i) (last i) ≤ 1 := by
  simpa only [one_pow] using cov_bound (row_law hp hq k) (last_bound i)

theorem cov_mixed_bound (hp : Law p) (hq : Law q) (i : X) (k : ℕ) :
    hit p q i * cov (row p q k) (last i) (total i) ≤ 1 := by
  induction k with
  | zero => simp [cov, total, accept]
  | succ k ih =>
    rw [cov_last_total hp hq]
    linear_combination mul_le_mul_of_nonneg_left (cov_last_bound hp hq i (k+1))
      (hit_nonneg hp hq i) + mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hit_le hp hq i))

theorem cov_total_bound (hp : Law p) (hq : Law q) (i : X) (k : ℕ) :
    hit p q i * cov (row p q k) (total i) (total i) ≤ 2 * k := by
  induction k with
  | zero => simp [cov, total, accept]
  | succ k ih =>
    rw [cov_totals hp hq, Nat.cast_succ]
    linear_combination ih + hit_nonneg hp hq i +
      mul_le_mul_of_nonneg_left (cov_last_bound hp hq i (k+1)) (hit_nonneg hp hq i) +
      2 * mul_le_mul_of_nonneg_left (cov_mixed_bound hp hq i k) (sub_nonneg.mpr (hit_le hp hq i))

end Diagonal

omit [Fintype X] in
/-- Convert either covariance estimate to the average used by the learner. -/
theorem cov_learn (p q : X → ℝ) (i j : X) (k : ℕ) :
    cov (row p q k) (fun x => learn x i) (fun x => learn x j) =
    cov (row p q k) (total i) (total j) / (k : ℝ)^2 := by
  have h (a : X) : (fun x : Draws X k => learn x a) = fun x => (k : ℝ)⁻¹ * total a x := by
    funext x
    rw [learn, div_eq_mul_inv, mul_comm]
  rw [h, h, cov_mul]
  ring

theorem cov_learn_nonpos (hp : Law p) (hq : Law q) (hij : i ≠ j) (k : ℕ) :
    cov (row p q k) (fun x => (p i - q i) * learn x i)
      (fun x => (p j - q j) * learn x j) ≤ 0 := by
  rw [cov_mul, cov_learn, ← mul_div_assoc]
  exact div_nonpos_of_nonpos_of_nonneg (cov_totals_nonpos hp hq hij k) (sq_nonneg _)

theorem cov_learn_bound (hp : Law p) (hq : Law q) (hk : 0 < k) (i : X) :
    cov (row p q k) (fun x => learn x i) (fun x => learn x i) ≤ 1 ∧
    (k : ℝ) * (p i + q i) * cov (row p q k) (fun x => learn x i) (fun x => learn x i) ≤ 4 := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk2 := sq_pos_of_pos hk'
  rw [cov_learn, div_le_iff₀ hk2, one_mul, ← mul_div_assoc, div_le_iff₀ hk2]
  refine ⟨cov_bound (row_law hp hq k) (total_bound i), ?_⟩
  have h := cov_total_bound hp hq i k
  unfold hit at h
  linear_combination 2 * mul_le_mul_of_nonneg_left h hk'.le

end Joint.Online.Training
