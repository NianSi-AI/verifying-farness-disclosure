module

public import Joint.TrainBounds

@[expose] public section

/-!
# Finite-sample guarantees for online training

`train_signal` (from `TrainMean`), `train_variance` and `train_noise` control the
same trained score for every pair of laws and every positive training length.
The proofs allow zero-mass symbols and use only finite probability sums.
-/

noncomputable section
namespace Joint.Online
open Training

variable {X : Type} [Fintype X] {p q : X → ℝ} {k : ℕ}

/-- Interpolate the bounded and the fast-decay estimates by adding their
denominator-weighted forms. This produces exactly the energy regularizer. -/
private theorem signal_diagonal (hp : Law p) (hq : Law q) (hk : 0 < k) (i : X) :
    cov (row p q k) (fun x => (p i - q i) * learn x i) (fun x => (p i - q i) * learn x i) ≤
      12 * ((p i - q i)^2 / (2 * (p i + q i + 2 / (k : ℝ)))) / k := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hr := add_nonneg (hp.1 i) (hq.1 i)
  obtain ⟨h₁, h₂⟩ := cov_learn_bound hp hq hk i
  rw [cov_mul]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (p i - q i)),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg (p i - q i))]

/-- The trained signal has no positive off-diagonal variance contribution. -/
theorem train_variance (hp : Law p) (hq : Law q) (hk : 0 < k) :
    variance (tensor (signed p q) k) (fun x => signal p q (learn x)) ≤
      12 * energy p q k / k := by
  refine (variance_sum_le (row_law hp hq k) (fun i x => (p i - q i) * learn x i)
    (fun _ _ hij => cov_learn_nonpos hp hq hij k)).trans ?_
  rw [energy, div_eq_mul_inv (12 * _), Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [← div_eq_mul_inv]
  exact signal_diagonal hp hq hk i

private theorem noise_fluctuation (hp : Law p) (hq : Law q) (hk : 0 < k) :
    (∑ i, (p i + q i) * cov (row p q k) (fun x => learn x i) (fun x => learn x i)) ≤
    4 * scale (Fintype.card X) k := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [scale, min_def]
  split
  · calc
      _ ≤ ∑ i, (p i + q i) := Finset.sum_le_sum fun i _ =>
        mul_le_of_le_one_right (add_nonneg (hp.1 i) (hq.1 i)) (cov_learn_bound hp hq hk i).1
      _ ≤ _ := by rw [Finset.sum_add_distrib, Decision.mass hp, Decision.mass hq]; norm_num
  · calc
      _ ≤ ∑ _i : X, 4 / (k : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [le_div_iff₀ hk']
        linear_combination (cov_learn_bound hp hq hk i).2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- The fluctuation part is capped both by total mass and by dimension over
sample size. The squared-mean part is paid for by the expected signal. -/
theorem train_noise (hp : Law p) (hq : Law q) (hk : 0 < k) :
    accept (tensor (signed p q) k) (fun x => noise p q (learn x)) ≤
      4 * scale (Fintype.card X) k +
        accept (tensor (signed p q) k) (fun x => signal p q (learn x)) := by
  rw [mean_signal]
  unfold noise
  rw [mean_sum (f := fun i x => (p i + q i) * (learn x i)^2)]
  refine le_trans ?_ (add_le_add (noise_fluctuation hp hq hk) le_rfl)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [mean_mul, cov]
  simp only [sq]
  linear_combination mean_learn_sq hp hq hk i

end Joint.Online

#print axioms Joint.Online.train_variance
#print axioms Joint.Online.train_noise
