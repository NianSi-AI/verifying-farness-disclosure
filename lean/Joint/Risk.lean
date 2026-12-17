module

public import Joint.Eval
public import Joint.Train

@[expose] public section

/-!
# Finite-sample power for honest training and a blind check

Weighted Cauchy–Schwarz controls the energy in terms of total variation.
The check's miss bound is averaged at a single deterministic target, the
mean trained signal. This replaces the squared error of its random signal
by its training variance.
-/

noncomputable section
namespace Joint.Online
open Training

variable {X : Type} [Fintype X] {p q : X → ℝ} {k v : ℕ} {ε : ℝ}

/-- Bound the total weight in Cauchy–Schwarz after the dimension correction. -/
private theorem weight_bound {n k : ℝ} (hn : 0 ≤ n) (hk : 0 < k) :
    min 1 (k / n) * (4 + 4 * n / k) ≤ 8 := by
  have h : min 1 (k / n) * (n / k) ≤ 1 := by
    rcases hn.eq_or_lt with hn | hn
    · simp [← hn]
    · calc
        _ ≤ (k / n) * (n / k) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (div_nonneg hn.le hk.le)
        _ = 1 := by field_simp
  rw [mul_div_assoc]
  linear_combination 4 * h + 4 * min_le_left (1 : ℝ) (k / n)

/-- Signal energy at any positive training length, with no support assumption. -/
theorem energy_bound (hp : Law p) (hq : Law q) (hk : 0 < k) (he : 0 < ε)
    (hd : ε ≤ Model.dist p q) :
    (ε^2 / 2) * min (1 : ℝ) ((k : ℝ) / Fintype.card X) ≤ energy p q k := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hw (i : X) : 0 < 2 * (p i + q i + 2 / (k : ℝ)) := by
    have hr := add_nonneg (hp.1 i) (hq.1 i)
    positivity
  have hc := Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun i => |p i - q i|)
    (g := fun i => 2 * (p i + q i + 2 / (k : ℝ))) (fun i _ => hw i)
  have hs : (∑ i, 2 * (p i + q i + 2 / (k : ℝ))) =
      4 + 4 * Fintype.card X / (k : ℝ) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Decision.mass hp, Decision.mass hq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  simp only [sq_abs, hs] at hc
  have ht : (2 * ε)^2 ≤ (∑ i, |p i - q i|)^2 := by
    unfold Model.dist at hd
    exact (sq_le_sq₀ (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr
      (by linarith only [hd])
  refine le_trans ?_ hc
  rw [le_div_iff₀ (by positivity)]
  linear_combination ht + mul_le_mul_of_nonneg_left
    (weight_bound (Nat.cast_nonneg (Fintype.card X)) hk') (show 0 ≤ ε^2 / 2 by positivity)

private theorem risk_arithmetic {k v J μ D a : ℝ} (hk : 0 < k) (hv : 0 < v)
    (hJ : 0 ≤ J) (hμ : J ≤ μ) (hkJ : 1000 ≤ k * J) (hvJ : 1000 ≤ v * J)
    (hvD : 10000 * D ≤ v * J^2)
    (hr : (v * μ)^2 * (1 - a) ≤ 136 * v * (4 * D + μ) + 4 * v^2 * (12 * J / k)) :
    2/3 ≤ a := by
  have hs := (sq_le_sq₀ hJ (hJ.trans hμ)).mpr hμ
  have h₁ := mul_le_mul_of_nonneg_left (hvD.trans (mul_le_mul_of_nonneg_left hs hv.le)) hv.le
  have hvμ := hvJ.trans (mul_le_mul_of_nonneg_left hμ hv.le)
  have hpos : 0 < v * μ := lt_of_lt_of_le (by norm_num) hvμ
  have h₂ := mul_le_mul_of_nonneg_left hvμ hpos.le
  have ht : 1000 * (J / k) ≤ μ^2 := by
    rw [← mul_div_assoc, div_le_iff₀ hk]
    linear_combination mul_le_mul_of_nonneg_left hkJ hJ + mul_le_mul_of_nonneg_right hs hk.le
  have h₃ := mul_le_mul_of_nonneg_left ht (sq_nonneg v)
  rw [mul_div_assoc] at hr
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hpos)
  linarith only [hr, h₁, h₂, h₃, sq_pos_of_pos hpos]

/-- Honest power for independent training and blind samples, under the three
finite-sample energy conditions. No conditioning on a successful training
event or division by a random score is needed. -/
theorem honest (hp : Law p) (hq : Law q) (hk : 0 < k) (hv : 0 < v) (he : 0 < ε)
    (hd : ε ≤ Model.dist p q) (hkJ : 1000 ≤ (k : ℝ) * energy p q k)
    (hvJ : 1000 ≤ (v : ℝ) * energy p q k)
    (hvD : 10000 * scale (Fintype.card X) k ≤ (v : ℝ) * (energy p q k)^2) :
    2/3 ≤ accept (tensor (signed p q) k)
      (fun x => accept (tensor (outer p q) v) (checkScore (learn x))) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  have hJ : 0 ≤ energy p q k := le_trans (by positivity) (energy_bound hp hq hk he hd)
  have hμ := train_signal hp hq hk
  have hw := row_law hp hq k
  have hr := Decision.accept_mono hw
    (fun x => risk_checkScore hp hq (learn x) v (hJ.trans hμ))
  rw [mean_mul, mean_sub, Decision.accept_const hw, mean_add, mean_mul, mean_mul] at hr
  apply risk_arithmetic hk' hv' hJ hμ hkJ hvJ hvD
  exact hr.trans (add_le_add
    (mul_le_mul_of_nonneg_left (train_noise hp hq hk) (by positivity))
    (mul_le_mul_of_nonneg_left (train_variance hp hq hk) (by positivity)))

end Joint.Online

#print axioms Joint.Online.energy_bound
#print axioms Joint.Online.honest
