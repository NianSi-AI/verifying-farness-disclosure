module

public import Joint.CausalRule

@[expose] public section

/-!
# From local loss to power without any independence across evaluations

An honest history is independent of the trusted data. Its prefixes may
be used an arbitrary number of times. The total loss bound follows by
linearity, even for the prefix prepared using the first trusted pairs.
-/
noncomputable section
namespace Joint.Stage
open Online Online.Training

variable {R M s n : ℕ} {p q : Fin n → ℝ} {ε : ℝ}

def unpaid (p q : Fin n → ℝ) (S : Plan R M) (t : Fin R → ℝ)
    (u : Trials (Fin n) M) (x : Trials (Fin n) R) :=
  ∑ i, regretAt p q (t i) (step S i x u)

theorem total_loss (hp : Law p) (hq : Law q) (hn : 0 < (n:ℝ)) (he : 0 < ε)
    (he' : ε ≤ 1/4) (hd : ε ≤ Model.dist p q) {ν : Design s}
    (hc : Controls ν p q) (S : Plan R M) (hR : 8 ≤ R) :
    accept (data p q M) (fun u => accept (data p q R)
        (unpaid p q S (targetAt ν n ε S.H) u)) ≤
      80 + (∑ i, targetAt ν n ε S.H i)/1000 := by
  let t := targetAt ν n ε S.H
  let f := fun i u x => regretAt p q (t i) (step S i x u)
  have h (u : Trials (Fin n) M) :
      accept (data p q R) (unpaid p q S t u) = ∑ i, accept (data p q R) (f i u) :=
    mean_sum _ (fun i x => f i u x)
  change accept _ (fun u => accept _ (unpaid p q S t u)) ≤ _
  simp_rw [h]
  rw [mean_sum _ (fun i u => accept (data p q R) (f i u))]
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    step_loss hp hq hn he he' hd hc S hR i).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hpos : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  rw [show (R:ℝ)*(80/R) = 80 by field_simp]
  simp only [div_eq_mul_inv,Finset.sum_mul]

theorem loss_power (hp : Law p) (hq : Law q)
    (S : Plan R M) (t : Fin R → ℝ) {H : ℝ} (ht : (∑ i, t i) = H) (hH : 0 < H)
    (u : Trials (Fin n) M) :
    1 - accept (data p q R) (check S u) ≤
      (2/H) * accept (data p q R) (unpaid p q S t u) + 16 * Real.exp (-(H/8)) := by
  let a := policy S (fun _ : Trials (Fin n) R => u)
  have hn (x : Trials (Fin n) R) : 0 ≤ unpaid p q S t u x :=
    Finset.sum_nonneg fun _ _ => regretAt_nn ..
  have hg (x : Trials (Fin n) R) :
      H ≤ earned (outer p q) a x + unpaid p q S t u x := by
    rw [←ht,earned,unpaid,←Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    exact sub_le_iff_le_add'.mp (le_max_left _ _)
  have h := joint_risk (Decision.law_outer hp hq) (predictable (fixed_causal S u))
    (policy_bound S (fun _ => u)) (t := fun _ => H) hn hg hH
  have he : fail a (fun _ => H) H = fun x => 1 - check S u x := by
    funext x
    simp only [fail,le_refl,ite_true,check,a]
  rw [he,avg_sub,Decision.accept_const (data_law hp hq R)] at h
  exact h

theorem power_arithmetic {H : ℝ} (hH : 12500 ≤ H) :
    2/H * (80+H/1000) + 16 * Real.exp (-(H/8)) ≤ 1/20 := by
  have hp : 0 < H := by linarith only [hH]
  have h1 : 2/H * (80+H/1000) ≤ 1/50 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith only [hH]
  have h2 : Real.exp (-(H/8)) ≤ 1/1000 := by
    rw [Real.exp_neg,←one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith only [Real.add_one_le_exp (H/8),hH]
  linarith only [h1,h2]

theorem check_power_at (hp : Law p) (hq : Law q) (hn : 0 < (n:ℝ)) (he : 0 < ε)
    (he' : ε ≤ 1/4) (hd : ε ≤ Model.dist p q) {ν : Design s} (hc : Controls ν p q)
    (S : Plan R M) (hR : 8 ≤ R) (ht : 12500 ≤ ∑ i, targetAt ν n ε S.H i) :
    19/20 ≤ accept (data p q M) (fun u => accept (data p q R) (check S u)) := by
  let t := targetAt ν n ε S.H
  let H := ∑ i, t i
  have hh : 12500 ≤ H := ht
  have hH : 0 < H := by linarith only [hh]
  have hw := data_law hp hq M
  have h := Decision.accept_mono hw (loss_power hp hq S t rfl hH)
  rw [avg_sub,Decision.accept_const hw,avg_add,Decision.accept_const hw,avg_scale] at h
  have hb := total_loss hp hq hn he he' hd hc S hR
  have hr := h.trans (add_le_add (mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ 2/H)) le_rfl)
  linarith only [hr.trans (power_arithmetic hh)]

end Joint.Stage
#print axioms Joint.Stage.check_power_at

