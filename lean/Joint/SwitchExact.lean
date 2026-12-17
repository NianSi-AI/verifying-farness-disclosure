module

public import Joint.SwitchPrior

@[expose] public section

/-!
# Exact identification of the simulated cell
Product identities are valid at intensity zero. In particular the zero
subtype still uses its actual public and blind laws, even though the
reported history has a positive light intensity.
-/
noncomputable section
namespace Joint.Switch
open Estimate Tilt Model

variable {a y z d b ε : ℝ} {N : ℕ}

theorem trusted_shift (a z D c : ℝ) (u v : Counts) :
    pair a ((1+c)/D) 0 u * pair z ((1+c)/D) 0 v =
      flat a D u * flat z D v * Real.exp (-((a+z)/D*c)) * (1+c)^(size u + size v) := by
  have h := congrArg₂ (· * ·) (prior_cancel_flat a D c u) (prior_cancel_flat z D c v)
  rw [mul_mul_mul_comm,← Real.exp_add,show a*c/D+z*c/D=(a+z)/D*c by ring] at h
  rw [Real.exp_neg, mul_right_comm _ (Real.exp _)⁻¹, mul_comm _ (Real.exp _)⁻¹,
    ← div_eq_inv_mul,eq_div_iff (Real.exp_pos _).ne',mul_comm _ (Real.exp _),h,pow_add]
  unfold size
  ring

theorem trusted_empty (a z D : ℝ) (u v : Counts) :
    pair a 0 0 u * pair z 0 0 v =
      flat a D u * flat z D v * Real.exp ((a+z)/D) *
      (if size u + size v = 0 then 1 else 0) := by
  have h := trusted_shift a z D (-1) u v
  rw [add_neg_cancel,zero_div,mul_neg_one,neg_neg] at h
  rw [h]
  by_cases h₀ : size u + size v = 0
  · simp [h₀]
  · rw [zero_pow h₀,ite_eq_right h₀]

theorem inflated_total (a z D p η r : ℝ) (u v : Counts) :
    p/(1+η) * (pair a ((1+η)/D) 0 u * (r * pair z ((1+η)/D) 0 v)) +
    p*η/(1+η) * (pair a 0 0 u * (r * pair z 0 0 v)) =
      p * ((flat a D u * flat z D v * infl ((a+z)/D) η (size u + size v)) * r) := by
  rw [mul_left_comm _ r,mul_left_comm (pair a 0 0 u) r,trusted_shift,trusted_empty]
  unfold infl
  ring

variable (P : Sparse a y z N d d b)
include P

theorem exact_light (hb : 0 ≤ b) (hb' : b ≤ 1/2) (u s v : Counts) :
    simulated P hb hb' (u,s,v) =
      (P.pop.H+P.pop.M) * (P.pop.hu u * (P.pop.hs s * P.pop.hv v)) +
      P.pop.L * (flat a N u * flat z N v *
        infl ((a+z)/N) (b^2) (size u + size v) * lightRow P u s) := by
  rw [simulated,Missing.simCell,sum_three,← inflated_total]
  rfl

theorem exact_hybrid (u s v : Counts) :
    P.pop.model.hybrid (u,s,v) =
      (P.pop.H+P.pop.M) * (P.pop.hu u * (P.pop.hs s * P.pop.hv v)) +
      P.pop.L * (flat a N u * flat z N v * g b u * P.pop.A.report P.pop.B u s) := by
  change P.pop.H * P.pop.hu u * (P.pop.hs s * P.pop.hv v) +
    P.pop.M * P.pop.hu u * (P.pop.hs s * P.pop.hv v) +
    P.pop.L * (lit P.ha P.hN P.hb).mix u * (P.pop.A.report P.pop.B u s * flat z N v) = _
  rw [lit_density]
  ring

theorem exact_difference (hb : 0 ≤ b) (hb' : b ≤ 1/2) :
    (fun w => simulated P hb hb' w - P.pop.model.hybrid w) =
    (fun u =>
        term P (change ((a+z)/N) b) (fun _ => P.pop.hs) u +
        term P (rest ((a+z)/N) b) (P.pop.A.report P.pop.B) u +
        term P (edge ((a+z)/N) b) (P.pop.A.report P.pop.B) u) := by
  funext ⟨u,s,v⟩
  rw [exact_light,exact_hybrid,add_sub_add_left_eq_sub]
  simp only [term,fill,base,lightRow,rest,edge,change,residual]
  split <;> ring

theorem fake_cost (hx : (a+z)/N ≤ 1/8) (hb : 0 ≤ b) (hb' : b ≤ 1/2) :
    Charge (fun w => simulated P hb hb' w - P.pop.model.hybrid w)
      P.pop.model.hybrid
      (10000000 * (b^4 * (a+z)^2 * d / (N:ℝ)^3 +
        min (b^4 * z * (a+z) / (N:ℝ)^2)
            (b^4 * z * (a+z) * d / (N:ℝ)^3 * Real.exp (y/d)))) := by
  rw [exact_difference]
  exact all_three P hx hb hb'

end Joint.Switch
#print axioms Joint.Switch.exact_difference
#print axioms Joint.Switch.fake_cost
