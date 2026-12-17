module

public import Joint.Predictable

@[expose] public section

/-!
# A single confirmation event with a realized-schedule guarantee

The choice of the deterministic target may depend on the final path.
No conditioning on a selected schedule appears in the error bound.
-/

noncomputable section
namespace Joint.Stage
open Online

variable {Y : Type} {n : ℕ}

def confirm (a : Rule Y (Y → ℝ) n) (x : Fin n → Y) :=
  if 16 ≤ wealth a x then (1:ℝ) else 0

def fail (a : Rule Y (Y → ℝ) n) (t : (Fin n → Y) → ℝ) (H : ℝ) (x : Fin n → Y) :=
  if H ≤ t x then 1 - confirm a x else 0

theorem confirm_test (a : Rule Y (Y → ℝ) n) : Test (confirm a) := by
  intro x
  unfold confirm
  split <;> norm_num

theorem fail_test (a : Rule Y (Y → ℝ) n) (t : (Fin n → Y) → ℝ) (H : ℝ) :
    Test (fail a t H) := by
  intro x
  unfold fail confirm
  split_ifs <;> norm_num

variable [Fintype Y] {w : Y → ℝ} {a : Rule Y (Y → ℝ) n}

theorem sound (hw : Law w) (ha : Predictable a)
    (hn : ∀ i x y, |a i x y| ≤ 1) (hz : ∀ i x, accept w (a i x) = 0) :
    accept (tensor w n) (confirm a) ≤ 1/16 := by
  have h := wealth_null hw ha hn hz
  have he : accept (tensor w n) (confirm a) ≤
      accept (tensor w n) (fun x => (1/16) * wealth a x) := by
    refine Decision.accept_mono (tensor_law hw n) fun x => ?_
    unfold confirm
    split
    · next ht => linarith only [ht]
    · exact mul_nonneg (by norm_num) (wealth_pos hn x).le
  rw [avg_scale] at he
  linarith only [h,he]

private theorem split_cost {m g e t H : ℝ} (hm : 0 < m) (he : 0 ≤ e)
    (hg : t ≤ g + e) (hH : 0 < H) :
    (if H ≤ t then 1 - (if 16 ≤ m then (1:ℝ) else 0) else 0) ≤
      (2 / H) * e + (16 * Real.exp (-(H/8))) * (Real.exp (g/4) / m) := by
  have h₁ : 0 ≤ (2 / H) * e := by positivity
  have h₂ : 0 ≤ (16 * Real.exp (-(H/8))) * (Real.exp (g/4) / m) := by positivity
  split
  next ht =>
    split
    · simpa using add_nonneg h₁ h₂
    next hsmall =>
      rw [sub_zero]
      by_cases h : H/2 ≤ e
      · refine le_add_of_le_of_nonneg ?_ h₂
        rw [div_mul_eq_mul_div,le_div_iff₀ hH]
        linarith only [h]
      · have h₃ : 1 ≤ Real.exp (-(H/8) + g/4) :=
          Real.one_le_exp_iff.mpr (by linarith only [hg,ht,h])
        rw [Real.exp_add] at h₃
        apply le_add_of_nonneg_of_le h₁
        rw [←mul_div_assoc,le_div_iff₀ hm]
        linarith only [h₃,hsmall]
  next => exact add_nonneg h₁ h₂

theorem joint_risk (hw : Law w) (ha : Predictable a)
    (hn : ∀ i x y, |a i x y| ≤ 1)
    {t e : (Fin n → Y) → ℝ} (he : ∀ x, 0 ≤ e x)
    (hg : ∀ x, t x ≤ earned w a x + e x) {H : ℝ} (hH : 0 < H) :
    accept (tensor w n) (fail a t H) ≤
      (2/H) * accept (tensor w n) e + 16 * Real.exp (-(H/8)) := by
  have h₁ := wealth_alt hw ha hn
  have h₂ := Decision.accept_mono (tensor_law hw n)
    (fun x => split_cost (wealth_pos hn x) (he x) (hg x) hH)
  rw [avg_add,avg_scale,avg_scale] at h₂
  exact le_trans h₂ (add_le_add le_rfl
    (mul_le_of_le_one_right (by positivity) h₁))

end Joint.Stage
#print axioms Joint.Stage.sound
#print axioms Joint.Stage.joint_risk
