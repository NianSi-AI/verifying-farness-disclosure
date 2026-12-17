module

public import Joint.Impossibility

@[expose] public section

/-!
# One positive pooled mass

The paired uniform prior works for every trusted budget. Its posterior
contribution splits into an archive term controlled by the trusted square
and a capped training term. This avoids a cutoff on either budget.
-/
noncomputable section
namespace Joint
namespace Budget

/-- The score when the alternative has one positive pooled mass. -/
def flatScore (n h m t ε : ℝ) : ℝ :=
  max (ε^4 * (h+t)^2 / n) (t * min (ε^2) (ε^4*m/n))

/-- Split the archive off the posterior bound, leaving the cap on the training.
Here A, Y and Z are the three per-pair moment arguments. -/
private theorem uniform_blind_cost {N A Y Z C : ℝ}
    (hN : 0 ≤ N) (ha : 0 ≤ A) (hz : 0 ≤ Z)
    (hr : N * (A+Z)^2 ≤ C) (hm : N * (min 1 (4*Y) * (2*Z)) ≤ 8*C) :
    N * (Z^2 + min 1 (4*(A+Y)) * (2*Z)) ≤ 12*C := by
  have hsplit : min 1 (4*(A+Y)) ≤ 4*A + min 1 (4*Y) := by
    rw [add_min, mul_add]
    exact min_le_min (le_add_of_nonneg_left (by positivity)) le_rfl
  have hsq : Z^2 + 8*A*Z ≤ 4*(A+Z)^2 := by
    linarith only [sq_nonneg A, sq_nonneg Z]
  calc
    _ ≤ N * (Z^2 + (4*A + min 1 (4*Y)) * (2*Z)) := by gcongr
    _ = N * (Z^2 + 8*A*Z) + N * (min 1 (4*Y) * (2*Z)) := by ring
    _ ≤ N * (4*(A+Z)^2) + 8*C := add_le_add (mul_le_mul_of_nonneg_left hsq hN) hm
    _ ≤ _ := by linarith only [hr]

namespace Hyp
variable {n N h m t ε : ℝ} (H : Hyp n N h m t ε)
include H

private theorem flat_scale {u : ℝ} (hu : 0 ≤ u) : u/N ≤ 3 * (u/n) := by
  rw [← mul_div_assoc, div_le_div_iff₀ H.N_pos H.n_pos]
  exact (mul_le_mul_of_nonneg_left H.hnN hu).trans_eq (by ring)

private theorem flat_trusted :
    N * (ε^2*a h/N + ε^2*z t/N)^2 ≤ 3072 * flatScore n h m t ε := by
  have hN := H.N_pos
  have hr : ε^4 * (h+t)^2 / n ≤ flatScore n h m t ε := le_max_left _ _
  calc
    _ = 1024 * (ε^4 * (h+t)^2 / N) := by unfold a z; field_simp; ring
    _ ≤ _ := by
      linarith only [hr,H.flat_scale (show 0 ≤ ε^4 * (h+t)^2 by positivity)]

private theorem flat_history :
    N * (min 1 (4*(ε^2*y m/N)) * (2*(ε^2*z t/N))) ≤ 8 * (3072 * flatScore n h m t ε) := by
  have hN := H.N_pos
  have ht := H.ht
  have hm := H.hm
  have hG : t * min (ε^2) (ε^4*m/n) ≤ flatScore n h m t ε := le_max_right _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG
    (by norm_num : (0:ℝ) ≤ 3072)) (by norm_num))
  unfold z y
  rw [min_mul_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ hN.le,
    mul_min_of_nonneg _ _ ht, mul_min_of_nonneg _ _ (by norm_num),
    mul_min_of_nonneg _ _ (by norm_num)]
  apply min_le_min
  · calc
      _ = 64 * (t * ε^2) := by field_simp; ring
      _ ≤ _ := by linarith only [show 0 ≤ t * ε^2 by positivity]
  · calc
      _ = 8192 * (ε^4*t*m/N) := by field_simp; ring
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_left (H.flat_scale (show 0 ≤ ε^4*t*m by positivity))
          (show (0:ℝ) ≤ 8192 by norm_num) using 1
        ring

end Hyp

namespace Hyp
open Estimate
variable {n h m t ε : ℝ} {N : ℕ} (H : Hyp n N h m t ε)
include H

/-- Uniform count experiments are indistinguishable for all budget ratios. -/
theorem flat_test (hF : flatScore n h m t ε ≤ 1 / 10^12)
    {f : (Fin N → Cell) → ℝ} (hf : Test f) :
    |accept (tensor (H.archive.genuine H.training H.blind) N) f -
      accept (tensor (H.archive.plainFake H.training H.blind) N) f| < 1/4000 := by
  have hN := H.N_pos
  have ha := H.a_nonneg
  have hy := H.y_nonneg
  have hz := H.z_nonneg
  have hu : 0 ≤ ε^2*a h/N := by positivity
  have hv : 0 ≤ ε^2*z t/N := by positivity
  have hsum : ε^2*a h/N + ε^2*z t/N ≤ 1 := by
    apply (sq_le_sq₀ (add_nonneg hu hv) zero_le_one).mp
    exact (le_mul_of_one_le_left (sq_nonneg _) H.hN).trans
      (H.flat_trusted.trans (by linarith only [hF]))
  have hU := same ha hN H.small_tilt
  have hS := same hy hN H.small_tilt
  have hV := same hz hN H.small_tilt
  have hA := H.archive.plainFake_charge H.training H.blind hU hu
    ((le_add_of_nonneg_right hv).trans hsum)
  have hB := H.archive.blind_long H.training H.blind hU hS hV (by positivity) hv
    ((le_add_of_nonneg_left hu).trans hsum)
  have hJ := H.archive.hybrid_law H.training H.blind
  have h₁ := tensor_test_bound (H.archive.genuine_law H.training H.blind) hJ hB N hf
  have h₂ := tensor_test_bound hJ (H.archive.plainFake_law H.training H.blind) hA N hf
  have hblind := uniform_blind_cost hN.le hu hv H.flat_trusted H.flat_history
  have harchive := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hu (le_add_of_nonneg_right hv) 2) hN.le).trans H.flat_trusted
  apply lt_of_le_of_lt ((abs_sub_le _ _ _).trans (add_le_add h₁ h₂))
  rw [show (1:ℝ)/4000 = 193/10^6 + 57/10^6 by norm_num]
  exact add_lt_add
    ((Real.sqrt_lt' (by norm_num)).mpr (by linarith only [hblind,hF]))
    ((Real.sqrt_lt' (by norm_num)).mpr (by linarith only [harchive,hF]))

end Hyp
end Budget

open Budget Model

/-- Impossibility with a single positive pooled mass on the alternative
and unrestricted equality nulls, including zero budgets and odd alphabets. -/
theorem one_level_lower {n h m t : ℕ} {ε : ℝ} (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/4)
    (hF : Budget.flatScore n h m t ε ≤ 1 / 10^12) : ¬ Model.Profile 1 n h m t ε := by
  intro hp
  by_cases hr : 0 < h+t
  · have H := of_budgets (m := m) hn he he' hr
    obtain ⟨g,hg,hgap⟩ := H.uniform_gap le_rfl (hp.paired hn)
    have hsmall := (le_abs_self _).trans_lt (H.flat_test hF hg)
    linarith only [hgap,hsmall]
  · have hh : h = 0 := by omega
    have ht : t = 0 := by omega
    subst h t
    exact no_trusted_profile hn (by linarith only [he']) le_rfl hp

end Joint
#print axioms Joint.Budget.Hyp.flat_test
#print axioms Joint.one_level_lower
