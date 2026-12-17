module

public import Joint.LevelBudget

@[expose] public section

/-!
# Paying for the logarithmic mask with the actual history score

The new mask is at least the trusted effort, but otherwise scales like
the combined effort divided by the logarithm. The bound uses B by itself
inside the exponential comparison, so no lower bound on B/A is needed.
-/
noncomputable section
namespace Joint.Budget
open Switch

def logMask (n h m t ε : ℝ) :=
  max (x h t) (2 * w h m t / ell (histB n m t ε))

namespace Hyp
variable {n N h m t ε : ℝ} (H : Hyp n N h m t ε)
include H

theorem w_pos : 0 < w h m t := add_pos_of_pos_of_nonneg H.x_pos H.y_nonneg

omit H in
theorem w_m (hxy : x h t ≤ y m) : w h m t ≤ 64*m := by
  unfold w y
  unfold y at hxy
  linarith only [hxy]

theorem wH (hxy : x h t ≤ y m) :
    (2*ε)^4*(x h t)^2*(2*w h m t)/N^2 ≤ 20000000 * crossH n h m t ε := by
  have hN := H.N_pos
  have hn := H.n_pos
  have hm := H.hm
  unfold crossH
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (2*ε)^4*(x h t)^2*(2*(64*m))*(3*N)^2 := by
      have hx := w_m hxy
      have hn' := H.hnN
      have hw := H.w_pos
      gcongr
    _ ≤ _ := by
      unfold x a z
      linarith only [show 0 ≤ ε^4*(h+t)^2*m*N^2 by positivity]

theorem wB (hxy : x h t ≤ y m) (hw : w h m t ≤ N) :
    (2*ε)^4*z t*(w h m t)^2/N^2 ≤ 20000000 * histB n m t ε := by
  have hN := H.N_pos
  have hn := H.n_pos
  have ht := H.ht
  have hm := H.hm
  have he := H.he
  have hmn : m ≤ n := by
    unfold w y at hw
    linarith only [H.x_pos,hm,hw,H.hNn]
  have hq : ε^4*m^2/n^2 ≤ ε^4*m/n := by
    rw [div_le_div_iff₀ (by positivity) hn]
    calc
      _ = ε^4*m*n*m := by ring
      _ ≤ ε^4*m*n*n := by gcongr
      _ = _ := by ring
  have hl : ε^4*m/n ≤ ε^2 := by
    rw [div_le_iff₀ hn]
    have hs : ε^4 ≤ ε^2 := by
      rw [show (4 : ℕ) = 2+2 by rfl, pow_add]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith only [H.he4,he])
    gcongr
  rw [histB,min_eq_left hq,min_eq_right (hq.trans hl),← mul_div_assoc,← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (2*ε)^4*z t*(64*m)^2*(3*N)^2 := by
      have hx := w_m hxy
      have hn' := H.hnN
      have hw' := H.w_pos
      have hz := H.z_nonneg
      gcongr
    _ ≤ _ := by
      unfold z
      linarith only [show 0 ≤ ε^4*t*m^2*N^2 by positivity]

theorem logMask_le (hB₀ : 0 < histB n m t ε) (hB₁ : histB n m t ε ≤ 1/10^60) :
    logMask n h m t ε ≤ w h m t := by
  refine max_le (le_add_of_nonneg_right H.y_nonneg) ?_
  rw [div_le_iff₀ (ell_pos _),mul_comm 2]
  exact mul_le_mul_of_nonneg_left (ell_large hB₀ hB₁).1 H.w_pos.le

theorem log_main (hs : x h t < N/10^6) (hxy : x h t ≤ y m)
    (hF : score n h m t ε ≤ 1/10^60)
    (hH : crossH n h m t ε / ell (histB n m t ε) ≤ 1/10^60) :
    mainPrice (x h t) (logMask n h m t ε) N (2*ε) ≤ 1/10^14 := by
  unfold logMask
  rcases le_total (2*w h m t / ell (histB n m t ε)) (x h t) with hc|hc
  · rw [max_eq_left hc]
    linarith only [H.price_x hs,hF]
  · rw [max_eq_right hc]
    calc
      _ = ((2*ε)^4*(x h t)^2*(2*w h m t)/N^2) / ell (histB n m t ε) := by
        unfold mainPrice
        ring
      _ ≤ (20000000 * crossH n h m t ε) / ell (histB n m t ε) :=
        div_le_div_of_nonneg_right (H.wH hxy) (ell_pos _).le
      _ ≤ _ := by rw [mul_div_assoc]; linarith only [hH]

theorem log_report (hxy : x h t ≤ y m) (hw : w h m t ≤ N)
    (hB₀ : 0 < histB n m t ε) (hB₁ : histB n m t ε ≤ 1/10^60) :
    maskPrice (w h m t) (z t) (logMask n h m t ε) N (2*ε) ≤ 1/10^14 := by
  have hd : 0 < logMask n h m t ε := H.x_pos.trans_le (le_max_left _ _)
  have hy : w h m t / logMask n h m t ε ≤ (1 + Real.log (1 / histB n m t ε)) / 2 := by
    rw [← (ell_large hB₀ hB₁).2,div_le_div_iff₀ hd (by norm_num),mul_comm (w h m t),
      mul_comm (ell _)]
    exact (div_le_iff₀ (ell_pos _)).mp (le_max_right _ _)
  have hq : Real.sqrt (Real.exp 1 * histB n m t ε) ≤ 1/10^29 := by
    have hx : Real.exp 1 ≤ 3 := by linarith only [exp_small (x := 1) (by norm_num) le_rfl]
    refine (Real.sqrt_le_iff.mpr ⟨by norm_num,?_⟩)
    linarith only [mul_le_mul_of_nonneg_right hx hB₀.le,hB₁]
  unfold maskPrice
  apply le_trans (mul_le_mul_of_nonneg_right (H.wB hxy hw) (Real.exp_pos _).le)
  rw [mul_assoc]
  linarith only [(exp_log_envelope hB₀ hy).trans hq]

end Hyp
end Joint.Budget
#print axioms Joint.Budget.Hyp.log_main
#print axioms Joint.Budget.Hyp.log_report
