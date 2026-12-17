module

public import Joint.SwitchCertificate
public import Joint.BilateralBounds

@[expose] public section

/-!
# The two-level score and a numerical reduction to one mask

The extra term uses the smaller of the known-location history cost
and a logarithmically discounted cost. At B=0 the history term vanishes.
-/
noncomputable section
namespace Joint.Budget
open Switch

def histB (n m t ε : ℝ) := t * min (ε^2) (min (ε^4*m^2/n^2) (ε^4*m/n))
def histG (n m t ε : ℝ) := t * min (ε^2) (ε^4*m/n)
def crossH (n h m t ε : ℝ) := ε^4*(h+t)^2*m/n^2
def ell (B : ℝ) := 1 + max 0 (Real.log (1/B))
def twoScore (n h m t ε : ℝ) :=
  max (score n h m t ε)
    (min (histG n m t ε)
      (if histB n m t ε = 0 then 0 else crossH n h m t ε / ell (histB n m t ε)))

theorem ell_ge_one (B : ℝ) : 1 ≤ ell B := le_add_of_nonneg_right (le_max_left _ _)
theorem ell_pos (B : ℝ) : 0 < ell B := zero_lt_one.trans_le (ell_ge_one B)

theorem ell_large {B : ℝ} (hb : 0 < B) (hb' : B ≤ 1/10^60) :
    2 ≤ ell B ∧ ell B = 1 + Real.log (1/B) := by
  have h : 1 ≤ Real.log (1/B) := by
    have hx : Real.exp 1 ≤ 3 := by linarith only [exp_small (x := 1) (by norm_num) le_rfl]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr
      (hx.trans ((le_div_iff₀ hb).mpr (by linarith only [hb'])))
  unfold ell
  rw [max_eq_right (by linarith : 0 ≤ Real.log (1/B))]
  exact ⟨by linarith only [h],rfl⟩

namespace Hyp
variable {n N h m t ε : ℝ} (H : Hyp n N h m t ε)
include H

omit H in
theorem B_le : histB n m t ε ≤ score n h m t ε := le_max_right _ _

theorem hB : 0 ≤ histB n m t ε := by
  have hn := H.n_pos
  have ht := H.ht
  have hm := H.hm
  unfold histB
  positivity

theorem hG : 0 ≤ histG n m t ε := by
  have hn := H.n_pos
  have ht := H.ht
  have hm := H.hm
  unfold histG
  positivity

theorem G_zero (hB₀ : histB n m t ε = 0) : histG n m t ε = 0 := by
  rcases H.ht.eq_or_lt with h₀|ht
  · simp [histG,← h₀]
  rcases H.hm.eq_or_lt with h₀|hm
  · simp [histG,← h₀,sq_nonneg]
  have he := H.he
  have hn := H.n_pos
  exact False.elim ((show 0 < histB n m t ε by unfold histB; positivity).ne hB₀.symm)

theorem hdense_G (hx : x h t < N/10^6) (hw : N < w h m t) :
    histG n m t ε ≤ 576 * score n h m t ε := by
  have hm : N ≤ 64*m := by unfold w y at hw; linarith only [hw,hx,H.N_pos]
  have hxG := H.history (by norm_num) hm
  rw [show (9:ℝ)*64=576 by norm_num] at hxG
  refine le_trans ?_ hxG
  unfold histG
  rw [mul_min_of_nonneg _ _ H.ht]
  refine min_le_min (mul_comm _ _).le ?_
  rw [← mul_div_assoc,show t*(ε^4*m)=ε^4*t*m by ring]
  have ht := H.ht
  have hm₀ := H.hm
  exact div_le_div_of_nonneg_left (by positivity) H.N_pos H.hNn

theorem light_G : lightPrice (y m) (z t) N (2*ε) ≤ 50000 * histG n m t ε := by
  have ht := H.ht
  have hm := H.hm
  have hN := H.N_pos
  have hn := H.n_pos
  unfold lightPrice histG y z
  rw [mul_min_of_nonneg _ _ ht,mul_min_of_nonneg _ _ (by norm_num)]
  apply min_le_min
  · linarith only [show 0 ≤ t*ε^2 by positivity]
  · rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hN hn]
    calc
      _ ≤ (2*ε)^4 * (32*t) * (32*m) * (3*N) :=
        mul_le_mul_of_nonneg_left H.hnN (by positivity)
      _ ≤ _ := by linarith only [show 0 ≤ ε^4*t*m*N by positivity]

theorem price_x (hs : x h t < N/10^6) :
    mainPrice (x h t) (x h t) N (2*ε) ≤ 5000000 * score n h m t ε := by
  unfold mainPrice
  rw [show (2*ε)^4*(x h t)^2*x h t/N^2=16*(ε^4*(x h t)^3/N^2) by ring]
  linarith only [H.sparse_x hs,H.score_nonneg]

theorem price_w (hxy : y m ≤ x h t) (hs : x h t < N/10^6) :
    mainPrice (x h t) (w h m t) N (2*ε) ≤ 10^7 * score n h m t ε := by
  have hN := H.N_pos
  have hw : w h m t ≤ 2*x h t := by unfold w; linarith only [hxy]
  calc
    _ ≤ (2*ε)^4 * (x h t)^2 * (2*x h t) / N^2 := by unfold mainPrice; gcongr
    _ = 2 * mainPrice (x h t) (x h t) N (2*ε) := by unfold mainPrice; ring
    _ ≤ _ := by linarith only [H.price_x hs]

theorem price_short (hw : w h m t ≤ N) (hs : x h t < N/10^6) :
    maskPrice (w h m t) (z t) (w h m t) N (2*ε) ≤ 10^8 * score n h m t ε := by
  have hp : 0 < w h m t := add_pos_of_pos_of_nonneg H.x_pos H.y_nonneg
  have hz := H.z_nonneg
  have hN := H.N_pos
  have hx : Real.exp 1 ≤ 3 := by linarith only [exp_small (x := 1) (by norm_num) le_rfl]
  unfold maskPrice
  rw [div_self hp.ne']
  apply le_trans (mul_le_mul_of_nonneg_left hx (by positivity))
  rw [show (2*ε)^4*z t*(w h m t)^2/N^2*3=(600*(2*ε)^4*z t*(w h m t)^2/N^2)/200 by ring]
  linarith only [H.sparse5 hs hw,H.score_nonneg]

end Hyp
end Joint.Budget
#print axioms Joint.Budget.Hyp.price_short
#print axioms Joint.Budget.Hyp.light_G
