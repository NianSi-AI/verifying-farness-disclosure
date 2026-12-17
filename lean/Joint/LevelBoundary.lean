module

public import Joint.LevelMask

@[expose] public section

/-!
# The impossibility half for two levels, including the logarithm

The lower bound holds already with the level promise on both hypotheses.
Numerical cutoffs are for verification, not for estimating critical constants.
-/
noncomputable section
namespace Joint
open Model Budget Switch

namespace Budget.Hyp
variable {n N h m t ε : ℝ} (H : Hyp n N h m t ε)
include H

theorem one_mask {D : ℝ} (hxD : x h t ≤ D) (hDN : D ≤ N) :
    Sparse (a h) (y m) (z t) N D D (2*ε) := by
  have hd := H.x_pos.trans_le hxD
  refine ⟨H.a_nonneg,H.y_nonneg,H.z_nonneg,H.N_pos,hd,hxD,le_rfl,hDN,?_,H.double_tilt⟩
  rw [sq]
  exact mul_le_mul_of_nonneg_right (H.z_le_x.trans hxD) hd.le

theorem certificate (hs : x h t < N/10^6) (hF₂ : twoScore n h m t ε ≤ 1/10^60) :
    ∃ D, Certificate (a h) (y m) (z t) N D (2*ε) := by
  have hF := (le_max_left _ _).trans hF₂
  have h₁ := (le_max_right _ _).trans hF₂
  have hx : x h t / N ≤ 1/8 := (div_le_iff₀ H.N_pos).mpr
    (by linarith only [hs,H.N_pos])
  have hxN : x h t ≤ N := by linarith only [hs,H.N_pos]
  have hb : 0 ≤ 2*ε := by linarith only [H.he]
  have hb' : 2*ε ≤ 1/2 := by linarith only [H.he4]
  rcases le_total (y m) (x h t) with hxy|hxy
  · have hw : w h m t ≤ N := by unfold w; linarith only [hs,H.N_pos,hxy]
    have hwx : x h t ≤ w h m t := le_add_of_nonneg_right H.y_nonneg
    exact ⟨_,H.one_mask hwx hw,hx,hb,hb',
      by linarith only [H.price_w hxy hs,hF],
      Or.inr ⟨le_rfl,hw,by linarith only [H.price_short hw hs,hF]⟩⟩
  have hcheap (hG : histG n m t ε ≤ 576*(1/10^60)) :
      ∃ D, Certificate (a h) (y m) (z t) N D (2*ε) :=
    ⟨_,H.one_mask le_rfl hxN,hx,hb,hb',by linarith only [H.price_x hs,hF],
      Or.inl ⟨hxy,by linarith only [H.light_G,hG]⟩⟩
  rcases le_or_gt (w h m t) N with hw|hw
  · rcases H.hB.eq_or_lt with hz|hB
    · exact hcheap (by rw [H.G_zero hz.symm]; norm_num)
    rw [ite_eq_right hB.ne',min_le_iff] at h₁
    rcases h₁ with hg|hH
    · exact hcheap (by linarith only [hg])
    have hB' := (B_le (m := m) (t := t) (ε := ε) (h := h) (n := n)).trans hF
    have hd := H.logMask_le hB hB'
    have hxd : x h t ≤ logMask n h m t ε := le_max_left _ _
    exact ⟨_,H.one_mask hxd (hd.trans hw),hx,hb,hb',H.log_main hs hxy hF hH,
      Or.inr ⟨hd,hw,H.log_report hxy hw hB hB'⟩⟩
  · exact hcheap (by linarith only [H.hdense_G hs hw,hF])

end Budget.Hyp

theorem two_level_bilateral_lower {n h m t : ℕ} {ε : ℝ}
    (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/4)
    (hF₂ : twoScore n h m t ε ≤ 1/10^60) : ¬ Bilateral 2 n h m t ε := by
  intro hp
  by_cases hr : 0 < h+t
  · have H := of_budgets (m := m) hn he he' hr
    have hpair := hp.paired hn
    rcases lt_or_ge (x h t) (((n/2 : ℕ) : ℝ)/10^6) with hs|hd
    · obtain ⟨D,hD⟩ := H.certificate hs hF₂
      exact Switch.impossible hD he hpair
    · obtain ⟨g,hg,hgap⟩ := H.uniform_bilateral_gap (by norm_num) hpair
      have hF : score n h m t ε ≤ 1/10^14 :=
        (le_max_left _ _).trans (hF₂.trans (by norm_num))
      have hsmall := H.dense_test hd hF hg
      rw [Budget.Hyp.realCounts,Budget.Hyp.fakeCounts,dite_eq_right (not_lt.mpr hd),
        dite_eq_right (not_lt.mpr hd)] at hsmall
      linarith only [hgap,(le_abs_self _).trans_lt hsmall]
  · have hh : h = 0 := by omega
    have ht : t = 0 := by omega
    subst h t
    exact no_trusted_bilateral hn (by linarith only [he']) (by norm_num) hp

theorem two_level_lower {n h m t : ℕ} {ε : ℝ}
    (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/4)
    (hF₂ : twoScore n h m t ε ≤ 1/10^60) : ¬ Profile 2 n h m t ε :=
  fun hp => two_level_bilateral_lower hn he he' hF₂ hp.bilateral

end Joint
#print axioms Joint.two_level_bilateral_lower
#print axioms Joint.two_level_lower
