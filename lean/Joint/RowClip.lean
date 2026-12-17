module

public import Joint.RowGrid

@[expose] public section

/-!
# Converting an arbitrary finite design into physical odds

Clip at both ends without discarding any weight. In the early region
both changes move the argument of the response toward its maximum.
Only the distinct locations with positive weight matter for the cap.
-/
noncomputable section
namespace Joint.Stage.Rows.Grid
open Draw
variable {s n N R M : ℕ} {K : ℝ}

theorem phi_ceiling (x : ℝ) : phi x ≤ 1 := by
  rw [phi,Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)]
  linarith only [Real.add_one_le_exp x]

theorem phi_toward {x y : ℝ} (hy : 0 ≤ y) (h : 0 ≤ (y-x)*(1-y)) :
    phi x ≤ phi y := by
  apply le_of_mul_le_mul_right _ (Real.exp_pos x)
  unfold phi
  rw [mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one,
    mul_assoc,←Real.exp_add]
  linarith only [h,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-y+x)) hy]

def clip (N : ℕ) (u : ℝ) := max (1/(N:ℝ)) (min 1 (u/192))

theorem clip_pos (hn : 0 < (N:ℝ)) (u : ℝ) : 0 < clip N u :=
  (one_div_pos.mpr hn).trans_le (le_max_left _ _)

theorem clip_cap (hn : 0 < N) (u : ℝ) : clip N u ≤ 1 :=
  max_le ((div_le_one (by positivity)).mpr (by exact_mod_cast hn)) (min_le_left _ _)

theorem clip_chance (h : Pairs n N) (u : ℝ) : baseRate N ≤ chance (clip N u) := by
  rw [←h.light_odds]
  have hb := h.posN
  have hy := clip_pos hb u
  have hl : 1/(N:ℝ) ≤ clip N u := le_max_left _ _
  rw [chance,chance,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hl]

theorem clip_phi (hn : 0 < (N:ℝ)) (hk : 1 ≤ K) (hK : 192*K/N ≤ 1) (u : ℝ) :
    phi (K*u) ≤ phi (192*K*clip N u) := by
  have h₀ := zero_le_one.trans hk
  have hy := clip_pos hn u
  apply phi_toward (by positivity)
  by_cases h : u/192 ≤ 1/(N:ℝ)
  · have he : clip N u = 1/(N:ℝ) := max_eq_left ((min_le_right _ _).trans h)
    rw [he,← mul_div_assoc,mul_one]
    have hh : u ≤ 192*(1/(N:ℝ)) := by linarith only [h]
    refine mul_nonneg ?_ (sub_nonneg.mpr hK)
    have hmul := mul_le_mul_of_nonneg_left hh h₀
    rw [show 192*K/N = K*(192*(1/(N:ℝ))) by ring]
    exact sub_nonneg.mpr hmul
  by_cases h' : u/192 ≤ 1
  · simp only [clip,min_eq_right h',max_eq_right (le_of_not_ge h)]
    exact le_of_eq (by ring)
  have hc : 1/(N:ℝ) ≤ 1 := (div_le_one hn).mpr (by
    exact_mod_cast (show 1 ≤ N from by exact_mod_cast hn))
  have he : clip N u = 1 := by rw [clip,min_eq_left (le_of_not_ge h'),max_eq_right hc]
  rw [he,mul_one]
  exact mul_nonneg_of_nonpos_of_nonpos
    (by linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h') h₀])
    (by linarith only [hk])

namespace Build

def odds (N : ℕ) (ν : Design s) (j : Fin ν.d) := clip N (ν.u j)
def share (N : ℕ) (ν : Design s) (j : Fin ν.d) :=
  ν.w j / (100*N*odds N ν j)

def component (N : ℕ) (ν : Design s) (K : ℝ) (j : Fin ν.d) :=
  ν.w j*K*odds N ν j*Real.exp (-(192*K*odds N ν j))

def effect (N : ℕ) (ν : Design s) (K : ℝ) := ∑ j, component N ν K j
def flag (n N : ℕ) (ν : Design s) (K : ℝ) := decide (K/n ≤ effect N ν K)

def send (N : ℕ) (ν : Design s) (S : Plan R M)
    (i : Fin (Draw.size R M)) (j : Fin ν.d) :=
  component N ν (locate S i) j / effect N ν (locate S i)

variable (ν : Design s)

theorem share_nn (hn : 0 < (N:ℝ)) (j : Fin ν.d) : 0 ≤ share N ν j := by
  have hq : 0 < odds N ν j := clip_pos hn _
  have := ν.nonneg j
  unfold share
  positivity

theorem share_mass (hn : 0 < (N:ℝ)) : ∑ j, share N ν j ≤ 1/100 := by
  have hi (j : Fin ν.d) : share N ν j ≤ ν.w j / 100 := by
    apply div_le_div_of_nonneg_left (ν.nonneg j) (by norm_num)
    have hq : 1/(N:ℝ) ≤ odds N ν j := le_max_left _ _
    have hh := (div_le_iff₀ hn).mp hq
    linarith only [hh]
  apply (Finset.sum_le_sum fun j _ => hi j).trans
  simpa only [div_eq_mul_inv,← Finset.sum_mul] using div_le_div_of_nonneg_right ν.mass (by norm_num : (0:ℝ) ≤ 100)

theorem share_total (hn : 0 < (N:ℝ)) :
    (N:ℝ)*(∑ j, share N ν j*odds N ν j) ≤ 1/100 := by
  have hi (j : Fin ν.d) : (N:ℝ)*(share N ν j*odds N ν j) = ν.w j / 100 := by
    have hq : 0 < odds N ν j := clip_pos hn _
    unfold share
    field_simp
  rw [Finset.mul_sum]
  simp_rw [hi]
  simpa only [div_eq_mul_inv,← Finset.sum_mul] using div_le_div_of_nonneg_right ν.mass (by norm_num : (0:ℝ) ≤ 100)

theorem share_levels (N : ℕ) :
    ∃ A : Finset ℝ, A.card < s ∧ ∀ j, 0 < share N ν j → odds N ν j ∈ A := by
  classical
  obtain ⟨A,hs,hv⟩ := ν.levels
  refine ⟨A.image (clip N),lt_of_le_of_lt Finset.card_image_le hs,?_⟩
  intro j hj
  have hw : 0 < ν.w j := by
    rcases (ν.nonneg j).eq_or_lt with he|h
    · simp [share,←he] at hj
    · exact h
  exact Finset.mem_image.mpr ⟨_,hv j hw,rfl⟩

theorem effect_cover (hn : 0 < (N:ℝ)) (hk : 1 ≤ K) (hK : 192*K/N ≤ 1) :
    ν.response K ≤ 192 * effect N ν K := by
  unfold Design.response effect
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have h := mul_le_mul_of_nonneg_left (clip_phi hn hk hK (ν.u j)) (ν.nonneg j)
  refine h.trans_eq ?_
  unfold phi component odds
  ring

end Build
end Joint.Stage.Rows.Grid
#print axioms Joint.Stage.Rows.Grid.Build.effect_cover
