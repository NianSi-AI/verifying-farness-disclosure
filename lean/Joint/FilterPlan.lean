module

public import Joint.FilterObstruction
public import Joint.Main

@[expose] public section

/-!
# The two available training plans

Outside the ordinary success region, a large linear score forces the
corresponding scale to be sparse. The upper-bound test can then apply
the nonminimal-level obstruction to that scale.
-/
noncomputable section
namespace Joint.Online.Training
open Budget Model

structure Plan (n K v : ℕ) (ε : ℝ) : Prop where
  hk : 2 ≤ K
  hkn : (K:ℝ) ≤ n
  hv : 0 < (v:ℝ)
  hvk : (v:ℝ) ≤ 3*(K:ℝ)
  budget : 10^10 ≤ (v:ℝ)*ε^4*K/n

def trusted (n h t ε : ℝ) := ε^4*(h+t)^2/n

abbrev front (h t : ℕ) := (h+t)/2
abbrev back (h t : ℕ) := h+t-front h t

theorem split_lengths (h t : ℕ) : front h t + back h t = h+t := by
  unfold back front
  omega

variable {n h m t K v : ℕ} {ε : ℝ}

theorem plan_of_budget (hn : 0 < (n:ℝ)) (he : 0 < ε) (he' : ε ≤ 1/4)
    (hk : (K:ℝ) ≤ n) (hv : (v:ℝ) ≤ 3*(K:ℝ))
    (hg : 10^10 ≤ (v:ℝ)*ε^4*K/n) :
    Plan n K v ε := by
  have he4 : ε^4 ≤ 1 :=
    (pow_le_pow_left₀ he.le (show ε ≤ 1 by linarith only [he']) 4).trans_eq (by norm_num)
  have ht : 10^10 ≤ (v:ℝ) := hg.trans ((div_le_iff₀ hn).mpr
    (mul_le_mul (mul_le_of_le_one_right (Nat.cast_nonneg _) he4) hk
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  have hK : 2 ≤ K := by exact_mod_cast (show (2:ℝ) ≤ K by linarith only [ht,hv])
  exact ⟨hK,hk,by linarith only [ht],hv,hg⟩

theorem trusted_plan (hn : 0 < (n:ℝ)) (he : 0 < ε) (he' : ε ≤ 1/4)
    (hF : score n h m t ε < 10^8) (hU : 10^14 ≤ trusted n h t ε) :
    Plan n (front h t) (back h t) ε := by
  have hr : (h:ℝ)+t < n := by
    by_contra! hnr
    have hs : ((h:ℝ)+t)^2/n ≤ ((h:ℝ)+t)^3/(n:ℝ)^2 := by
      rw [div_le_div_iff₀ hn (by positivity)]
      calc
        _ = (((h:ℝ)+t)^2*n)*n := by ring
        _ ≤ (((h:ℝ)+t)^2*n)*((h:ℝ)+t) := by gcongr
        _ = _ := by ring
    have ht : trusted n h t ε ≤ score n h m t ε := by
      rw [trusted,score,min_eq_right hs,mul_div_assoc]
      exact le_max_left _ _
    linarith only [ht,hU,hF]
  have hR : 3 ≤ h+t := by
    by_contra! hlt
    have hr' : (h:ℝ)+t ≤ 2 := by exact_mod_cast (show h+t ≤ 2 by omega)
    have hn' : (1:ℝ) ≤ n := by
      have hp : 0 < n := by exact_mod_cast hn
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp.ne'
    have ht : trusted n h t ε ≤ (1:ℝ)^4*2^2/1 := by
      unfold trusted
      have hε : ε ≤ 1 := by linarith only [he']
      gcongr
    linarith only [hU,ht]
  have hk : (front h t:ℝ) ≤ n :=
    (show (front h t:ℝ) ≤ (h:ℝ)+t by exact_mod_cast (show front h t ≤ h+t by unfold front;omega)).trans hr.le
  have hv : (back h t:ℝ) ≤ 3*(front h t:ℝ) := by
    exact_mod_cast (show back h t ≤ 3*front h t by unfold back front; omega)
  have hk' : (h:ℝ)+t ≤ 3*(front h t:ℝ) := by
    exact_mod_cast (show h+t ≤ 3*front h t by unfold front; omega)
  have hv' : (h:ℝ)+t ≤ 2*(back h t:ℝ) := by
    exact_mod_cast (show h+t ≤ 2*back h t by unfold back front; omega)
  apply plan_of_budget hn he he' hk hv
  have hh : trusted n h t ε ≤ 6*((back h t:ℝ)*ε^4*front h t/n) := by
    calc
      _ = ε^4 * (((h:ℝ)+t)*((h:ℝ)+t)) / n := by unfold trusted; ring
      _ ≤ ε^4 * ((2*(back h t:ℝ))*(3*(front h t:ℝ))) / n := by gcongr
      _ = _ := by ring
  linarith only [hU,hh]

theorem m_small (hn : 0 < (n:ℝ))
    (hF : score n h m t ε < 10^8) (hG : 10^14 ≤ histG n m t ε) :
    (m:ℝ) < n := by
  by_contra! hnm
  have hs : ε^4*m/n ≤ ε^4*(m:ℝ)^2/(n:ℝ)^2 := by
    rw [div_le_div_iff₀ hn (by positivity)]
    calc
      _ = (ε^4*m*n)*n := by ring
      _ ≤ (ε^4*m*n)*m := by gcongr
      _ = _ := by ring
  have ht : histG n m t ε ≤ score n h m t ε := by
    rw [histG,score,min_eq_right hs]
    exact le_max_right _ _
  linarith only [ht,hG,hF]

theorem second_plan (hn : 0 < (n:ℝ)) (he : 0 < ε) (he' : ε ≤ 1/4)
    (hF : score n h m t ε < 10^8) (hG : 10^14 ≤ histG n m t ε)
    (htm : t ≤ m) : Plan n m t ε := by
  have hv : (t:ℝ) ≤ 3*(m:ℝ) := by exact_mod_cast (show t ≤ 3*m by omega)
  apply plan_of_budget hn he he' (m_small hn hF hG).le hv
  have hg := hG.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg (α := ℝ) t))
  rw [← mul_div_assoc,← mul_assoc] at hg
  linarith only [hg]

theorem second_to_first (hmt : m ≤ h+t) : histG n m t ε ≤ trusted n h t ε := by
  have ht : (t:ℝ) ≤ (h:ℝ)+t := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hm : (m:ℝ) ≤ (h:ℝ)+t := by exact_mod_cast hmt
  calc
    _ ≤ (t:ℝ)*(ε^4*m/n) := mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
    _ ≤ ((h:ℝ)+t)*(ε^4*((h:ℝ)+t)/n) := by gcongr
    _ = _ := by unfold trusted; ring

end Joint.Online.Training
#print axioms Joint.Online.Training.trusted_plan
#print axioms Joint.Online.Training.second_plan

