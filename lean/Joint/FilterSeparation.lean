module

public import Joint.FilterPlan

@[expose] public section

/-!
# The logarithm separates the two forced intervals
If both pairs of checks fail, their nonminimal levels cannot coincide.
The upper bound does not ask for the locations or the numerical masses.
-/
noncomputable section
namespace Joint.Online.Training
open Budget Model
open scoped Classical

variable {n h m t K v : ℕ} {ε : ℝ} {p q : Fin n → ℝ}

theorem history_peak (hn : 0 < (n:ℝ)) (he : 0 < ε) (he' : ε ≤ 1/4)
    (hm : (m:ℝ) ≤ n) :
    histB n m t ε = peak n m t ε := by
  have hl : ε^4*m/n ≤ ε^2 := by
    rw [div_le_iff₀ hn]
    have hq : ε^4 ≤ ε^2 := by
      rw [show (4 : ℕ) = 2+2 by rfl,pow_add]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith only [he,he'])
    gcongr
  have hq : ε^4*(m:ℝ)^2/(n:ℝ)^2 ≤ ε^4*m/n := by
    rw [div_le_div_iff₀ (by positivity) hn]
    calc
      _ = ε^4*m*n*m := by ring
      _ ≤ ε^4*m*n*n := by gcongr
      _ = _ := by ring
  rw [histB,min_eq_left hq,min_eq_right (hq.trans hl),peak]
  ring

theorem cross_trusted (hn : 0 < (n:ℝ)) (hm : (m:ℝ) ≤ n) :
    crossH n h m t ε ≤ trusted n h t ε := by
  rw [crossH,trusted,div_le_div_iff₀ (by positivity) hn]
  calc
    _ ≤ ε^4*((h:ℝ)+t)^2*n*n := by gcongr
    _ = _ := by ring

theorem cross_short (hmt : m ≤ h+t) :
    crossH n h m t ε ≤ ε^4 * (((h:ℝ)+t)^3/(n:ℝ)^2) := by
  have hm : (m:ℝ) ≤ (h:ℝ)+t := by exact_mod_cast hmt
  calc
    _ ≤ ε^4*((h:ℝ)+t)^2*((h:ℝ)+t)/(n:ℝ)^2 := by unfold crossH; gcongr
    _ = _ := by ring

theorem extra (hn : 0 < (n:ℝ)) (he : 0 < ε) (he' : ε ≤ 1/4)
    (hF : score n h m t ε < 10^8) (htwo : 10^18 ≤ twoScore n h m t ε) :
    Plan n (front h t) (back h t) ε ∧ Plan n m t ε ∧
      10^18 * ell (peak n m t ε) ≤ crossH n h m t ε := by
  have hb : 10^18 ≤ min (histG n m t ε)
      (if histB n m t ε = 0 then 0 else crossH n h m t ε / ell (histB n m t ε)) :=
    (le_max_iff.mp htwo).resolve_left (by linarith only [hF])
  have hG : 10^14 ≤ histG n m t ε := (show (10:ℝ)^14 ≤ 10^18 by norm_num).trans
    (le_min_iff.mp hb).1
  have hh := (le_min_iff.mp hb).2
  have hm := (m_small hn hF hG).le
  have ht : 10^18*ell (peak n m t ε) ≤ crossH n h m t ε := by
    split at hh
    · norm_num at hh
    · rw [history_peak hn he he' hm] at hh
      exact (le_div_iff₀ (ell_pos _)).mp hh
  have hx : 10^18 ≤ crossH n h m t ε :=
    (le_mul_of_one_le_right (by norm_num) (ell_ge_one _)).trans ht
  have hu := hx.trans (cross_trusted hn hm)
  have htm : t ≤ m := by
    by_contra! hmt
    have hc := hx.trans (cross_short (by omega : m ≤ h+t))
    have hs : 10^18 ≤ score n h m t ε := by
      apply le_max_of_le_left
      rw [mul_min_of_nonneg _ _ (by positivity)]
      exact le_min hc (by rw [← mul_div_assoc];exact hu)
    linarith only [hs,hF]
  exact ⟨trusted_plan hn he he' hF (by linarith only [hu]),second_plan hn he he' hF hG htm,ht⟩

theorem not_overlap {r s : ℝ} (hK : 2 ≤ front h t)
    (hx : 10^18*ell (peak n m t ε) ≤ crossH n h m t ε)
    (hi : inside n (front h t) (back h t) ε r)
    (hj : inside n m t ε s) : s < r := by
  by_contra! hrs
  have hk : 0 < (front h t:ℝ) := by exact_mod_cast (show 0 < front h t by omega)
  have hk' : (h:ℝ)+t ≤ 3*(front h t:ℝ) := by
    exact_mod_cast (show h+t ≤ 3*front h t by unfold front at *; omega)
  have hv' : (h:ℝ)+t ≤ 2*(back h t:ℝ) := by
    exact_mod_cast (show h+t ≤ 2*back h t by unfold back front;omega)
  have hz : (m:ℝ)*r ≤ 10^8*ell (peak n m t ε) :=
    (mul_le_mul_of_nonneg_left hrs (Nat.cast_nonneg (α := ℝ) m)).trans hj.2
  have hw : crossH n h m t ε ≤ 6*10^14*ell (peak n m t ε) := by
    apply le_of_mul_le_mul_left _ hk
    calc
      _ ≤ (front h t:ℝ)*(ε^4*((2*(back h t:ℝ))*(3*(front h t:ℝ)))*m/(n:ℝ)^2) := by
        rw [crossH,sq ((h:ℝ)+t)]
        gcongr
      _ = 6*(m:ℝ)*peak n (front h t) (back h t) ε := by unfold peak; ring
      _ ≤ 6*(m:ℝ)*(10^6*((front h t:ℝ)*r)) :=
        mul_le_mul_of_nonneg_left hi.1 (by positivity)
      _ = (front h t:ℝ)*(6*10^6*((m:ℝ)*r)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hk.le
        linarith only [hz]
  linarith only [hw,hx,ell_pos (peak n m t ε)]

end Joint.Online.Training
#print axioms Joint.Online.Training.extra
#print axioms Joint.Online.Training.not_overlap
