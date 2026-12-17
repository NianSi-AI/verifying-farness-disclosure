module

public import Joint.FilterEnergy
public import Joint.LevelBudget

@[expose] public section

/-!
# Local obstruction for a sparse training length

A failed pair of checks forces a positive level above another positive
level. Its probability lies in an explicit interval with a logarithmic
right endpoint.
-/

noncomputable section
namespace Joint.Online.Training
open Budget
variable {n K k l v : ℕ} {p q : Fin n → ℝ} {ε : ℝ}

def wins (p q : Fin n → ℝ) (K v : ℕ) :=
  2/3 ≤ power p q v (@learn _ K) ∨
  2/3 ≤ power p q v (filtered (K/2) (K-K/2))

def peak (n K v ε : ℝ) := v*ε^4*K^2/n^2

def inside (n K v ε r : ℝ) :=
  peak n K v ε ≤ 10^6*(K*r) ∧ K*r ≤ 10^8 * ell (peak n K v ε)

theorem window_log {B K r : ℝ} (hB : 0 < B) (h : B ≤ 10^6*window K r) :
    K*r ≤ 10^8 * ell B := by
  have hx : Real.exp (K*r/8) ≤ (8*10^6)*(1/B) := by
    have he := h.trans (mul_le_mul_of_nonneg_left (window_large K r) (by norm_num))
    rw [neg_div,Real.exp_neg,← div_eq_mul_inv,← mul_div_assoc,le_div_iff₀ (Real.exp_pos _)] at he
    rw [← mul_div_assoc,le_div_iff₀ hB]
    linarith only [he]
  have hlog := Real.log_le_log (Real.exp_pos _) hx
  rw [Real.log_exp,Real.log_mul (by norm_num) (by positivity)] at hlog
  have hc := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8*10^6)
  unfold ell
  have hu := hlog.trans (add_le_add hc (le_max_right (0:ℝ) (Real.log (1/B))))
  have hh : 0 ≤ max 0 (Real.log (1/B)) := le_max_left _ _
  linarith only [hu,hh]

theorem forced_letter (hp : Law p) (hq : Law q) (hn : 0 < (n:ℝ))
    (hK : 2 ≤ K) (hKn : (K:ℝ) ≤ n)
    (hv : 0 < (v:ℝ)) (hvK : (v:ℝ) ≤ 3*(K:ℝ))
    (he : 0 < ε) (he' : ε ≤ 1/4) (hd : ε ≤ Model.dist p q)
    (hg : 10^10 ≤ (v:ℝ)*ε^4*K/n) (hmiss : ¬ wins p q K v) :
    ∃ i j, 0 < p j+q j ∧ p j+q j < p i+q i ∧ inside n K v ε (p i+q i) := by
  have hk : 0 < K := by omega
  have hk' : 0 < (K:ℝ) := by exact_mod_cast hk
  have ht : 10^10 ≤ (v:ℝ)*ε^4 := hg.trans ((div_le_iff₀ hn).mpr
    (mul_le_mul_of_nonneg_left hKn (by positivity)))
  have hJ : energy p q K < ε^2/12 := lt_of_not_ge fun hl =>
    hmiss (Or.inl (regular_success hp hq hk (by exact_mod_cast hv) hvK he he' hd ht hl))
  let k := K/2
  let l := K-K/2
  have hsplit : K = k+l := by unfold k l; omega
  have hs : (K:ℝ) = (k:ℝ)+l := by exact_mod_cast hsplit
  have hkl : (k:ℝ) ≤ l := by exact_mod_cast (show k ≤ l by unfold k l; omega)
  have hlight := light_difference hp hq hk' he hd hJ
  have hm := light_alignment hp hq hsplit (by unfold k; omega) he hlight
  have hn' : ((smallSet p q K).card:ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_univ (smallSet p q K)).trans_eq (Fintype.card_fin _)
  have ha : 0 < alignment p q k l := by
    by_contra! hu
    have hl := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 24) (Nat.cast_nonneg (α := ℝ) (smallSet p q K).card)) hu
    exact (not_lt_of_ge (hm.trans hl)) (mul_pos hk' (sq_pos_of_pos he))
  have hf : power p q v (filtered k l) < 2/3 :=
    lt_of_not_ge (fun hh => hmiss (Or.inr hh))
  obtain ⟨i,hi⟩ := expensive hp hq hs hkl hv hvK hf ha
  have hr := add_nonneg (hp.1 i) (hq.1 i)
  obtain ⟨hz,hs'⟩ := cost_from_card hk' hv hn hn' he ha.le hm hr hi hg
  obtain ⟨j,hj,hji⟩ := smaller_letter hp hq hs'
  have hb : 0 < peak n K v ε := by unfold peak; positivity
  exact ⟨i,j,hj,hji,hz.trans (mul_le_mul_of_nonneg_left (window_small hk'.le hr)
    (by norm_num)),window_log hb hz⟩

end Joint.Online.Training
#print axioms Joint.Online.Training.forced_letter
