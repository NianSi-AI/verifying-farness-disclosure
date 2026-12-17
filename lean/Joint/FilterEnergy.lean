module

public import Joint.FilterLight

@[expose] public section

/-!
# Combining the ordinary and filtered checks at one scale
The regular check removes the possibility that the discrepancy is
concentrated on heavy letters. An expensive filtered check must then
be paid for by a nonminimal level.
-/
noncomputable section
namespace Joint.Online.Training
open scoped Classical

variable {n K k l v : ℕ} {p q : Fin n → ℝ} {ε : ℝ}

theorem regular_success (hp : Law p) (hq : Law q) (hK : 0 < K)
    (hv : 0 < v) (hvK : (v:ℝ) ≤ 3*(K:ℝ)) (he : 0 < ε) (he' : ε ≤ 1/4)
    (hd : ε ≤ Model.dist p q) (ht : 10^10 ≤ (v:ℝ)*ε^4)
    (hJ : ε^2/12 ≤ energy p q K) : 2/3 ≤ power p q v (@learn _ K) := by
  have he4 : ε^4 ≤ ε^2 := by
    rw [show (4 : ℕ) = 2+2 by rfl,pow_add]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith only [he,he'])
  have hv' := Nat.cast_nonneg (α := ℝ) v
  have hl := mul_le_mul_of_nonneg_left hJ hv'
  have ht' := ht.trans (mul_le_mul_of_nonneg_left he4 hv')
  have hvJ : 1000 ≤ (v:ℝ)*energy p q K := by linarith only [ht',hl]
  have hKJ : 1000 ≤ (K:ℝ)*energy p q K := by
    have h0 := (show 0 ≤ ε^2/12 by positivity).trans hJ
    linarith only [ht',hl,mul_le_mul_of_nonneg_right hvK h0]
  apply honest hp hq hK hv he hd hKJ hvJ
  have hs : scale (Fintype.card (Fin n)) K ≤ 1 := min_le_left _ _
  have h2 := pow_le_pow_left₀ (by positivity) hJ 2
  linarith only [mul_le_mul_of_nonneg_left h2 hv',ht,hs]

theorem cost_from_card {K V n m μ ε r : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hn : 0 < n) (hmn : m ≤ n)
    (he : 0 < ε) (hμ : 0 ≤ μ) (hl : K*ε^2 ≤ 24*m*μ)
    (hr : 0 ≤ r) (hw : V*μ^2 < 1000*window K r)
    (hg : 10^10 ≤ V*ε^4*K/n) :
    V*ε^4*K^2/n^2 ≤ 10^6*window K r ∧ 2 < m*r := by
  have h₁ : K*ε^2 ≤ 24*n*μ := by
    refine hl.trans ?_
    gcongr
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  have hp : 0 < K*r := by
    have h := mul_le_mul_of_nonneg_left (window_small hK.le hr)
      (by norm_num : (0:ℝ) ≤ 1000)
    linarith only [show 0 ≤ V*μ^2 by positivity,hw,h]
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have h₃ := mul_lt_mul_of_pos_right hw (sq_pos_of_pos hn)
    have h₄ := mul_le_mul_of_nonneg_left h₂ hV.le
    linarith only [h₃,h₄,show 0 ≤ V*μ^2*n^2 by positivity]
  · by_contra! hmr
    have h₃ : K*ε^2*r ≤ 48*μ := by
      linarith only [mul_le_mul_of_nonneg_right hl hr,mul_le_mul_of_nonneg_right hmr hμ]
    have h₄ := mul_le_mul h₁ h₃ (by positivity) (by positivity)
    have h₅ := (le_div_iff₀ hn).mp hg
    have h₆ := hw.trans_le (mul_le_mul_of_nonneg_left (window_small hK.le hr) (by norm_num))
    linarith only [mul_le_mul_of_nonneg_left h₄ hV.le,mul_le_mul_of_nonneg_right h₅ hp.le,
      mul_lt_mul_of_pos_left h₆ hn,mul_pos hn hp]

theorem smaller_letter {r : ℝ} (hp : Law p) (hq : Law q)
    (h : 2 < ((smallSet p q K).card:ℝ)*r) :
    ∃ j, 0 < p j+q j ∧ p j+q j < r := by
  by_contra! ha
  have hs := Finset.sum_le_sum (s := smallSet p q K) (fun j hj =>
    ha j ((small_mem j).mp hj).1)
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  exact h.not_ge (hs.trans (partial_mass hp hq _))

end Joint.Online.Training
#print axioms Joint.Online.Training.regular_success
#print axioms Joint.Online.Training.cost_from_card
