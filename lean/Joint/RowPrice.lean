module

public import Joint.RowPayment

@[expose] public section

/-!
# Scalar lower bounds on the atomic price

The low-exposure range never hits the information cap. In the late
range the floor of the denominator suffices, even when the cap binds.
-/
noncomputable section
namespace Joint.Stage.Rows.Grid
open Build
variable {s n N : ℕ} {ε b K : ℝ} {ν : Design s}

structure Bill (n N : ℕ) (ε b K : ℝ) : Prop where
  pairs : Pairs n N
  ep : 0 < ε
  cap : ε ≤ 1/4
  bias : 0 < b
  upper : b ≤ 2*ε
  size : 1 ≤ K

theorem response_ceiling (ν : Design s) (K : ℝ) : ν.response K ≤ 1 := by
  apply le_trans _ ν.mass
  exact Finset.sum_le_sum fun j _ =>
    mul_le_of_le_one_right (ν.nonneg j) (phi_ceiling _)

namespace Bill
variable (h : Bill n N ε b K)
include h

theorem positive : 0 < K/n := div_pos (zero_lt_one.trans_le h.size) h.pairs.posn
theorem denom_pos (ν : Design s) : 0 < ν.denom n K :=
  h.positive.trans_le (ν.floor_le n (zero_le_one.trans h.size))

omit h in
theorem denom_upper (ν : Design s) : ν.denom n K ≤ K/n+1 :=
  add_le_add_right (response_ceiling ν K) _

theorem nonneg (ν : Design s) : 0 ≤ ν.price n ε K :=
  (ν.price_bounds h.pairs.posn ε (zero_lt_one.trans_le h.size)).1

theorem powers : b^2 ≤ 4*ε^2 ∧ b^4 ≤ 16*ε^4 := by
  have h₂ := pow_le_pow_left₀ h.bias.le h.upper 2
  have h₄ := pow_le_pow_left₀ h.bias.le h.upper 4
  constructor <;> linarith only [h₂,h₄]

omit h in
theorem price_id (ν : Design s) :
    ν.price n ε K = min (ε^2) (ε^4*(K/n)^2/ν.denom n K) := by
  unfold Design.price
  congr 1
  ring

theorem either (ν : Design s) :
    ν.price n ε K = ε^2 ∨ ν.price n ε K*ν.denom n K = ε^4*(K/n)^2 := by
  rw [price_id ν]
  rcases le_total (ε^2) (ε^4*(K/n)^2/ν.denom n K) with h₁|h₁
  · exact Or.inl (min_eq_left h₁)
  · rw [min_eq_right h₁]
    exact Or.inr (div_mul_cancel₀ _ (h.denom_pos ν).ne')

theorem sparse (ν : Design s) (ht : K/n ≤ 1/6400) :
    ν.price n ε K*ν.denom n K = ε^4*(K/n)^2 := by
  rw [price_id ν,min_eq_right _,div_mul_cancel₀ _ (h.denom_pos ν).ne']
  rw [div_le_iff₀ (h.denom_pos ν)]
  have he : ε^2 ≤ 1 := by nlinarith only [h.ep,h.cap]
  have hh : ε^2*(K/n) ≤ ν.denom n K :=
    (mul_le_of_le_one_left h.positive.le he).trans
      (ν.floor_le n (zero_le_one.trans h.size))
  have hl : ε^2*(K/n) ≤ ε^2 := mul_le_of_le_one_right (sq_nonneg _) (by linarith only [ht])
  have hn := h.positive
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul hl hh (by positivity) (sq_nonneg _))

theorem early (ν : Design s) (ht : K/n ≤ 1/6400) :
    ε^4*(K/n)^2 ≤ 2*ν.price n ε K := by
  have hd : ν.denom n K ≤ 2 := by linarith only [denom_upper (n := n) (K := K) ν,ht]
  rw [← h.sparse ν ht,mul_comm 2]
  exact mul_le_mul_of_nonneg_left hd (h.nonneg ν)

theorem inactive (ν : Design s) (ht : K/n ≤ 1/6400) (hk : 192*K/N ≤ 1)
    (ha : flag n N ν K ≠ true) : ε^4*(K/n) ≤ 193*ν.price n ε K := by
  have hc := effect_cover ν h.pairs.posN h.size hk
  have he : effect N ν K < K/n := lt_of_not_ge (fun h' => ha (decide_eq_true h'))
  have hd : ν.denom n K ≤ 193*(K/n) := by
    rw [Design.denom]
    linarith only [hc,he]
  apply le_of_mul_le_mul_right _ h.positive
  linarith only [mul_le_mul_of_nonneg_left hd (h.nonneg ν),h.sparse ν ht]

theorem active (ν : Design s) (ht : K/n ≤ 1/6400) (hk : 192*K/N ≤ 1)
    (ha : K/n ≤ effect N ν K) :
    ε^4*(K/n)^2/effect N ν K ≤ 193*ν.price n ε K := by
  have hc := effect_cover ν h.pairs.posN h.size hk
  have hd : ν.denom n K ≤ 193*effect N ν K := by
    rw [Design.denom]
    linarith only [hc,ha]
  rw [div_le_iff₀ (h.positive.trans_le ha)]
  linarith only [mul_le_mul_of_nonneg_left hd (h.nonneg ν),h.sparse ν ht]

theorem late_flat (ν : Design s) (ht : 1/38400 ≤ K/n) :
    min (ε^2) (ε^4*(K/n)) ≤ 38401*ν.price n ε K := by
  rcases h.either ν with he|he
  · apply (min_le_left _ _).trans
    linarith only [he,sq_nonneg ε]
  apply (min_le_right _ _).trans
  apply le_of_mul_le_mul_right _ h.positive
  have hd : ν.denom n K ≤ 38401*(K/n) := by linarith only [denom_upper (n := n) (K := K) ν,ht]
  linarith only [he,mul_le_mul_of_nonneg_left hd (h.nonneg ν)]

theorem late_fourth (ν : Design s) (ht : 1/38400 ≤ K/n) :
    ε^4 ≤ 2*38400^2*ν.price n ε K := by
  rcases h.either ν with he|he
  · have hh : ε^2 ≤ 1 := by nlinarith only [h.ep,h.cap]
    linarith only [he,sq_nonneg ε,mul_le_mul_of_nonneg_left hh (sq_nonneg ε)]
  have ht' : 1 ≤ 38400*(K/n) := by linarith only [ht]
  have h₂ := pow_le_pow_left₀ zero_le_one ht' 2
  have h₃ := mul_le_mul_of_nonneg_right ht' h.positive.le
  have hd : ν.denom n K ≤ 2*38400^2*(K/n)^2 := by
    linarith only [denom_upper (n := n) (K := K) ν,h₂,h₃,sq_nonneg (K/n)]
  apply le_of_mul_le_mul_right _ (pow_pos h.positive 2)
  linarith only [he,mul_le_mul_of_nonneg_left hd (h.nonneg ν)]

end Bill
end Joint.Stage.Rows.Grid
#print axioms Joint.Stage.Rows.Grid.Bill.active
