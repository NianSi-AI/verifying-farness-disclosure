module

public import Joint.RowPrice

@[expose] public section

/-!
# Costs per trusted column

Each bound includes the number N of rows. A stage has exactly
64 such columns. No cost is charged to a private column.
-/
noncomputable section
namespace Joint.Stage.Rows.Grid
open Draw Build
variable {s n N R M : ℕ} {ε b : ℝ} {S : Plan R M} {i : Fin R}

namespace Bill
variable (h : Bill n N ε b (length S i)) (ν : Design s)
include h

theorem sparse_base (z : Fin 64) (ht : length S i / n ≤ 1/6400) :
    N*baseRate N*b^4*(Line.width (baseRate N) (slot S i z))^2 ≤
      2100000*ν.price n ε (length S i) := by
  have h₁ := mul_le_mul h.pairs.per_pair h.powers.2 (by positivity) zero_le_one
  have hw := width_limit h.pairs S i z
  have hc := h.pairs.rate.1
  have h₂ := mul_le_mul h₁ (pow_le_pow_left₀
    (hc.le.trans (Line.width_ge hc.le _)) hw 2) (sq_nonneg _) (by positivity)
  linarith only [h₂,h.early ν ht,h.nonneg ν]

theorem direct_slot (z : Fin 64) :
    N*(layout n N ν S).cost (baseRate N) b (slot S i z) ≤
      200000000 * ν.price n ε (length S i) := by
  have ha : (layout n N ν S).auth (slot S i z) = true := certified_slot _ _ _
  rw [Line.cost,ite_eq_left ha]
  have hc := h.pairs.rate.1
  have hw0 : ((slot S i z).val:ℝ)*baseRate N ≤ Line.width (baseRate N) (slot S i z) := by
    unfold Line.width
    linarith only [hc]
  by_cases he : (layout n N ν S).early (slot S i z) = true
  · rw [ite_eq_left he]
    have hb := h.sparse_base ν z (low_length h.pairs he).1
    have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw0 2)
      (show 0 ≤ (N:ℝ)*baseRate N*b^4 by positivity)
    linarith only [h',hb,h.nonneg ν]
  rw [ite_eq_right he]
  have hw := hw0.trans (width_limit h.pairs S i z)
  have wh : 0 ≤ ((slot S i z).val:ℝ)*baseRate N := by positivity
  have hh := h.late_flat ν (high_length h.pairs he)
  have hf := h.nonneg ν
  have h₁ := mul_le_mul h.pairs.per_pair h.powers.1 (sq_nonneg _) zero_le_one
  have h₂ := mul_le_mul h.pairs.per_pair h.powers.2 (by positivity) zero_le_one
  have h₃ := mul_le_mul h₂ hw wh (by positivity)
  have hu₁ := mul_le_mul_of_nonneg_left
    (min_le_left (1:ℝ) (b^2*(((slot S i z).val:ℝ)*baseRate N)))
    (show 0 ≤ (N:ℝ)*baseRate N*b^2 by positivity)
  have hu₂ := mul_le_mul_of_nonneg_left
    (min_le_right (1:ℝ) (b^2*(((slot S i z).val:ℝ)*baseRate N)))
    (show 0 ≤ (N:ℝ)*baseRate N*b^2 by positivity)
  rcases min_choice (ε^2) (ε^4*(length S i / n)) with he'|he'
  · rw [he'] at hh
    linarith only [h₁,hu₁,hh,hf]
  · rw [he'] at hh
    linarith only [h₃,hu₂,hh,hf]

theorem survival_slot (z : Fin 64) :
    N*(layout n N ν S).survivalCost (baseRate N) b (slot S i z) ≤
      500000000000 * ν.price n ε (length S i) := by
  let D := layout n N ν S
  let l := slot S i z
  have ha : D.auth l = true := certified_slot _ _ _
  have h₁ := mul_le_mul h.pairs.per_pair h.powers.2 (by positivity) zero_le_one
  rw [Line.survivalCost,ite_eq_left ha]
  have hf := h.nonneg ν
  by_cases he : D.early l = true
  · rw [ite_eq_left he]
    have he' : (layout n N ν S).early (slot S i z) = true := he
    obtain ⟨ht,hk⟩ := low_length h.pairs he'
    have hb := h.sparse_base ν z ht
    have hu : D.offset l = if flag n N ν (length S i) then 0 else 1 := by
      simp [D,l,Line.offset,line,locate_slot]
    rw [hu]
    split
    · linarith only [hb,hf]
    next hna =>
      have hw := width_limit h.pairs S i z
      have hc := h.pairs.rate.1
      have hv := mul_le_mul h₁ hw (hc.le.trans (Line.width_ge hc.le _)) (by positivity)
      linarith only [hb,hf,hv,h.inactive ν ht hk hna]
  · rw [ite_eq_right he]
    have he' : (layout n N ν S).early (slot S i z) ≠ true := he
    linarith only [h₁,hf,h.late_fourth ν (high_length h.pairs he')]

end Bill
end Joint.Stage.Rows.Grid
#print axioms Joint.Stage.Rows.Grid.Bill.survival_slot
