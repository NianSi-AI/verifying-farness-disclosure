module

public import Joint.RowLocal

@[expose] public section

/-!
# Recursion for the squared density error

The density is that of paths still carried as light after the prefix.
Bounding its square by twice the squared error plus two allows the
smaller, unweighted cost estimate to be used for the additive term.
No maximal inequality or optional stopping is needed.
-/
noncomputable section
namespace Joint.Stage.Rows.Line
open Online

variable {T : ℕ} {c b : ℝ} (D : Line T)

def survivalCost (c b : ℝ) (i : Fin T) :=
  if D.auth i then
    if D.early i then c*b^4 * (80*(width c i)^2 + 10*D.offset i*width c i)
    else 10*c*b^4
  else 0

def squaredError (c b : ℝ) (r : ℕ) :=
  accept (product (D.reference c b)) (fun x => (D.density c b r x-1)^2)

def carry (c b : ℝ) (i : Fin T) := if D.auth i then 10*c*b^4 else 0

theorem square_expand {Y : Type} [Fintype Y] {w : Y → ℝ} (hw : Law w)
    (g : Y → ℝ) (z : ℝ) :
    accept w (fun y => (z*(1+g y)-1)^2) =
    (z-1)^2 + 2*(z-1)*z*accept w g + z^2*accept w (fun y => (g y)^2) := by
  have hp (y : Y) : (z*(1+g y)-1)^2 =
      (z-1)^2 + 2*(z-1)*z*g y + z^2*(g y)^2 := by ring
  simp_rw [hp]
  rw [avg_add,avg_add,avg_scale,avg_scale,Decision.accept_const hw]

namespace Small
variable {D} (h : D.Small c b)
include h

theorem square_nonneg (i : Fin T) (x : Trace T) : 0 ≤ D.square c b i x := by
  have hv := (D.reference_valid h.hc.le h.low.le h.weak).2 i x
  exact tsum_nonneg fun z => mul_nonneg (hv.1 z) (sq_nonneg _)

theorem local_recursion {i : Fin T} (ht : D.auth i = true) (x : Trace T) :
    accept (D.reference c b i x)
      (fun z => (D.density c b i.val x*(1+D.increment c b i x z)-1)^2) ≤
        (1+10*c*b^4)*(D.density c b i.val x-1)^2+D.expense c b i (seen i.val x) := by
  rw [square_expand ((D.reference_valid h.hc.le h.low.le h.weak).2 i x)]
  have h₁ := mul_nonneg (sq_nonneg (D.density c b i.val x - 2)) (h.square_nonneg i x)
  have h₂ := mul_le_mul_of_nonneg_left (h.variance_uniform ht x)
    (sq_nonneg (D.density c b i.val x-1))
  have h₃ := h.local_expense ht x
  unfold drift at h₃
  change _ + (D.density c b i.val x)^2 * D.square c b i x ≤ _
  linarith only [h₁,h₂,h₃]

theorem cost_average {i : Fin T} (ht : D.auth i = true) :
    accept (product (D.reference c b)) (fun x => D.expense c b i (seen i.val x)) ≤
      D.survivalCost c b i := by
  have ha := D.reference_valid h.hc.le h.low.le h.weak
  unfold expense survivalCost
  rw [ite_eq_left ht]
  by_cases he : D.early i = true
  · simp only [ite_eq_left he]
    rw [avg_scale,avg_add,avg_add,avg_scale,avg_scale,Decision.accept_const ha.law,
      count_mean ha (D.reference_rate c b) i.isLt.le]
    have hc := h.hc
    have h₁ := count_second ha (D.reference_rate c b) i.isLt.le
    have hm : (i.val:ℝ)*c ≤ width c i := by unfold width; linarith only [hc]
    have hw := (width_ge hc.le i)
    have h₂ := mul_le_mul_of_nonneg_left hm (hc.le.trans hw)
    have h₃ := mul_le_mul_of_nonneg_left hm (D.offset_nn i)
    have h₄ := pow_le_pow_left₀ (by positivity) hm 2
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [avg_scale]
    linarith only [h₁,h₂,h₃,h₄]
  · simp only [ite_eq_right he,Decision.accept_const ha.law,le_refl]

theorem error_step (i : Fin T) :
    D.squaredError c b (i.val+1) ≤
      (1+D.carry c b i)*D.squaredError c b i.val+D.survivalCost c b i := by
  have ha := D.reference_valid h.hc.le h.low.le h.weak
  unfold squaredError
  simp_rw [density_next]
  by_cases ht : D.auth i = true
  · have he : Before i.val (fun x => fun z =>
        (D.density c b i.val x*(1+D.increment c b i x z)-1)^2) := by
      intro x y e
      dsimp only
      rw [D.density_before _ _ _ x y e,D.increment_pred _ _ i x y e]
    rw [ha.step i _ he]
    apply (Decision.accept_mono ha.law (h.local_recursion ht)).trans
    rw [avg_add,avg_scale,carry,ite_eq_left ht]
    exact add_le_add_right (h.cost_average ht) _
  · simp only [carry,survivalCost,increment,ite_eq_right ht,add_zero,mul_one,one_mul,le_refl]

theorem carry_nonneg (i : Fin T) : 0 ≤ D.carry c b i := by
  have hc := h.hc
  unfold carry
  split <;> positivity

theorem survival_nonneg (i : Fin T) : 0 ≤ D.survivalCost c b i := by
  have hc := h.hc
  have hn := D.offset_nn i
  have hp := hc.trans_le (width_ge hc.le i)
  unfold survivalCost
  split_ifs <;> positivity

theorem carry_small : ∑ i, D.carry c b i ≤ 1/2 := by
  have hc := h.hc
  have h₀ : ∑ i, D.carry c b i ≤
      ∑ i, (if D.watch i then (1:ℕ) else 0:ℕ)*(10*c*b^4) := by
    refine Finset.sum_le_sum fun i _ => ?_
    cases ha : D.auth i <;> cases he : D.early i <;>
      simp [watch,carry,ha,he]
    positivity
  rw [← Finset.sum_mul,← Nat.cast_sum] at h₀
  have hh := h.rare
  have e : occasions D.watch T = ∑ i, (if D.watch i then (1:ℕ) else 0) := by simp [occasions]
  rw [← e] at h₀
  have hh' : b^4 ≤ 1 := by
    have hv := h.hb
    have hl := h.hb'
    exact pow_le_one₀ hv.le (by linarith only [hl])
  refine h₀.trans ?_
  linarith only [hh,mul_le_mul_of_nonneg_left hh'
    (show 0 ≤ (occasions D.watch T:ℝ)*c by positivity)]
end Small
end Joint.Stage.Rows.Line
#print axioms Joint.Stage.Rows.Line.Small.error_step
