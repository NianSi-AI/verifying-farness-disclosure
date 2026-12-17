module

public import Joint.RowEnvelope

@[expose] public section

/-!
# The cost of a single mask destination

After the pivot, private factors cancel in the squared density.
The number of columns counted in the exponential is the prefix
through the pivot plus only the trusted part of the suffix.
-/
noncomputable section
namespace Joint.Stage.Rows
variable {T : ℕ} {c b y : ℝ}

def against (p : Entry → ℝ) (y : ℝ) := ∑ z, (p z)^2 / fair (chance y) z

theorem against_nn {p : Entry → ℝ} (hy : 0 < y) : 0 ≤ against p y :=
  Finset.sum_nonneg fun z _ => div_nonneg (sq_nonneg _)
    (fair_pos (chance_pos hy) (chance_bounds hy.le).2 z).le

theorem miss_cost (hy : 0 < y) : against missOnly y ≤ Real.exp y := by
  have he : fair (chance y) none = 1/(1+y) := odds_empty hy.le
  unfold against
  rw [Fintype.sum_option,Fintype.sum_bool,he]
  simpa [missOnly,add_comm] using Real.add_one_le_exp y

theorem hit_cost (hy : 0 < y) (c : ℝ) (hy' : y ≤ 1) :
    against (hitOnly c) y ≤ 8*c^2/y := by
  unfold against
  rw [Fintype.sum_option,Fintype.sum_bool,fair_hit,fair_hit]
  simp [hitOnly,chance]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hy' (sq_nonneg c)]

theorem factor_cancel (hy : 0 < y) : against (fair (chance y)) y = 1 := by
  have hv := fair_pos (chance_pos hy) (chance_bounds hy.le).2
  have he (z : Entry) : (fair (chance y) z)^2 / fair (chance y) z = fair (chance y) z := by
    rw [sq,mul_div_cancel_right₀ _ (hv z).ne']
  unfold against
  simp only [he, Decision.mass (fair_law (chance_bounds hy.le).1 (chance_bounds hy.le).2.le)]

theorem true_cost (hy : 0 < y) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 2*chance y) :
    against (fair v) y ≤ Real.exp y := by
  have he : fair (chance y) none = 1/(1+y) := odds_empty hy.le
  have hn : fair v none = 1-v := rfl
  refine le_trans ?_ (Real.add_one_le_exp y)
  unfold against
  rw [Fintype.sum_option,Fintype.sum_bool,he,hn,fair_hit,fair_hit,fair_hit,fair_hit]
  unfold chance at hv' ⊢
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)] at hv'
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hv' (mul_nonneg hv (by positivity : 0 ≤ 1+y))]

namespace Line
variable (D : Line T)

def toll (c y : ℝ) (r l i : Fin T) :=
  Real.exp (D.exposure l i*y) * (if i=r then 8*c^2/y else 1) *
    (if i=l then 8*c^2/y else 1)

theorem toll_sum (c y : ℝ) (r l : Fin T) :
    (∏ i, D.toll c y r l i) = Real.exp (D.span l*y) * (8*c^2/y)^2 := by
  unfold toll span
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,← Real.exp_sum,← Finset.sum_mul]
  simp only [Fintype.prod_ite_eq']
  ring

namespace Small
variable {D} (h : D.Small c b)
include h

theorem toll_le (hy : 0 < y) (hy' : y ≤ 1) (hc : c ≤ chance y)
    {r l : Fin T} (hr : r < l) (i : Fin T) :
    against (D.cover c b y r l i) y ≤ D.toll c y r l i := by
  have hh := Real.one_le_exp hy.le
  have h₁ := le_mul_of_one_le_left (show 0 ≤ 8*c^2/y by positivity) hh
  unfold cover toll exposure
  by_cases hi : l < i
  · have hr' : i ≠ r := (hr.trans hi).ne'
    have hl : i ≠ l := hi.ne'
    simp only [ite_eq_left hi,not_le.mpr hi,false_or,ite_eq_right hr',ite_eq_right hl,mul_one]
    cases ht : D.auth i
    · simp [continuation,ht,factor_cancel hy]
    · simp only [continuation,ht,ite_true,reality,one_mul]
      exact true_cost hy h.inflate.1.le (by linarith only [hc,h.inflate.2.1])
  have hl : i ≤ l := le_of_not_gt hi
  rw [ite_eq_right hi,ite_eq_left (Or.inl hl),one_mul]
  by_cases hri : i=r
  · simpa [hri,hr.ne] using (hit_cost hy c hy').trans h₁
  by_cases hli : i=l
  · simpa [hli,hr.ne'] using (hit_cost hy c hy').trans h₁
  · simpa [hri,hli] using miss_cost hy

theorem cover_total (hy : 0 < y) (hy' : y ≤ 1) (hc : c ≤ chance y)
    {r l : Fin T} (hr : r < l) :
    ∑ x : Trace T, (∏ i, D.cover c b y r l i (x i))^2/maskPath T y x ≤
      Real.exp (D.span l*y)*(8*c^2/y)^2 := by
  have he : ∑ x : Trace T, (∏ i, D.cover c b y r l i (x i))^2/maskPath T y x =
      ∏ i, against (D.cover c b y r l i) y := by
    unfold against
    rw [Fintype.prod_sum]
    simp only [Finset.prod_div_distrib,←Finset.prod_pow,maskPath,tensor]
  rw [he,← D.toll_sum c y r l]
  exact Finset.prod_le_prod₀ (fun _ _ => against_nn hy) (fun i _ => h.toll_le hy hy' hc hr i)
end Small
end Line
end Joint.Stage.Rows
#print axioms Joint.Stage.Rows.Line.Small.cover_total
