module

public import Joint.MarkSwitch
public import Joint.Poisson

@[expose] public section

/-!
# Conditional allocation of each incoming private count

The two true count rates on the equality side are 1+b and 1-b.
The posterior probability of the larger rate is p. A nonempty fabricated
count j is reweighted by the j-th power of the true rate divided by the
posterior moment. The count averaged over the posterior is exactly Poisson,
including at the empty count. All sums here are on the full natural numbers.
-/

noncomputable section
namespace Joint.Stage.Marks

variable {p b l r : ℝ}

/-- Conditional probability of the two rates and current exposure. -/
structure Ready (p b l : ℝ) : Prop where
  p0 : 1/3 ≤ p
  p1 : p ≤ 1
  b0 : 0 ≤ b
  b1 : b ≤ 1
  l0 : 0 ≤ l
  l1 : l ≤ 1/100

def moment (p b : ℝ) (j : ℕ) := p * (1+b)^j + (1-p) * (1-b)^j

def allocated (p b l r : ℝ) (i : ℕ) :=
  poi l (i+1) * (r^(i+1) / moment p b (i+1))

def report (p b l r : ℝ) : ℕ → ℝ
  | 0 => 1 - ∑' i, allocated p b l r i
  | (i+1) => allocated p b l r i

theorem poi_tail_sum (hl : 0 ≤ l) :
    HasSum (fun i : ℕ => poi l (i+1)) (1-Real.exp (-l)) := by
  rw [hasSum_nat_add_iff (f := poi l),Finset.sum_range_one]
  have h₀ : poi l 0 = Real.exp (-l) := by simp [poi]
  rw [h₀,sub_add_cancel]
  exact (poi_law hl).2

theorem poi_tail_mass (hl : 0 ≤ l) :
    HasSum (fun i : ℕ => poi l (i+1) * ((i+1:ℕ):ℝ)) l := by
  have hs := (poi_law hl).2.mul_left l
  rw [mul_one] at hs
  refine hs.congr_fun fun i => ?_
  unfold poi
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hn : 0 < ((i+1:ℕ):ℝ) := by positivity
  have hf : 0 < (i.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos i)
  field_simp

namespace Ready
variable (z : Ready p b l)
include z

theorem moment_lower (i : ℕ) : (1+b)^i ≤ 3 * moment p b i := by
  unfold moment
  have h := mul_nonneg (sub_nonneg.mpr z.p1) (pow_nonneg (sub_nonneg.mpr z.b1) i)
  have h' := mul_le_mul_of_nonneg_right z.p0 (pow_nonneg (add_nonneg zero_le_one z.b0) i)
  linarith only [h,h']

theorem moment_pos (i : ℕ) : 0 < moment p b i := by
  have h : 0 < (1+b)^i := pow_pos (by linarith [z.b0]) i
  linarith only [h,z.moment_lower i]

theorem alloc_le (hr : 0 ≤ r) (hr' : r ≤ 1+b) (i : ℕ) :
    0 ≤ allocated p b l r i ∧ allocated p b l r i ≤ 3 * poi l (i+1) := by
  have hi := (poi_law z.l0).1 (i+1)
  unfold allocated
  refine ⟨mul_nonneg hi (div_nonneg (pow_nonneg hr _) (z.moment_pos _).le), ?_⟩
  rw [mul_comm 3]
  exact mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (z.moment_pos _)).mpr ((pow_le_pow_left₀ hr hr' _).trans (z.moment_lower _))) hi

theorem alloc_sum (hr : 0 ≤ r) (hr' : r ≤ 1+b) :
    Summable (allocated p b l r) ∧ (∑' i, allocated p b l r i) ≤ 3*l := by
  have h := (poi_tail_sum z.l0).mul_left 3
  have hs := Summable.of_nonneg_of_le (fun i => (z.alloc_le hr hr' i).1)
    (fun i => (z.alloc_le hr hr' i).2) h.summable
  refine ⟨hs,(hs.tsum_le_tsum (fun i => (z.alloc_le hr hr' i).2) h.summable).trans ?_⟩
  rw [h.tsum_eq]
  linarith only [Real.one_sub_le_exp_neg l]

theorem report_law (hr : 0 ≤ r) (hr' : r ≤ 1+b) : Law (report p b l r) := by
  obtain ⟨hs,hs'⟩ := z.alloc_sum hr hr'
  constructor
  · intro i
    cases i with
    | zero => rw [report]; linarith only [hs',z.l1]
    | succ i => exact (z.alloc_le hr hr' i).1
  · have hh : HasSum (fun i => report p b l r (i+1)) (∑' i, allocated p b l r i) :=
      hs.hasSum
    rw [hasSum_nat_add_iff (f := report p b l r),Finset.sum_range_one,report,add_sub_cancel] at hh
    exact hh

theorem positive (i : ℕ) :
    p * allocated p b l (1+b) i + (1-p) * allocated p b l (1-b) i =
      poi l (i+1) := by
  have hd := z.moment_pos (i+1)
  unfold allocated
  field_simp
  unfold moment
  ring

theorem exact_count (j : ℕ) :
    p * report p b l (1+b) j + (1-p) * report p b l (1-b) j = poi l j := by
  cases j with
  | succ i => exact z.positive i
  | zero =>
    have sp := (z.alloc_sum (add_nonneg zero_le_one z.b0) le_rfl).1
    have sm := (z.alloc_sum (sub_nonneg.mpr z.b1) (by linarith [z.b0])).1
    have he := ((sp.hasSum.mul_left p).add (sm.hasSum.mul_left (1-p))).congr_fun
      (fun i => (z.positive i).symm)
    have he' := he.unique (poi_tail_sum z.l0)
    rw [report,report,show poi l 0 = Real.exp (-l) by simp [poi]]
    linarith only [he']

theorem laws :
    Law (report p b l (1+b)) ∧ Law (report p b l (1-b)) ∧
    ∀ j, p * report p b l (1+b) j + (1-p) * report p b l (1-b) j = poi l j :=
  ⟨z.report_law (add_nonneg zero_le_one z.b0) le_rfl,
    z.report_law (sub_nonneg.mpr z.b1) (by linarith [z.b0]),z.exact_count⟩

end Ready
end Joint.Stage.Marks
#print axioms Joint.Stage.Marks.Ready.laws
