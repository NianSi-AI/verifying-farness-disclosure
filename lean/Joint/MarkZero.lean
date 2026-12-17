module

public import Joint.MarkAllocate

@[expose] public section

/-!
# The empty report in the two-rate simulation

A single small history block can lower the odds of the larger true
rate by at most a factor 1 − 7 b l. This is uniform all the way to
a zero lower rate.
-/

noncomputable section
namespace Joint.Stage.Marks
namespace Ready

variable {p b l : ℝ} (z : Ready p b l)
include z

theorem alloc_diff (i : ℕ) :
    0 ≤ allocated p b l (1+b) i - allocated p b l (1-b) i ∧
    allocated p b l (1+b) i - allocated p b l (1-b) i ≤
      (6*b) * (poi l (i+1) * ((i+1:ℕ):ℝ)) := by
  have h := (poi_law z.l0).1 (i+1)
  have hd := z.moment_pos (i+1)
  have ho := O_nonneg z.b0 z.b1 (i+1)
  have hx : (1+b)^(i+1) - (1-b)^(i+1) = 2 * O b (i+1) := by unfold O; ring
  unfold allocated
  rw [←mul_sub, ←sub_div,hx]
  refine ⟨mul_nonneg h (div_nonneg (mul_nonneg (by norm_num) ho) hd.le),?_⟩
  rw [←mul_assoc (6*b), mul_comm (6*b), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ h
  apply (div_le_iff₀ hd).mpr
  have hf : F b (i+1) ≤ 3 * moment p b (i+1) := by
    have hw : F b (i+1) + O b (i+1) = (1+b)^(i+1) := by unfold F O; ring
    linarith only [ho,hw,z.moment_lower (i+1)]
  have hh := mul_le_mul_of_nonneg_left hf
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (i+1)) z.b0)
  linarith only [O_le z.b0 z.b1 (i+1),hh]

theorem empty_diff :
    0 ≤ report p b l (1-b) 0 - report p b l (1+b) 0 ∧
    report p b l (1-b) 0 - report p b l (1+b) 0 ≤ 6*b*l := by
  have sp := (z.alloc_sum (add_nonneg zero_le_one z.b0) le_rfl).1
  have sm := (z.alloc_sum (sub_nonneg.mpr z.b1) (by linarith [z.b0])).1
  have ss := (sp.hasSum.sub sm.hasSum)
  have sl := (poi_tail_mass z.l0).mul_left (6*b)
  rw [report,report,sub_sub_sub_cancel_left]
  constructor
  · rw [←ss.tsum_eq]
    exact tsum_nonneg fun i => (z.alloc_diff i).1
  · exact hasSum_le (fun i => (z.alloc_diff i).2) ss sl

theorem empty_ratio :
    1 - 7*b*l ≤ report p b l (1+b) 0 / report p b l (1-b) 0 ∧
    report p b l (1+b) 0 / report p b l (1-b) 0 ≤ 1 := by
  obtain ⟨h,h'⟩ := z.empty_diff
  have hw : (97:ℝ)/100 ≤ report p b l (1-b) 0 := by
    rw [report]
    linarith only [z.l1, (z.alloc_sum (sub_nonneg.mpr z.b1) (by linarith [z.b0])).2]
  have hp : 0 < report p b l (1-b) 0 := lt_of_lt_of_le (by norm_num) hw
  refine ⟨(le_div_iff₀ hp).mpr ?_, (div_le_one hp).mpr (sub_nonneg.mp h)⟩
  have hu := mul_nonneg z.b0 z.l0
  linarith only [h',hu,mul_le_mul_of_nonneg_left hw hu]

end Ready
end Joint.Stage.Marks
#print axioms Joint.Stage.Marks.Ready.empty_ratio
