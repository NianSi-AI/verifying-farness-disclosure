module

public import Joint.MarkTaylor

@[expose] public section

/-!
# Uniform estimates for a surviving transition at all hit counts

The first two bounds distinguish no past hits and exactly one.
A nonempty current trusted block always results in a factor at most
one, even when the lower relative rate is zero.
-/

noncomputable section
namespace Joint.Stage.Marks
namespace Active

variable {b w e l : ℝ} (z : Active b w e)
include z

theorem empty_generic (hl : 0 ≤ l) (hw : w+l ≤ 1/100) (k : ℕ) :
    |factor b e l k 0 - 1| ≤ b^2*l*(k+1) := by
  rw [factor,weight_zero z.b0 z.b1,one_mul,Nat.add_zero]
  obtain ⟨ht,ht'⟩ := z.expansion hl hw k
  obtain ⟨ha,ha'⟩ := abs_le.mp (z.bias_bound k)
  have hz := mul_nonneg z.b0 hl
  have hu := mul_nonneg (sq_nonneg b) hl
  have hh : (7*w+l)* (b^2*l) ≤ 1 * (b^2*l) :=
    mul_le_mul_of_nonneg_right (by linarith only [hl,hw]) hu
  rw [abs_le]
  constructor <;> linarith only [ht,ht',hh,mul_le_mul_of_nonneg_right ha hz,
    mul_le_mul_of_nonneg_right ha' hz,sq_nonneg (b*l)]

theorem nonempty_tilt (hl : 0 ≤ l) (hw : w+l ≤ 1/100) (k : ℕ) :
    tilt (bias b e (k+1)) (b*l) ≤ 1 := by
  have hu := mul_nonneg (sq_nonneg b) hl
  have hs := mul_le_mul_of_nonneg_right (z.after_hit k) (mul_nonneg z.b0 hl)
  linarith only [(z.expansion hl hw (k+1)).2,hs,
    mul_le_mul_of_nonneg_right (show l ≤ 1/2 by linarith only [hw,z.w0]) hu]

theorem nonempty_factor (hl : 0 ≤ l) (hw : w+l ≤ 1/100) (k j : ℕ) (hj : 1 ≤ j) :
    0 ≤ 1-factor b e l k j ∧
    1-factor b e l k j ≤ 7*b^2*(w+l)*(1+k+j) := by
  have hu : tilt (bias b e (k+j)) (b*l) ≤ 1 := by
    cases j with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hj)
    | succ j => exact z.nonempty_tilt hl hw (k+j)
  obtain ⟨hp,hp'⟩ := z.weight_bounds k j
  have hw' := sub_nonneg.mp hp
  have hn : 0 ≤ tilt (bias b e (k+j)) (b*l) := (z.tilt_range hl _).1
  rw [factor]
  refine ⟨sub_nonneg.mpr ((mul_le_of_le_one_left hn hw').trans hu), ?_⟩
  have hs := mul_nonneg hp (sub_nonneg.mpr hu)
  have hg := (abs_le.mp (z.empty_generic hl hw (k+j))).1
  rw [factor, weight_zero z.b0 z.b1,one_mul,Nat.add_zero,Nat.cast_add] at hg
  have ht := mul_nonneg (sq_nonneg b) z.w0
  have ht' := mul_nonneg (sq_nonneg b) hl
  linarith only [hs,hg,hp',ht,ht',mul_nonneg ht (Nat.cast_nonneg (α:=ℝ) k),
    mul_nonneg ht' (Nat.cast_nonneg (α:=ℝ) k),mul_nonneg ht' (Nat.cast_nonneg (α:=ℝ) j)]

theorem estimates (hl : 0 ≤ l) (hw : w+l ≤ 1/100) :
    (1 ≤ factor b e l 0 0 ∧ factor b e l 0 0 ≤ 1+7*b^2*l*(w+l)) ∧
    |factor b e l 1 0 - Real.exp (-(b^2*l))| ≤ 7*b^2*l*(w+l) ∧
    (∀ k, |factor b e l k 0 - 1| ≤ b^2*l*(k+1)) ∧
    (∀ k j, 1 ≤ j → 0 ≤ 1-factor b e l k j ∧
      1-factor b e l k j ≤ 7*b^2*(w+l)*(1+k+j)) ∧
    ∀ k j, 0 ≤ factor b e l k j ∧ factor b e l k j ≤ Real.exp l :=
  ⟨z.empty_zero hl hw,z.empty_one hl hw,z.empty_generic hl hw,
    z.nonempty_factor hl hw,z.factor_range hl⟩

end Active
end Joint.Stage.Marks
#print axioms Joint.Stage.Marks.Active.estimates
