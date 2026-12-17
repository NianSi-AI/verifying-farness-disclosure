module

public import Joint.MarkZero

@[expose] public section

/-!
# Prior weights for the two true light rates on unswitched prefixes

After k observations the two weights are proportional to
e (1+b)^k and (1-b)^k. Their ratio is never used, even at b=1.
The correction e is a product of factors, one per block. In the
active range we prove the additive lower bound 1-7*b*w on it.
Here w is cumulative relative effort.
-/

noncomputable section
namespace Joint.Stage.Marks

def total (b e : ℝ) (k : ℕ) : ℝ := e * (1+b)^k + (1-b)^k

def post (b e : ℝ) (k : ℕ) : ℝ := e * (1+b)^k / total b e k

def bias (b e : ℝ) (k : ℕ) : ℝ := 2*post b e k - 1

structure Active (b w e : ℝ) : Prop where
  b0 : 0 ≤ b
  b1 : b ≤ 1
  w0 : 0 ≤ w
  w1 : w ≤ 1/100
  e0 : 1-7*b*w ≤ e
  e1 : e ≤ 1

namespace Active
variable {b w e l : ℝ} (z : Active b w e)
include z

omit z in
theorem initial (h : 0 ≤ b) (h' : b ≤ 1) : Active b 0 1 :=
  ⟨h,h',le_rfl,by norm_num,by simp,le_rfl⟩

theorem half : 1/2 ≤ e := by
  linarith only [z.e0,z.w1,mul_le_mul_of_nonneg_right z.b1 z.w0]

theorem product {v : ℝ} (hl : 0 ≤ l) (hw : w+l ≤ 1/100)
    (hv : 1-7*b*l ≤ v) (hv' : v ≤ 1) : Active b (w+l) (e*v) := by
  have he : 0 < e := by linarith [z.half]
  refine ⟨z.b0,z.b1,add_nonneg z.w0 hl,hw,?_,(mul_le_of_le_one_right he.le hv').trans z.e1⟩
  · linarith only [z.e0,mul_le_mul_of_nonneg_left hv he.le,
      mul_le_mul_of_nonneg_right z.e1 (mul_nonneg z.b0 hl)]

theorem high (k : ℕ) : 0 < e*(1+b)^k := by
  have he : 0 < e := by linarith [z.half]
  exact mul_pos he (pow_pos (by linarith [z.b0]) _)

theorem total_pos (k : ℕ) : 0 < total b e k :=
  add_pos_of_pos_of_nonneg (z.high k) (pow_nonneg (sub_nonneg.mpr z.b1) k)

theorem posterior (k : ℕ) : 1/3 ≤ post b e k ∧ post b e k ≤ 1 := by
  have hp := z.total_pos k
  have hu := pow_nonneg (add_nonneg zero_le_one z.b0) k
  have hv := pow_nonneg (sub_nonneg.mpr z.b1) k
  have hm := pow_le_pow_left₀ (sub_nonneg.mpr z.b1)
    (show 1-b ≤ 1+b by linarith [z.b0]) k
  unfold post
  rw [le_div_iff₀ hp,div_le_one hp]
  unfold total
  constructor <;> linarith only [hv,hm,mul_le_mul_of_nonneg_right z.half hu]

theorem ready (k : ℕ) (hl : 0 ≤ l) (hw : w+l ≤ 1/100) :
    Ready (post b e k) b l :=
  ⟨(z.posterior k).1,(z.posterior k).2,z.b0,z.b1,hl,by linarith [z.w0]⟩

theorem empty (k : ℕ) (hl : 0 ≤ l) (hw : w+l ≤ 1/100) :
    Active b (w+l) (e * (report (post b e k) b l (1+b) 0 /
      report (post b e k) b l (1-b) 0)) :=
  z.product hl hw (z.ready k hl hw).empty_ratio.1 (z.ready k hl hw).empty_ratio.2

theorem nonempty (hl : 0 ≤ l) (hw : w+l ≤ 1/100) : Active b (w+l) e := by
  simpa only [mul_one] using z.product hl hw
    (show 1-7*b*l ≤ 1 by linarith only [mul_nonneg z.b0 hl]) le_rfl

theorem trusted (hl : 0 ≤ l) (hw : w+l ≤ 1/100) :
    Active b (w+l) (e * Real.exp (-(2*b*l))) := by
  have hn := mul_nonneg z.b0 hl
  exact z.product hl hw (le_trans (by linarith only [hn]) (Real.one_sub_le_exp_neg _))
    (Real.exp_le_one_iff.mpr (by linarith only [hn]))

theorem bias_exact (k : ℕ) :
    bias b e k = (e*(1+b)^k-(1-b)^k)/total b e k := by
  have hd := z.total_pos k
  unfold bias post
  field_simp
  unfold total
  ring

theorem correction (k : ℕ) :
    0 ≤ O b k / F b k - bias b e k ∧ O b k / F b k - bias b e k ≤ 7*b*w := by
  have he := z.total_pos k
  have hf := F_pos z.b0 z.b1 k
  have hl := pow_nonneg (sub_nonneg.mpr z.b1) k
  have hh := pow_nonneg (add_nonneg zero_le_one z.b0) k
  have hv := mul_nonneg hh hl
  have hx : O b k / F b k - bias b e k =
      ((1-e) * ((1+b)^k*(1-b)^k)) / (F b k * total b e k) := by
    rw [z.bias_exact k]
    field_simp
    unfold F total O
    ring
  have ht : (1+b)^k*(1-b)^k ≤ F b k * total b e k := by
    have ha := mul_le_mul_of_nonneg_right z.half hh
    have hb := mul_le_mul_of_nonneg_left ha (add_nonneg hh hl)
    unfold total F
    linarith only [hb,sq_nonneg ((1+b)^k-(1-b)^k),hv,sq_nonneg ((1-b)^k)]
  have hq := sub_nonneg.mpr z.e1
  rw [hx]
  exact ⟨div_nonneg (mul_nonneg hq hv) (mul_pos hf he).le,
    (div_le_iff₀ (mul_pos hf he)).mpr
      (mul_le_mul (show 1-e ≤ 7*b*w by linarith only [z.e0]) ht hv
        (mul_nonneg (mul_nonneg (by norm_num) z.b0) z.w0))⟩

theorem bias_bound (k : ℕ) :
    |bias b e k| ≤ b*(k+7*w) := by
  have ho : 0 ≤ O b k / F b k :=
    div_nonneg (O_nonneg z.b0 z.b1 _) (F_pos z.b0 z.b1 _).le
  have hu := (div_le_iff₀ (F_pos z.b0 z.b1 k)).mpr (O_le z.b0 z.b1 k)
  obtain ⟨h,h'⟩ := z.correction k
  rw [abs_le]
  constructor <;> linarith only [h,h',ho,hu,mul_nonneg z.b0 z.w0,
    mul_nonneg z.b0 (Nat.cast_nonneg (α:=ℝ) k)]

theorem after_hit (k : ℕ) : b/2 ≤ bias b e (k+1) := by
  have ho : b ≤ O b (k+1) / F b (k+1) := by
    rw [le_div_iff₀ (F_pos z.b0 z.b1 _), F_succ,O_succ]
    have hu := mul_nonneg (mul_nonneg (sub_nonneg.mpr z.b1) (add_nonneg zero_le_one z.b0))
      (O_nonneg z.b0 z.b1 k)
    linarith only [hu]
  linarith only [ho,(z.correction (k+1)).2,z.b0,mul_le_mul_of_nonneg_left z.w1 z.b0]

end Active
end Joint.Stage.Marks
#print axioms Joint.Stage.Marks.Active.bias_bound
#print axioms Joint.Stage.Marks.Active.after_hit
