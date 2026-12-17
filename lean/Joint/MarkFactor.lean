module

public import Joint.MarkUpdate
public import Joint.Analytic

@[expose] public section

/-!
# Factorization on a surviving trusted transition

The input history and the new block are arbitrary lists of observed
signed mark coefficients. The factorization does not divide by the
joint likelihood of that list. The case where that likelihood vanishes
is thus part of the identity.
-/

noncomputable section
namespace Joint.Stage.Marks

def tilt (a x : ℝ) := Real.cosh x - a * Real.sinh x

def weight (b e : ℝ) (k j : ℕ) :=
  ((F b j + bias b e k * O b j) * F b k) / F b (k+j)

def factor (b e l : ℝ) (k j : ℕ) :=
  weight b e k j * tilt (bias b e (k+j)) (b*l)

theorem avg_tilt (p x : ℝ) :
    tilt (2*p - 1) x = avg p (Real.exp (-x)) (Real.exp x) := by
  rw [tilt,Real.cosh_eq,Real.sinh_eq]
  unfold avg
  ring

@[simp] theorem weight_zero {b : ℝ} (h : 0 ≤ b) (h' : b ≤ 1) (e : ℝ) (k : ℕ) :
    weight b e k 0 = 1 := by
  simp [weight,div_self (F_pos h h' k).ne']

namespace Active
variable {b w e l : ℝ} (z : Active b w e)
include z

theorem moment_power (k j : ℕ) :
    F b j + bias b e k * O b j = total b e (k+j) / total b e k := by
  have hd := z.total_pos k
  rw [z.bias_exact k]
  field_simp
  unfold total F O
  rw [pow_add,pow_add]
  ring

theorem weight_pos (k j : ℕ) : 0 < weight b e k j := by
  unfold weight
  rw [z.moment_power k j]
  exact div_pos (mul_pos (div_pos (z.total_pos _) (z.total_pos _)) (F_pos z.b0 z.b1 _))
    (F_pos z.b0 z.b1 _)

theorem weight_bounds (k j : ℕ) :
    0 ≤ 1-weight b e k j ∧ 1-weight b e k j ≤ 7*b^2*w*j := by
  have hk := F_pos z.b0 z.b1 k
  have hj := F_pos z.b0 z.b1 j
  have hd := F_pos z.b0 z.b1 (k+j)
  have hq := mul_nonneg (O_nonneg z.b0 z.b1 j) hk.le
  have hgap : 1-weight b e k j =
      (O b k / F b k - bias b e k) * (O b j * F b k) / F b (k+j) := by
    unfold weight
    field_simp
    rw [F_add]
    ring
  rw [hgap]
  obtain ⟨ha,ha'⟩ := z.correction k
  refine ⟨div_nonneg (mul_nonneg ha hq) hd.le, (div_le_iff₀ hd).mpr ?_⟩
  have hm := mul_le_mul ha' (mul_le_mul_of_nonneg_right (O_le z.b0 z.b1 j) hk.le)
    hq (ha.trans ha')
  have hn := mul_nonneg (show 0 ≤ 7*b^2*w*j from
    mul_nonneg (mul_nonneg (by positivity) z.w0) (by positivity))
    (mul_nonneg (O_nonneg z.b0 z.b1 k) (O_nonneg z.b0 z.b1 j))
  rw [F_add]
  linarith only [hm,hn]

theorem factor_exact (l : ℝ) (k j : ℕ) :
    factor b e l k j =
      trustMoment (post b e k) b l j * F b k / F b (k+j) := by
  have hk := z.total_pos k
  have hj := z.total_pos (k+j)
  have hd := F_pos z.b0 z.b1 (k+j)
  rw [factor,weight,z.moment_power,bias,avg_tilt]
  unfold trustMoment avg post
  field_simp
  unfold total
  rw [pow_add,pow_add]
  ring

theorem transition {x y : List ℝ} (hx : Allowed b x) (hy : Allowed b y) (l : ℝ) :
    even x *
      avg (post b e x.length) (poi (l*(1+b)) y.length) (poi (l*(1-b)) y.length) *
        (1-change b x y) =
      even (x ++ y) * poi l y.length * factor b e l x.length y.length := by
  rw [trust_prob,z.factor_exact]
  have hd := F_pos z.b0 z.b1 (x.length+y.length)
  field_simp
  linear_combination poi l y.length *
    trustMoment (post b e x.length) b l y.length * survival z.b0 z.b1 hx hy

end Active
end Joint.Stage.Marks
#print axioms Joint.Stage.Marks.Active.transition
#print axioms Joint.Stage.Marks.Active.weight_bounds
