module

public import Joint.MarkOdds

@[expose] public section

/-!
# Bayes' rule, including complete depletion of the smaller rate

The equalities are not conditional on the probability of the observed
count being positive. A common mark likelihood or survival coin multiplies
both sides, so these Bayes identities still hold on the surviving law.
-/

noncomputable section
namespace Joint.Stage.Marks

def avg (p hi lo : ℝ) := p*hi + (1-p)*lo

def historyRatio (p b l : ℝ) : ℕ → ℝ
  | 0 => report p b l (1+b) 0 / report p b l (1-b) 0
  | (_+1) => 1

def trustMoment (p b l : ℝ) (j : ℕ) :=
  avg p (Real.exp (-(b*l)) * (1+b)^j) (Real.exp (b*l) * (1-b)^j)

theorem poi_factor (l t : ℝ) (j : ℕ) :
    poi (l*(1+t)) j = poi l j * (Real.exp (-(t*l)) * (1+t)^j) := by
  rw [poi,poi,mul_pow,show -(l*(1+t)) = -l + -(t*l) by ring,Real.exp_add]
  ring

theorem poi_factor_low (b l : ℝ) (j : ℕ) :
    poi (l*(1-b)) j = poi l j * (Real.exp (b*l) * (1-b)^j) := by
  simpa only [sub_eq_add_neg,neg_mul,neg_neg] using poi_factor l (-b) j

theorem trust_prob (p b l : ℝ) (j : ℕ) :
    avg p (poi (l*(1+b)) j) (poi (l*(1-b)) j) = poi l j * trustMoment p b l j := by
  rw [poi_factor,poi_factor_low]
  unfold trustMoment avg
  ring

namespace Active
variable {b w e l : ℝ} (z : Active b w e)
include z

theorem bayes {w' δ : ℝ} (z' : Active b w' (e*δ)) (k j : ℕ) (c : ℝ) :
    post b e k * (c * δ * (1+b)^j) = post b (e*δ) (k+j) *
      avg (post b e k) (c * δ * (1+b)^j) (c * (1-b)^j) := by
  have hh := z.total_pos k
  have ht := z'.total_pos (k+j)
  unfold avg post
  field_simp
  unfold total
  rw [pow_add,pow_add]
  ring

theorem history (hl : 0 ≤ l) (hw : w+l ≤ 1/100) (k j : ℕ) :
    Active b (w+l) (e*historyRatio (post b e k) b l j) ∧
    post b e k * report (post b e k) b l (1+b) j =
      post b (e*historyRatio (post b e k) b l j) (k+j)*poi l j := by
  have z₀ := z.ready k hl hw
  rw [← z₀.exact_count j]
  change _ ∧ _ = _ * avg _ _ _
  cases j with
  | zero =>
    have ha := z.empty k hl hw
    refine ⟨ha,?_⟩
    have hh := z.bayes ha k 0 (report (post b e k) b l (1-b) 0)
    have hp : 0 < report (post b e k) b l (1-b) 0 := by
      rw [report]
      linarith only [z₀.l1,(z₀.alloc_sum (sub_nonneg.mpr z.b1) (by linarith [z.b0])).2]
    simpa only [historyRatio,pow_zero,mul_one,mul_div_cancel₀ _ hp.ne'] using hh
  | succ j =>
    have ha : Active b (w+l) (e*1) := by rw [mul_one]; exact z.nonempty hl hw
    refine ⟨ha,?_⟩
    have hh := z.bayes ha k (j+1) (poi l (j+1) / moment (post b e k) b (j+1))
    simpa only [historyRatio,report,allocated,mul_one,div_mul_eq_mul_div,
      mul_div_assoc] using hh

theorem trusted_update (hl : 0 ≤ l) (hw : w+l ≤ 1/100) (k j : ℕ) :
    post b e k * poi (l*(1+b)) j =
      post b (e*Real.exp (-(2*b*l))) (k+j) *
        avg (post b e k) (poi (l*(1+b)) j) (poi (l*(1-b)) j) := by
  have hh := z.bayes (z.trusted hl hw) k j (poi l j * Real.exp (b*l))
  rw [mul_assoc (poi l j),←Real.exp_add,show b*l + -(2*b*l) = -(b*l) by ring,
      mul_assoc (poi l j),mul_assoc (poi l j)] at hh
  rw [poi_factor,poi_factor_low]
  exact hh

end Active
end Joint.Stage.Marks
#print axioms Joint.Stage.Marks.Active.history
#print axioms Joint.Stage.Marks.Active.trusted_update
