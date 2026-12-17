module

public import Joint.MarkLocal

@[expose] public section

/-!
# A causal, deterministic state recursion for a marked path

A block contains its public or private status, relative Poisson exposure
and observed signed mark coefficients. Probabilities use densities
relative to the same unbiased mark law at fixed counts. A private
block contributes a genuine conditional mark factor, a trusted block
a survival coin and the unchanged true count probability.
-/

noncomputable section
namespace Joint.Stage.Marks

structure Arrival where
  trusted : Bool
  exposure : ℝ
  marks : List ℝ

variable {b w e : ℝ} {x : List ℝ} {d : Arrival}

def Arrival.good (d : Arrival) (b : ℝ) := 0 ≤ d.exposure ∧ Allowed b d.marks

def Arrival.delta (d : Arrival) (b e : ℝ) (x : List ℝ) :=
  if d.trusted then Real.exp (-(2*b*d.exposure))
  else historyRatio (post b e x.length) b d.exposure d.marks.length

def Arrival.count (d : Arrival) (b e : ℝ) (x : List ℝ) (r : ℝ) :=
  if d.trusted then poi (d.exposure*r) d.marks.length
  else report (post b e x.length) b d.exposure r d.marks.length

def predictive (x y : List ℝ) : ℝ :=
  if even x = 0 then 1 else even (x++y) / even x

def Arrival.pay (d : Arrival) (b : ℝ) (x : List ℝ) :=
  if d.trusted then 1-change b x d.marks else predictive x d.marks

def Arrival.loss (d : Arrival) (b e : ℝ) (x : List ℝ) :=
  if d.trusted then factor b e d.exposure x.length d.marks.length else 1

def Arrival.price (d : Arrival) (b e : ℝ) (x : List ℝ) (r : ℝ) :=
  d.count b e x r * d.pay b x

theorem predictive_id {y : List ℝ} (h : 0 ≤ b) (h' : b ≤ 1)
    (hx : Allowed b x) (hy : Allowed b y) :
    even x * predictive x y = even (x++y) := by
  rw [predictive]
  split
  next he =>
    have hu := joint_envelope h h' hx hy
    rw [he,zero_mul] at hu
    have hz : even (x++y) ≤ 0 :=
      le_of_mul_le_mul_right (by rw [zero_mul]; exact hu) (F_pos h h' x.length)
    rw [he,zero_mul]
    exact le_antisymm (even_nonneg h' (append_allowed hx hy)) hz
  next he => exact mul_div_cancel₀ _ he

namespace Active
variable (z : Active b w e)
include z

theorem next (hd : d.good b) (hw : w+d.exposure ≤ 1/100) (x : List ℝ) :
    Active b (w+d.exposure) (e * d.delta b e x) := by
  rw [Arrival.delta]
  split
  · exact z.trusted hd.1 hw
  · exact (z.history hd.1 hw x.length d.marks.length).1

theorem bayes_price (hd : d.good b) (hw : w+d.exposure ≤ 1/100) (x : List ℝ) :
    post b e x.length * d.price b e x (1+b) =
      post b (e * d.delta b e x) (x ++ d.marks).length *
        avg (post b e x.length) (d.price b e x (1+b)) (d.price b e x (1-b)) := by
  unfold Arrival.price Arrival.count Arrival.delta
  rw [List.length_append]
  by_cases ht : d.trusted = true
  · simp only [ite_eq_left ht]
    unfold avg
    have hu := z.trusted_update hd.1 hw x.length d.marks.length
    unfold avg at hu
    linear_combination d.pay b x * hu
  · simp only [ite_eq_right ht]
    have hu := (z.history hd.1 hw x.length d.marks.length).2
    rw [←(z.ready x.length hd.1 hw).exact_count d.marks.length] at hu
    unfold avg
    linear_combination d.pay b x * hu

theorem price_exact (hd : d.good b) (hw : w+d.exposure ≤ 1/100) (hx : Allowed b x) :
    even x * avg (post b e x.length) (d.price b e x (1+b)) (d.price b e x (1-b)) =
      even (x ++ d.marks) * poi d.exposure d.marks.length * d.loss b e x := by
  unfold Arrival.price Arrival.count Arrival.pay Arrival.loss
  by_cases ht : d.trusted = true
  · simp only [ite_eq_left ht]
    have hu := z.transition hx hd.2 d.exposure
    unfold avg at hu ⊢
    linear_combination hu
  · simp only [ite_eq_right ht,mul_one]
    have hu := (z.ready x.length hd.1 hw).exact_count d.marks.length
    rw [←hu]
    unfold avg
    linear_combination (post b e x.length * report (post b e x.length) b d.exposure (1+b)
      d.marks.length + (1-post b e x.length) *
      report (post b e x.length) b d.exposure (1-b) d.marks.length)
      * predictive_id z.b0 z.b1 hx hd.2

theorem loss_range (hd : d.good b) (x : List ℝ) :
    0 ≤ d.loss b e x ∧ d.loss b e x ≤ Real.exp d.exposure := by
  unfold Arrival.loss
  split
  · exact z.factor_range hd.1 _ _
  · exact ⟨zero_le_one,Real.one_le_exp_iff.mpr hd.1⟩

end Active
end Joint.Stage.Marks
#print axioms Joint.Stage.Marks.Active.price_exact
#print axioms Joint.Stage.Marks.Active.bayes_price
