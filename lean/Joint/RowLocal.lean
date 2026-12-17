module

public import Joint.RowFloor

@[expose] public section

/-!
# Local second moment of the surviving density

We keep a term linear in the first factorial moment only when the
initial observation cannot be routed to a mask. On active stages
both the drift and loss of normalization cost a quadratic amount.
-/
noncomputable section
namespace Joint.Stage.Rows.Line
open Online

variable {T : ℕ} {c b : ℝ} (D : Line T)

def width (c : ℝ) (i : Fin T) := ((i.val:ℝ)+1)*c

def offset (i : Fin T) : ℝ := if D.active i then 0 else 1

def expense (c b : ℝ) (i : Fin T) (k : ℕ) :=
  if D.early i then
    c*b^4 * (60*(width c i)^2 + (10*width c i+10*D.offset i)*k + 10*factorial k)
  else 10*c*b^4

def drift (c b : ℝ) (i : Fin T) (x : Trace T) :=
  2*(D.density c b i.val x-1)*D.density c b i.val x *
    accept (D.reference c b i x) (D.increment c b i x)

def square (c b : ℝ) (i : Fin T) (x : Trace T) :=
  accept (D.reference c b i x) (fun z => (D.increment c b i x z)^2)

theorem width_ge (hc : 0 ≤ c) (i : Fin T) : c ≤ width c i := by
  unfold width
  linarith only [mul_nonneg (Nat.cast_nonneg i.val) hc]

theorem offset_nn (i : Fin T) : 0 ≤ D.offset i := by unfold offset; split <;> norm_num

namespace Small
variable {D} (h : D.Small c b)
include h

omit h in
theorem variance_eq {i : Fin T} (ht : D.auth i = true) (x : Trace T) :
    D.square c b i x = stepVar c (D.excess c b i.val x) (D.target b i x) (D.selected i x) := by
  simp only [square,D.reference_target _ _ _ ht,increment,ite_eq_left ht,stepVar]

theorem mean_inc {i : Fin T} (ht : D.auth i = true) (x : Trace T) :
    accept (D.reference c b i x) (D.increment c b i x) =
      if D.selected i x then -(c*b^2) else 0 := by
  rw [D.reference_target _ _ i ht,increment,ite_eq_left ht,mean_change h.low (h.sign_half _ _)]
  by_cases hs : D.selected i x = true
  · have h₁ := (D.selected_iff i x).mp hs
    rw [D.excess_seen c b h₁.2.1 (by rw [h₁.2.2.2]; decide : seen i.val x ≠ 0)]
  · simp [hs]

theorem variance_uniform {i : Fin T} (ht : D.auth i = true) (x : Trace T) :
    D.square c b i x ≤ 5*c*b^4 := by
  have hh (z : ℝ) (hz : |z| ≤ b^2) : c*z^2 ≤ c*b^4 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg z) hz 2
    rw [sq_abs,←pow_mul] at hsq
    exact mul_le_mul_of_nonneg_left hsq h.hc.le
  rw [variance_eq ht]
  apply (step_variance h.hc.le (by linarith only [h.hc']) (h.sign_half _ _) _ _).trans
  linarith only [hh _ (h.excess_bound i.isLt.le x),hh _ (h.sign_bound i x)]

theorem variance_initial {i : Fin T} (ht : D.auth i = true) (he : D.early i = true)
    {x : Trace T} (hk : seen i.val x = 0) :
    D.square c b i x ≤ 27*c*b^4*(width c i)^2 := by
  have hsig : D.target b i x = 0 := by
    simp [target,he,hk,(post_initial h.weak i.isLt.le x).1 hk]
  have hc := h.hc
  obtain ⟨hl,hu⟩ := h.initial_excess i he hk
  have hz : |D.excess c b i.val x| ≤ 3*b^2*width c i := by
    rw [abs_of_nonpos hu]
    unfold width
    linarith only [hl,mul_nonneg (sq_nonneg b) hc.le]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at hsq
  rw [variance_eq ht]
  apply (step_variance hc.le (by linarith only [h.hc']) (h.sign_half _ _) _ _).trans
  rw [hsig]
  linarith only [mul_le_mul_of_nonneg_left hsq hc.le]

theorem variance_selected {i : Fin T} {x : Trace T} (hs : D.selected i x = true) :
    D.square c b i x ≤ 2*c^2*b^4 := by
  obtain ⟨ht,he,_,hk⟩ := (D.selected_iff i x).mp hs
  rw [variance_eq ht,hs,D.excess_seen _ _ he (by omega : seen i.val x ≠ 0)]
  apply (selected_variance (by linarith only [h.hc']) _ _).trans_eq
  ring

theorem drift_zero {i : Fin T} (ht : D.auth i = true) {x : Trace T}
    (hs : D.selected i x ≠ true) : D.drift c b i x = 0 := by
  rw [drift,h.mean_inc ht,ite_eq_right hs,mul_zero]

theorem drift_selected {i : Fin T} {x : Trace T} (hs : D.selected i x = true) :
    D.drift c b i x ≤ 6*c*b^4*width c i := by
  obtain ⟨ht,he,_,hk⟩ := (D.selected_iff i x).mp hs
  have hf := (h.density_floor i.isLt.le (fun j hj => D.initial j i hj he) x).2 hk
  have hc := h.hc
  have he' : 1 - D.density c b i.val x ≤ 3*b^2*width c i := by
    unfold width
    linarith only [hf,mul_nonneg (sq_nonneg b) hc.le]
  have hm := sub_nonneg.mpr he'
  rw [drift,h.mean_inc ht,ite_eq_left hs]
  linarith only [mul_nonneg (mul_nonneg hc.le (sq_nonneg b)) hm,
    mul_nonneg (mul_nonneg hc.le (sq_nonneg b)) (sq_nonneg (1-D.density c b i.val x))]

theorem local_expense {i : Fin T} (ht : D.auth i = true) (x : Trace T) :
    D.drift c b i x + 2*D.square c b i x ≤ D.expense c b i (seen i.val x) := by
  have hc := h.hc
  have hw := width_ge hc.le i
  have hp : 0 ≤ c*b^4 := by positivity
  have hp' : 0 ≤ width c i := hc.le.trans hw
  have hp₁ := mul_nonneg hp (sq_nonneg (width c i))
  have hp₂ := mul_nonneg hp hp'
  have h₀ := h.variance_uniform ht x
  unfold expense
  by_cases hs : D.selected i x = true
  · obtain ⟨_,he,ha,hk⟩ := (D.selected_iff i x).mp hs
    simp only [ite_eq_left he,hk,offset,ite_eq_left ha,factorial,Nat.cast_one]
    linarith only [h.variance_selected hs,h.drift_selected hs,hp₁,
      mul_le_mul_of_nonneg_left hw hp]
  rw [h.drift_zero ht hs,zero_add]
  by_cases he : D.early i = true
  · rw [ite_eq_left he]
    by_cases hk : seen i.val x = 0
    · simp only [hk,factorial,Nat.cast_zero]
      linarith only [h.variance_initial ht he hk,hp₁]
    by_cases ho : seen i.val x = 1
    · have hna : D.active i ≠ true := fun ha =>
        hs ((D.selected_iff _ _).mpr ⟨ht,he,ha,ho⟩)
      simp only [ho,factorial,Nat.cast_one,offset,ite_eq_right hna]
      linarith only [h₀,hp₁,hp₂]
    have hk' : 2 ≤ (seen i.val x:ℝ) := by
      exact_mod_cast (show 2 ≤ seen i.val x by omega)
    have hh : 1 ≤ factorial (seen i.val x) := by unfold factorial; nlinarith only [hk']
    have hd : 0 ≤ (10*width c i+10*D.offset i)*(seen i.val x:ℝ) := by
      have hnn := D.offset_nn i
      positivity
    linarith only [h₀,hp₁,mul_nonneg hp hd,mul_le_mul_of_nonneg_left hh hp]
  · rw [ite_eq_right he]
    linarith only [h₀]

end Small
end Joint.Stage.Rows.Line
#print axioms Joint.Stage.Rows.Line.Small.local_expense
