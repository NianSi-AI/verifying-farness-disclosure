module

public import Joint.SwitchReal

@[expose] public section

/-!
# Budget certificates for a single mask

Only the choice of d remains. The dense-history option suppresses every
history term by the capped linear cost. The short-history option allows
the full exponential penalty for comparing a history with the mask.
-/
noncomputable section
namespace Joint.Switch
open Estimate Model

def mainPrice (x d N b : ℝ) := b^4*x^2*d/N^2
def lightPrice (y z N b : ℝ) := min (b^2*z) (b^4*z*y/N)
def maskPrice (w z d N b : ℝ) := b^4*z*w^2/N^2*Real.exp (w/d)

structure Certificate (a y z N d b : ℝ) : Prop where
  pop : Sparse a y z N d d b
  hx : (a+z)/N ≤ 1/8
  hb : 0 ≤ b
  hb' : b ≤ 1/2
  basic : mainPrice (a+z) d N b ≤ 1/10^14
  mode : (a+z ≤ y ∧ lightPrice y z N b ≤ 1/10^14) ∨
    (d ≤ a+z+y ∧ a+z+y ≤ N ∧ maskPrice (a+z+y) z d N b ≤ 1/10^14)

namespace Certificate
variable {a y z N d b : ℝ} (C : Certificate a y z N d b)
include C

theorem genuine :
    Charge (fun i => C.pop.pop.genuine i - C.pop.pop.model.hybrid i)
      C.pop.pop.model.hybrid ((1/10^5)/N) := by
  have hN := C.pop.hN
  rcases C.mode with h|h
  · apply (real_long C.pop C.hx C.hb C.hb' h.1).mono
    exact div_le_div_of_nonneg_right (by unfold lightPrice at h; linarith only [h.2]) hN.le
  · apply (real_mask C.pop h.2.1 h.1).mono
    exact div_le_div_of_nonneg_right (by unfold maskPrice at h; linarith only [h.2.2]) hN.le

theorem edge_price :
    min (b^4*z*(a+z)/N^2) (b^4*z*(a+z)*d/N^3*Real.exp (y/d)) ≤ (1/10^14)/N := by
  have hz := C.pop.hz
  have ha := C.pop.ha
  have hy := C.pop.hy
  have hN := C.pop.hN
  have hd := C.pop.hd
  rcases C.mode with h|h
  · refine (min_le_left _ _).trans ?_
    apply le_trans _ (div_le_div_of_nonneg_right h.2 hN.le)
    rw [lightPrice,← min_div_div_right hN.le]
    apply le_min
    · have h₁ : b^2 * ((a+z)/N) ≤ 1 :=
        (mul_le_of_le_one_left (by positivity)
          (show b^2 ≤ 1 by linarith only [small_b C.hb C.hb'])).trans
          (by linarith only [C.hx])
      calc
        _ = (b^2*z/N)*(b^2*((a+z)/N)) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) h₁
    · have h₂ := mul_le_mul_of_nonneg_left h.1 (show 0 ≤ b^4*z/N^2 by positivity)
      convert h₂ using 1 <;> ring
  · refine (min_le_right _ _).trans ?_
    apply le_trans _ (div_le_div_of_nonneg_right h.2.2 hN.le)
    calc
      _ ≤ b^4*z*(a+z+y)*(a+z+y)/N^3*Real.exp ((a+z+y)/d) := by
        have hx : a+z ≤ a+z+y := le_add_of_nonneg_right hy
        have ht : y ≤ a+z+y := le_add_of_nonneg_left (by positivity)
        have hw := h.1
        gcongr
      _ = _ := by unfold maskPrice; ring

end Certificate

namespace Certificate
variable {a y z d b : ℝ} {N : ℕ} (C : Certificate a y z N d b)
include C

theorem simulated_bound :
    Charge (fun w => simulated C.pop C.hb C.hb' w - C.pop.pop.model.hybrid w)
      C.pop.pop.model.hybrid ((1/10^5)/(N:ℝ)) := by
  apply (fake_cost C.pop C.hx C.hb C.hb').mono
  have hN := C.pop.hN
  have h := div_le_div_of_nonneg_right C.basic hN.le
  unfold mainPrice at h
  rw [show b^4*(a+z)^2*d/(N:ℝ)^2/(N:ℝ)=b^4*(a+z)^2*d/(N:ℝ)^3 by ring] at h
  calc
    _ ≤ 10000000 * ((1/10^14)/(N:ℝ)+(1/10^14)/(N:ℝ)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add h C.edge_price) (by norm_num)
    _ = (2/10^7)/(N:ℝ) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) hN.le

theorem indistinguishable {f : (Fin N → Cell) → ℝ} (hf : Test f) :
    accept (tensor C.pop.pop.genuine N) f -
      accept (tensor (simulated C.pop C.hb C.hb') N) f ≤ 2/100 := by
  have hJ := C.pop.pop.valid.hybrid_law
  have h₁ := tensor_test_bound C.pop.pop.genuine_law hJ C.genuine N hf
  have h₂ := tensor_test_bound (sim_law C.pop C.hb C.hb') hJ C.simulated_bound N hf
  rw [mul_div_cancel₀ _ C.pop.hN.ne'] at h₁ h₂
  have hr : Real.sqrt (1/10^5) ≤ 1/100 := by
    exact (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  linarith only [(le_abs_self _).trans h₁,(neg_le_abs _).trans h₂,hr]

end Certificate

theorem impossible {h m t N : ℕ} {ε d : ℝ}
    (C : Certificate (32*h) (32*m) (32*t) N d (2*ε)) (he : 0 < ε) :
    ¬ PairedBilateral 2 N h m t ε := by
  intro hp
  obtain ⟨s,hs,hu⟩ := alt_two C.pop he
  obtain ⟨f,hf,h⟩ := (prior C.pop C.hb C.hb').gap (C.pop.prior he)
    (rows_law C.pop C.hb C.hb') hs hu hp
  rw [C.pop.prior_real he] at h
  exact (not_lt.mpr (C.indistinguishable hf)) h

end Joint.Switch
#print axioms Joint.Switch.impossible
