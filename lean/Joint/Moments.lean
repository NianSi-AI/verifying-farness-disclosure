module

public import Joint.Sign
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
Inner products of sign mixtures. A fixed-sign array is closed under an
independent product conditional on the same sign. Replacing the last
factor by its fair law cancels the entire linear term after sign averaging.
-/
noncomputable section
namespace Joint
variable {X Y Z : Type*}

/-- Absolute continuity in counting coordinates. -/
def Supported (p r : X → ℝ) : Prop := ∀ i, r i = 0 → p i = 0

/-- The logarithm of the cross integral is a convenient additive parameter. -/
def Cross (p q r : X → ℝ) (a : ℝ) : Prop :=
  HasSum (fun i => p i * q i / r i) (Real.exp a)

section CrossProperties
variable {p q r : X → ℝ} {s t v : Y → ℝ} {a b : ℝ}

theorem Supported.outer (h : Supported p r) (k : Supported s v) :
    Supported (Joint.outer p s) (Joint.outer r v) := by
  rintro ⟨i,j⟩ hs
  rcases mul_eq_zero.mp hs with h'|h'
  · exact mul_eq_zero_of_left (h i h') _
  · exact mul_eq_zero_of_right _ (k j h')

theorem Supported.avg (hp : Supported p r) (hq : Supported q r) :
    Supported (Joint.avg p q) r := by
  intro i hi
  simp [Joint.avg,hp _ hi,hq _ hi]

theorem Cross.symm (h : Cross p q r a) : Cross q p r a :=
  HasSum.congr_fun h (fun i => by rw [mul_comm])

theorem Cross.outer (h : Cross p q r a) (k : Cross s t v b) :
    Cross (Joint.outer p s) (Joint.outer q t) (Joint.outer r v) (a+b) := by
  unfold Cross at *
  have hm := (h.summable.norm.mul_norm k.summable.norm).of_norm
  rw [Real.exp_add]
  apply (h.mul k hm).congr_fun
  intro i
  unfold Joint.outer
  rw [mul_mul_mul_comm, mul_div_mul_comm]

theorem Cross.charge (h : Cross p p r a) (hr : Law r) (hs : Supported p r) :
    Charge p r (Real.exp a) := by
  apply Charge.of_ratio hr.1 hs
  simpa only [sq] using! h

theorem Cross.chi (h : Cross p p r a) (hp : Law p) (hr : Law r) (hs : Supported p r) :
    Charge (fun i => p i - r i) r (Real.exp a - 1) := by
  apply Charge.of_ratio hr.1
  · intro i hi
    simp [hs _ hi,hi]
  unfold Cross at h
  have he := (h.sub (hp.2.mul_left 2)).add hr.2
  rw [show Real.exp a - 2*1 + 1 = Real.exp a - 1 by ring] at he
  apply he.congr_fun
  intro i
  by_cases hz : r i = 0
  · simp [hz,hs i hz]
  · field_simp
    ring

end CrossProperties

/-- Data for a fair hidden sign. The fair component has no signal. -/
structure Signal (X : Type*) where
  pos : X → ℝ
  neg : X → ℝ
  fair : X → ℝ
  hp : Law pos
  hn : Law neg
  hf : Law fair

namespace Signal

def mix (A : Signal X) : X → ℝ := avg A.pos A.neg

theorem mix_law (A : Signal X) : Law A.mix := law_avg A.hp A.hn

def join (A : Signal X) (B : Signal Y) : Signal (X × Y) where
  pos := outer A.pos B.pos
  neg := outer A.neg B.neg
  fair := outer A.fair B.fair
  hp := A.hp.outer B.hp
  hn := A.hn.outer B.hn
  hf := A.hf.outer B.hf

/-- The reference law can have a different mass from the fair component.
The baseline log moment is a, the tilt increment b. -/
structure Moments (A : Signal X) (r : X → ℝ) (a b : ℝ) : Prop where
  law : Law r
  sp : Supported A.pos r
  sn : Supported A.neg r
  sf : Supported A.fair r
  pp : Cross A.pos A.pos r (a+b)
  nn : Cross A.neg A.neg r (a+b)
  pn : Cross A.pos A.neg r (a-b)
  pf : Cross A.pos A.fair r a
  nf : Cross A.neg A.fair r a
  ff : Cross A.fair A.fair r a

variable {A : Signal X} {B : Signal Y} {r : X → ℝ} {s : Y → ℝ} {a b c d : ℝ}

theorem Moments.join (h : A.Moments r a b) (k : B.Moments s c d) :
    (A.join B).Moments (outer r s) (a+c) (b+d) := by
  refine ⟨h.law.outer k.law,h.sp.outer k.sp,h.sn.outer k.sn,h.sf.outer k.sf,?_,?_,?_,
    h.pf.outer k.pf,h.nf.outer k.nf,h.ff.outer k.ff⟩
  · rw [show a+c+(b+d)=a+b+(c+d) by ring]
    exact h.pp.outer k.pp
  · rw [show a+c+(b+d)=a+b+(c+d) by ring]
    exact h.nn.outer k.nn
  · rw [show a+c-(b+d)=a-b+(c-d) by ring]
    exact h.pn.outer k.pn

theorem Moments.mix_sq (h : A.Moments r a b) :
    HasSum (fun i => (A.mix i)^2 / r i) (Real.exp a * Real.cosh b) := by
  have h₁ := h.pp
  have h₂ := h.nn
  have h₃ := h.pn
  unfold Cross at h₁ h₂ h₃
  have hx := ((h₁.add h₂).add (h₃.mul_left 2)).div_const 4
  rw [show (Real.exp (a+b) + Real.exp (a+b) + 2*Real.exp (a-b))/4 =
      Real.exp a * Real.cosh b by rw [Real.cosh_eq,Real.exp_add,sub_eq_add_neg,Real.exp_add];ring] at hx
  apply hx.congr_fun
  intro i
  unfold mix avg
  ring

theorem Moments.mix_fair (h : A.Moments r a b) :
    HasSum (fun i => A.mix i * A.fair i / r i) (Real.exp a) := by
  have h₁ := h.pf
  have h₂ := h.nf
  unfold Cross at h₁ h₂
  have hx := (h₁.add h₂).div_const 2
  rw [show (Real.exp a + Real.exp a)/2 = Real.exp a by ring] at hx
  apply hx.congr_fun
  intro i
  unfold mix avg
  ring

theorem Moments.archive (h : A.Moments r a b) :
    Charge (fun i => A.mix i - A.fair i) r (Real.exp a * (Real.cosh b-1)) := by
  apply Charge.of_ratio h.law.1
  · intro i hi
    exact sub_eq_zero.mpr (((h.sp.avg h.sn) i hi).trans (h.sf i hi).symm)
  have hf := h.ff
  unfold Cross at hf
  have hx := (h.mix_sq.sub (h.mix_fair.mul_left 2)).add hf
  rw [show Real.exp a * Real.cosh b - 2 * Real.exp a + Real.exp a =
    Real.exp a * (Real.cosh b - 1) by ring] at hx
  apply hx.congr_fun
  intro i
  ring


set_option maxHeartbeats 650000 in
/-- The two experiments share a sign in the first block. Only one
continues using it in the last block. -/
theorem Moments.blind (h : A.Moments r a b) (k : B.Moments s c d) :
    Charge (fun i => (A.join B).mix i - outer A.mix B.fair i)
      (outer r s) (Real.exp (a+c)*(Real.cosh (b+d) - Real.cosh b)) := by
  have ha := h.join k
  have hac := (h.sp.avg h.sn).outer k.sf
  apply Charge.of_ratio ha.law.1
  · intro i hi
    exact sub_eq_zero.mpr (((ha.sp.avg ha.sn) i hi).trans (hac i hi).symm)
  have hc₁ := h.pp.outer k.pf
  have hc₂ := h.pn.outer k.pf
  have hc₃ := h.pn.symm.outer k.nf
  have hc₄ := h.nn.outer k.nf
  have hpf : HasSum (fun i => (A.join B).mix i * outer A.mix B.fair i / outer r s i)
      (Real.exp (a+c)*Real.cosh b) := by
    unfold Cross at hc₁ hc₂ hc₃ hc₄
    have ht := (((hc₁.add hc₂).add hc₃).add hc₄).div_const 4
    rw [show (Real.exp (a+b+c)+Real.exp (a-b+c)+Real.exp (a-b+c)+Real.exp (a+b+c))/4 =
        Real.exp (a+c)*Real.cosh b by
      rw [show a+b+c=a+c+b by ring,show a-b+c=a+c+(-b) by ring,
        Real.cosh_eq,Real.exp_add (a+c),Real.exp_add (a+c)];ring] at ht
    apply ht.congr_fun
    intro i
    have he : (A.join B).mix = avg (outer A.pos B.pos) (outer A.neg B.neg) := rfl
    have hm : outer A.mix B.fair = avg (outer A.pos B.fair) (outer A.neg B.fair) := by
      funext j
      simp only [mix,avg,outer]
      ring
    rw [he, hm]
    unfold avg
    ring
  have hff : HasSum (fun i => (outer A.mix B.fair i)^2 / outer r s i)
      (Real.exp (a+c)*Real.cosh b) := by
    have hf := k.ff
    unfold Cross at hf
    have ht := h.mix_sq.mul hf (h.mix_sq.summable.mul_of_nonneg hf.summable
      (fun i => div_nonneg (sq_nonneg _) (h.law.1 i))
      (fun i => div_nonneg (mul_nonneg (B.hf.1 i) (B.hf.1 i)) (k.law.1 i)))
    rw [Real.exp_add, mul_right_comm (Real.exp a) (Real.exp c)]
    apply ht.congr_fun
    intro i
    unfold outer
    rw [mul_pow,mul_div_mul_comm,sq (B.fair i.2)]
  have ht := (ha.mix_sq.sub (hpf.mul_left 2)).add hff
  rw [show Real.exp (a+c)*Real.cosh (b+d) - 2*(Real.exp (a+c)*Real.cosh b) +
    Real.exp (a+c)*Real.cosh b = Real.exp (a+c)*(Real.cosh (b+d)-Real.cosh b) by ring] at ht
  apply ht.congr_fun
  intro i
  ring

end Signal
end Joint

#print axioms Joint.Signal.Moments.archive
#print axioms Joint.Signal.Moments.blind
