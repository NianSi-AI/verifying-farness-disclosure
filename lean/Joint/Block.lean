module

public import Joint.Poisson
public import Joint.Moments
public import Joint.Analytic

@[expose] public section

/-!
Sign mixtures instantiated by genuine count distributions, including
observations at zero intensity. The second block is sampled from the
posterior of the first. This code also treats long second blocks without
an exponential-in-length loss.
-/
noncomputable section
namespace Joint

/-- Total effort t, unnormalized pair mass u and absolute tilt below one. -/
def coins {t u b : ℝ} (ht : 0 ≤ t) (hu : 0 < u) (hb : |b| < 1) : Signal Counts where
  pos := pair t u b
  neg := pair t u (-b)
  fair := pair t u 0
  hp := pair_law ht hu hb
  hn := pair_law ht hu (by rwa [abs_neg])
  hf := pair_law ht hu (by norm_num)

theorem coins_moments {t u b j : ℝ} (ht : 0 ≤ t) (hu : 0 < u)
    (hb : |b| < 1) (hj : 0 < j) :
    (coins ht hu hb).Moments (pair t j 0)
      (t * (u-j)^2/j) (t*u^2*b^2/j) := by
  have hn : |-b| < 1 := by rwa [abs_neg]
  have hz : |(0:ℝ)| < 1 := by norm_num
  refine ⟨pair_law ht hj hz, pair_abs_continuous ht hu hj hb,
    pair_abs_continuous ht hu hj hn,pair_abs_continuous ht hu hj hz, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show t*(u-j)^2/j+t*u^2*b^2/j = t*((u-j)*(u-j)+u*u*b*b)/j by ring]
    exact pair_cross ht hu hu hj hb hb
  · rw [show t*(u-j)^2/j+t*u^2*b^2/j = t*((u-j)*(u-j)+u*u*(-b)*(-b))/j by ring]
    exact pair_cross ht hu hu hj hn hn
  · rw [show t*(u-j)^2/j-t*u^2*b^2/j = t*((u-j)*(u-j)+u*u*b*(-b))/j by ring]
    exact pair_cross ht hu hu hj hb hn
  · rw [show t*(u-j)^2/j = t*((u-j)*(u-j)+u*u*b*0)/j by ring]
    exact pair_cross ht hu hu hj hb hz
  · rw [show t*(u-j)^2/j = t*((u-j)*(u-j)+u*u*(-b)*0)/j by ring]
    exact pair_cross ht hu hu hj hn hz
  · rw [show t*(u-j)^2/j = t*((u-j)*(u-j)+u*u*0*0)/j by ring]
    exact pair_cross ht hu hu hj hz hz

theorem coins_same {t u b : ℝ} (ht : 0 ≤ t) (hu : 0 < u) (hb : |b| < 1) :
    (coins ht hu hb).Moments (coins ht hu hb).fair 0 (t*u*b^2) := by
  have h := coins_moments ht hu hb hu
  rw [show t*(u-u)^2/u = 0 by simp, show t*u^2*b^2/u = t*u*b^2 by field_simp] at h
  exact h

variable {X Y Z : Type*} {p q r : X → ℝ} {c d : ℝ}

theorem Charge.convex (hp : Charge p r c) (hq : Charge q r c)
    (ha : 0 ≤ d) (hb : d ≤ 1) :
    Charge (fun i => d*p i+(1-d)*q i) r c := by
  obtain ⟨s,ns,ss,ms,hs⟩ := hp
  obtain ⟨t,nt,st,mt,ht⟩ := hq
  have hd := sub_nonneg.mpr hb
  have hs' := (ss.hasSum.mul_left d).add (st.hasSum.mul_left (1-d))
  refine ⟨_,fun i => add_nonneg (mul_nonneg ha (ns i)) (mul_nonneg hd (nt i)),
    hs'.summable, hs'.tsum_eq.le.trans ?_, fun i => ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left ms ha,mul_le_mul_of_nonneg_left mt hd]
  · nlinarith only [mul_le_mul_of_nonneg_left (hs i) ha, mul_le_mul_of_nonneg_left (ht i) hd,
      mul_nonneg (mul_nonneg ha hd) (sq_nonneg (p i - q i))]

theorem Charge.reindex {f : X → ℝ} (hp : Charge p f c) (e : Y ≃ X) :
    Charge (fun i => p (e i)) (fun i => f (e i)) c := by
  obtain ⟨s,ns,ss,ms,hs⟩ := hp
  exact ⟨_,fun i => ns (e i),e.summable_iff.mpr ss,(e.tsum_eq s).le.trans ms,fun i => hs (e i)⟩

namespace Signal
variable (A : Signal X) (B : Signal Y) (D : Signal Z)

def weight (i : X) : ℝ := A.pos i / (A.pos i + A.neg i)

theorem weight_bounds (i : X) : 0 ≤ A.weight i ∧ A.weight i ≤ 1 := by
  have hp := A.hp.1 i
  have hn := A.hn.1 i
  have h := add_nonneg hp hn
  refine ⟨div_nonneg hp h,?_⟩
  rcases h.eq_or_lt with h|h
  · simp [weight,← h]
  · exact (div_le_one h).mpr (le_add_of_nonneg_right hn)

def report (i : X) (j : Y) : ℝ := A.weight i * B.pos j + (1-A.weight i) * B.neg j

theorem report_law (i : X) : Law (A.report B i) :=
  B.hp.mix B.hn (A.weight_bounds i).1 (sub_nonneg.mpr (A.weight_bounds i).2) (by ring)

theorem report_eq (i : X) (j : Y) :
    A.mix i * A.report B i j = (A.join B).mix (i,j) := by
  have hm : A.mix i * A.weight i = A.pos i / 2 := by
    unfold weight mix avg
    by_cases h : A.pos i + A.neg i = 0
    · have hn := A.hn.1 i
      have hp := A.hp.1 i
      have hz : A.pos i = 0 := by linarith
      simp [hz]
    · field_simp
  change _ = (A.pos i * B.pos j+A.neg i * B.neg j)/2
  unfold report
  have hx : A.mix i = (A.pos i + A.neg i)/2 := rfl
  linear_combination (B.pos j - B.neg j) * hm + B.neg j * hx

theorem report_charge {s : Y → ℝ} {a b : ℝ}
    (k : B.Moments s a b) (i : X) : Charge (A.report B i) s (Real.exp (a+b)) :=
  (k.pp.charge k.law k.sp).convex (k.nn.charge k.law k.sn)
    (A.weight_bounds i).1 (A.weight_bounds i).2

def genuine (x : X × Y × Z) : ℝ := (A.join (B.join D)).mix x

def hybrid (x : X × Y × Z) : ℝ := A.mix x.1 * outer (A.report B x.1) D.fair x.2

theorem genuine_law : Law (A.genuine B D) := (A.join (B.join D)).mix_law

theorem hybrid_law : Law (A.hybrid B D) :=
  A.mix_law.cond (s := fun i => outer (A.report B i) D.fair)
    (fun i => (A.report_law B i).outer D.hf)

theorem hybrid_eq (x : X × Y × Z) :
    A.hybrid B D x = (A.join B).mix (x.1,x.2.1) * D.fair x.2.2 := by
  unfold hybrid outer
  rw [← mul_assoc,A.report_eq]

theorem blind_middle {s : Y → ℝ} {v : Z → ℝ} {a b f g : ℝ}
    (h : A.Moments r a b) (k : B.Moments s c d) (l : D.Moments v f g) :
    Charge (fun x => A.genuine B D x - A.hybrid B D x) (outer r (outer s v))
      (Real.exp (a+c+f)*(Real.cosh (b+d+g)-Real.cosh (b+d))) := by
  have hx := ((h.join k).blind l).reindex (Equiv.prodAssoc X Y Z).symm
  have h₁ : (fun x : X × Y × Z => outer (outer r s) v ((Equiv.prodAssoc X Y Z).symm x)) =
      outer r (outer s v) := by
    funext x
    exact mul_assoc _ _ _
  rw [h₁] at hx
  convert hx using 1
  funext x
  rw [A.hybrid_eq]
  change (A.pos x.1 * (B.pos x.2.1 * D.pos x.2.2) +
    A.neg x.1 * (B.neg x.2.1 * D.neg x.2.2))/2 - _ =
    ((A.pos x.1 * B.pos x.2.1)*D.pos x.2.2 +
    (A.neg x.1 * B.neg x.2.1)*D.neg x.2.2)/2 -
    (A.join B).mix (x.1,x.2.1) * D.fair x.2.2
  rw [mul_assoc,mul_assoc (A.neg _)]


theorem blind_long (h : A.Moments A.fair 0 c) (k : B.Moments B.fair 0 d)
    (l : D.Moments D.fair 0 b) (hcd : 0 ≤ c + d) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    Charge (fun x => A.genuine B D x - A.hybrid B D x) (A.hybrid B D)
      (b^2 + min 1 (4*(c+d)) * (2*b)) := by
  let E := A.join B
  have hM : E.Moments E.fair 0 (c+d) := by
    simpa only [add_zero] using! h.join k
  have he : Charge (fun i => (E.pos i - E.neg i)/2) E.mix (min 1 (4*(c+d))) := by
    have h₁ := hM.pp.chi E.hp E.hf hM.sp
    have h₂ := hM.nn.chi E.hn E.hf hM.sn
    rw [zero_add] at h₁ h₂
    exact (posterior_charge E.hp E.hn E.hf h₁ h₂).mono (min_exp_small hcd)
  have hp := l.pp
  have hn := l.nn
  have hpn := l.pn
  unfold Cross at hp hn hpn
  rw [zero_add] at hp hn
  rw [zero_sub] at hpn
  have h₁ := blind_charge E.hp E.hn D.hf D.hp D.hn
    (fun j hz => ⟨l.sp j hz,l.sn j hz⟩) hb (by simpa only [sq] using hp)
    (by simpa only [sq] using hn) hpn he
  have h₂ := (h₁.mono (add_le_add (cosh_small hb hb1)
    (mul_le_mul_of_nonneg_left (sinh_small hb hb1) (by positivity)))).reindex
    (Equiv.prodAssoc X Y Z).symm
  have h₃ : (fun x => outer (avg E.pos E.neg) D.fair ((Equiv.prodAssoc X Y Z).symm x)) =
      A.hybrid B D := funext fun x => (A.hybrid_eq B D x).symm
  rw [h₃] at h₂
  convert h₂ using 1
  funext x
  rw [A.hybrid_eq]
  change (A.pos x.1 * (B.pos x.2.1 * D.pos x.2.2) +
    A.neg x.1 * (B.neg x.2.1 * D.neg x.2.2))/2 - _ =
    ((A.pos x.1 * B.pos x.2.1)*D.pos x.2.2 +
    (A.neg x.1 * B.neg x.2.1)*D.neg x.2.2)/2 -
    (A.join B).mix (x.1,x.2.1) * D.fair x.2.2
  rw [mul_assoc,mul_assoc (A.neg _)]

/-- Uniform background, no hidden pair mass. -/
def plainFake (x : X × Y × Z) : ℝ := A.fair x.1 * outer (A.report B x.1) D.fair x.2

theorem plainFake_law : Law (A.plainFake B D) :=
  A.hf.cond (s := fun i => outer (A.report B i) D.fair)
    (fun i => (A.report_law B i).outer D.hf)

theorem plainFake_charge (h : A.Moments A.fair 0 b) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    Charge (fun x => A.hybrid B D x - A.plainFake B D x) (A.plainFake B D) (b^2) := by
  have he := h.archive
  rw [Real.exp_zero,one_mul] at he
  have hs := (he.mono (cosh_small hb hb1)).cond
    (fun i => ((A.report_law B i).outer D.hf).charge_self) A.hf.1 zero_le_one
  rw [mul_one] at hs
  simpa only [sub_mul] using! hs

end Signal
end Joint

#print axioms Joint.coins_moments
#print axioms Joint.Signal.report_eq
#print axioms Joint.Signal.blind_middle
#print axioms Joint.Signal.blind_long
#print axioms Joint.Signal.plainFake_charge
