module

public import Joint.Kernel
public import Joint.Block

@[expose] public section

/-!
Three masking masses. Both comparisons use exactly the same hybrid.
Nothing in the fake report observes the output of a blind kernel.
-/
noncomputable section
namespace Joint

variable {X Y Z : Type*} {p q : X → ℝ} {c l : ℝ}

theorem Charge.reduce_weight (h : Charge p q c) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    Charge (fun i => l*p i) q c := by
  have hh := h.scale l
  apply hh.mono
  exact mul_le_of_le_one_left h.nonneg (by nlinarith)

theorem Charge.both_weight (h : Charge p q c) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    Charge (fun i => l*p i) (fun i => l*q i) c := by
  obtain ⟨w,hw,sw,mw,pw⟩ := h
  have hs := sw.hasSum.mul_left l
  refine ⟨_,fun i => mul_nonneg hl (hw i),hs.summable, hs.tsum_eq.le.trans ?_, fun i => ?_⟩
  · exact (mul_le_of_le_one_left (tsum_nonneg hw) hl').trans mw
  · dsimp
    rw [mul_pow,mul_mul_mul_comm l (q i),← sq]
    exact mul_le_mul_of_nonneg_left (pw i) (sq_nonneg _)

/-- Two mask types and one variable light type, with arbitrary independent
null observations in each mask type. -/
structure Masks (X Y Z : Type*) where
  H : ℝ
  M : ℝ
  L : ℝ
  hH : 0 < H
  hM : 0 ≤ M
  hL : 0 ≤ L
  total : H+M+L=1
  hu : X → ℝ
  mu : X → ℝ
  hs : Y → ℝ
  ms : Y → ℝ
  hv : Z → ℝ
  mv : Z → ℝ
  phu : Law hu
  pmu : Law mu
  phs : Law hs
  pms : Law ms
  phv : Law hv
  pmv : Law mv
  A : Signal X
  B : Signal Y
  D : Signal Z

namespace Masks
variable (P : Masks X Y Z)

def model : Channels X Y Z where
  a := fun i => P.H * P.hu i
  m := fun i => P.M * P.mu i
  l := fun i => P.L * P.A.fair i
  l' := fun i => P.L * P.A.mix i
  hs := P.hs
  ms := P.ms
  ls := P.A.report P.B
  hv := P.hv
  mv := P.mv
  lv := P.D.fair

theorem light_le : P.L ≤ 1 := by linarith only [P.hH,P.hM,P.total]

theorem valid : P.model.Valid := by
  refine ⟨fun i => mul_nonneg P.hH.le (P.phu.1 i),
    fun i => mul_nonneg P.hM (P.pmu.1 i),fun i => mul_nonneg P.hL (P.A.hf.1 i),
    fun i => mul_nonneg P.hL (P.A.mix_law.1 i),?_,?_, P.phs,P.pms,P.A.report_law P.B,
    P.phv,P.pmv,P.D.hf⟩
  · have h := ((P.phu.2.mul_left P.H).add (P.pmu.2.mul_left P.M)).add (P.A.hf.2.mul_left P.L)
    simpa only [model,mul_one,P.total] using! h
  · have h := ((P.phu.2.mul_left P.H).add (P.pmu.2.mul_left P.M)).add (P.A.mix_law.2.mul_left P.L)
    simpa only [model,mul_one,P.total] using! h

def genuine (i : X × Y × Z) : ℝ :=
  P.H * outer P.hu (outer P.hs P.hv) i + P.M * outer P.mu (outer P.ms P.mv) i +
    P.L * P.A.genuine P.B P.D i

theorem genuine_law : Law P.genuine := by
  have hh := P.phu.outer (P.phs.outer P.phv)
  have hm := P.pmu.outer (P.pms.outer P.pmv)
  have hl := P.A.genuine_law P.B P.D
  refine ⟨fun i => add_nonneg (add_nonneg (mul_nonneg P.hH.le (hh.1 i))
    (mul_nonneg P.hM (hm.1 i))) (mul_nonneg P.hL (hl.1 i)),?_⟩
  have h := ((hh.2.mul_left P.H).add (hm.2.mul_left P.M)).add (hl.2.mul_left P.L)
  simpa only [genuine,mul_one,P.total] using! h

theorem discrepancy (i : X × Y × Z) :
    P.genuine i - P.model.hybrid i =
      P.L * (P.A.genuine P.B P.D i - P.A.hybrid P.B P.D i) := by
  unfold genuine Channels.hybrid Signal.hybrid
  simp only [model,outer]
  ring

theorem gap_heavy (ha : Charge (fun i => P.A.mix i - P.A.fair i) P.hu c) :
    Charge P.model.gap P.model.a (c/P.H) := by
  have hr := (ha.reduce_weight P.hL P.light_le).scale_ref P.hH
  simpa only [model,Channels.gap,mul_sub] using! hr

theorem gap_middle (hM : 0 < P.M)
    (ha : Charge (fun i => P.A.mix i - P.A.fair i) P.mu c) :
    Charge P.model.gap P.model.m (c/P.M) := by
  have hr := (ha.reduce_weight P.hL P.light_le).scale_ref hM
  simpa only [model,Channels.gap,mul_sub] using! hr

theorem gap_light (ha : Charge (fun i => P.A.mix i - P.A.fair i) P.A.fair c) :
    Charge P.model.gap P.model.l c := by
  have hr := ha.both_weight P.hL P.light_le
  simpa only [model,Channels.gap,mul_sub] using! hr

theorem blind_middle (hM : 0 < P.M)
    (hb : Charge (fun i => P.A.genuine P.B P.D i - P.A.hybrid P.B P.D i)
      (outer P.mu (outer P.ms P.mv)) c) :
    Charge (fun i => P.genuine i - P.model.hybrid i) P.model.hybrid (c/P.M) := by
  have hr := (hb.reduce_weight P.hL P.light_le).scale_ref hM
  simp_rw [P.discrepancy]
  apply hr.ref
  intro i
  have ha := mul_nonneg (P.valid.ha i.1) ((P.phs.outer P.phv).1 i.2)
  have hl := mul_nonneg (P.valid.hl' i.1) (((P.A.report_law P.B i.1).outer P.D.hf).1 i.2)
  unfold Channels.hybrid
  simp only [model,outer,mul_assoc] at ha hl ⊢
  linarith only [ha,hl]

theorem blind_long
    (hb : Charge (fun i => P.A.genuine P.B P.D i - P.A.hybrid P.B P.D i)
      (P.A.hybrid P.B P.D) c) :
    Charge (fun i => P.genuine i - P.model.hybrid i) P.model.hybrid c := by
  have hr := hb.both_weight P.hL P.light_le
  simp_rw [P.discrepancy]
  apply hr.ref
  intro i
  have ha := mul_nonneg (P.valid.ha i.1) ((P.phs.outer P.phv).1 i.2)
  have hm := mul_nonneg (P.valid.hm i.1) ((P.pms.outer P.pmv).1 i.2)
  unfold Channels.hybrid Signal.hybrid
  simp only [model,outer,mul_assoc] at ha hm ⊢
  linarith only [ha,hm]

end Masks
end Joint
#print axioms Joint.Masks.valid
#print axioms Joint.Masks.blind_middle
#print axioms Joint.Masks.blind_long
