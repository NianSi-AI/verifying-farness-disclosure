module

public import Joint.Estimates
public import Joint.Mixture

@[expose] public section

/-!
The measures compared by the joint lower bound. This file instantiates
all single-pair kernels. The three budgets here are combined Poisson
efforts, prior to restoring fixed per-source lengths.
-/
noncomputable section
namespace Joint
open Estimate

abbrev Cell := Counts × Counts × Counts

structure Sparse (a y z N d q b : ℝ) : Prop where
  ha : 0 ≤ a
  hy : 0 ≤ y
  hz : 0 ≤ z
  hN : 0 < N
  hd : 0 < d
  hxd : a+z ≤ d
  hdq : d ≤ q
  hqN : q ≤ N
  hzq : z*q ≤ d^2
  hb : |b| < 1

namespace Sparse
variable {a y z N d q b : ℝ} (P : Sparse a y z N d q b)
include P

theorem hq : 0 < q := P.hd.trans_le P.hdq
theorem had : a ≤ d := (le_add_of_nonneg_right P.hz).trans P.hxd
theorem hzd : z ≤ d := (le_add_of_nonneg_left P.ha).trans P.hxd
theorem hdN : d ≤ N := P.hdq.trans P.hqN

def pop : Masks Counts Counts Counts where
  H := d/(100*N)
  M := q/(100*N)
  L := 1-(d+q)/(100*N)
  hH := div_pos P.hd (mul_pos (by norm_num) P.hN)
  hM := (div_pos P.hq (mul_pos (by norm_num) P.hN)).le
  hL := sub_nonneg.mpr ((div_le_one (mul_pos (by norm_num) P.hN)).mpr
    (by linarith only [P.hN,P.hdN,P.hqN]))
  total := by ring
  hu := flat a d
  mu := flat a q
  hs := flat y d
  ms := flat y q
  hv := flat z d
  mv := flat z q
  phu := flat_law P.ha P.hd
  pmu := flat_law P.ha P.hq
  phs := flat_law P.hy P.hd
  pms := flat_law P.hy P.hq
  phv := flat_law P.hz P.hd
  pmv := flat_law P.hz P.hq
  A := lit P.ha P.hN P.hb
  B := lit P.hy P.hN P.hb
  D := lit P.hz P.hN P.hb

theorem middle_pos : 0 < P.pop.M := div_pos P.hq (mul_pos (by norm_num) P.hN)

theorem gap_H : Charge P.pop.model.gap P.pop.model.a (300*b^4*a^2*d/N^3) := by
  have hx := P.pop.gap_heavy (archive P.ha P.hN P.hb P.hd P.hdN P.had)
  have hd := P.hd
  have hN := P.hN
  rw [show 3 * inc a N d b ^ 2 / P.pop.H = 300*b^4*a^2*d/N^3 by
    change 3 * inc a N d b ^ 2 / (d/(100*N)) = _
    unfold inc
    field_simp; ring] at hx
  exact hx

theorem gap_M : Charge P.pop.model.gap P.pop.model.m (300*b^4*a^2*q/N^3) := by
  have hx := P.pop.gap_middle P.middle_pos
    (archive P.ha P.hN P.hb P.hq P.hqN (P.had.trans P.hdq))
  have hq := P.hq
  have hN := P.hN
  rw [show 3 * inc a N q b ^ 2 / P.pop.M = 300*b^4*a^2*q/N^3 by
    change 3 * inc a N q b ^ 2 / (q/(100*N)) = _
    unfold inc
    field_simp; ring] at hx
  exact hx

theorem gap_L : Charge P.pop.model.gap P.pop.model.l (b^4*a^2/N^2) := by
  rw [show b^4*a^2/N^2 = (b^2*a/N)^2 by ring]
  exact P.pop.gap_light (archive_same P.ha P.hN P.hb (P.had.trans P.hdN))

theorem fall : Charge (fun i => P.pop.model.lv i - P.pop.model.hv i) P.pop.model.hv 2 := by
  have hr := near_chi P.hz P.hd P.hdN P.hzd
  exact hr.mono (by linarith only [(div_le_one P.hd).mpr P.hzd])

private theorem cancel_a {k : ℝ} (hk : 0 ≤ k) : k*a^2/d^2 ≤ k := by
  have hd := P.hd
  exact (div_le_iff₀ (by positivity)).mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ P.ha P.had 2) hk)

theorem rise_small (hyw : y ≤ q) :
    Charge P.pop.model.riseDiff P.pop.model.hybrid (7200*b^4*z*q^2/N^3) := by
  have hh := fun i => history P.pop.A P.hy P.hN P.hb P.hq P.hqN hyw i
  have hv := middle_chi P.hz P.hd P.hdq P.hqN P.hzd P.hzq
  have hx := P.pop.valid.rise_middle P.gap_M hh hv (by norm_num)
  apply hx.mono
  have hz := P.hz
  have hN := P.hN
  convert P.cancel_a (k := 7200*b^4*z*q^2/N^3) (by positivity) using 1
  ring

theorem rise_long (hq : q=N) :
    Charge P.pop.model.riseDiff P.pop.model.hybrid (7200*b^4*z*q^2/N^3) := by
  have hzq : z*N ≤ d^2 := hq ▸ P.hzq
  have hv := far_chi P.hz P.hd P.hdN hzq
  have hx := P.pop.valid.rise_light P.gap_L hv
  have hz := P.hz
  have hN := P.hN
  apply hx.mono
  rw [hq]
  calc
    _ = (2*b^4*z/N)*a^2/d^2 := by field_simp
    _ ≤ 2*b^4*z/N := P.cancel_a (by positivity)
    _ ≤ _ := by
      field_simp
      linarith only [show 0 ≤ b^4*z by positivity]

theorem fake_charge (hmode : y ≤ q ∨ q = N) :
    Charge (fun i => P.pop.model.fake i - P.pop.model.hybrid i) P.pop.model.hybrid
      (b^4 * (2700*a^2*d+21600*z*q^2) / N^3) := by
  have hr := hmode.elim P.rise_small P.rise_long
  have hx := P.pop.valid.transport P.gap_H P.fall hr
  convert hx using 1
  ring


theorem short_charge (hw : a+y+z=q) :
    Charge (fun i => P.pop.genuine i - P.pop.model.hybrid i) P.pop.model.hybrid
      (600*b^4*z*q^2/N^3) := by
  have hN := P.hN
  have hq := P.hq
  have hz := P.hz
  have hx := P.pop.blind_middle P.middle_pos
    (P.pop.A.blind_middle P.pop.B P.pop.D
      (moments P.ha hN P.hb hq) (moments P.hy hN P.hb hq) (moments hz hN P.hb hq))
  have h₁ := drift_inc_le (add_nonneg (add_nonneg P.ha P.hy) hz) hq P.hqN P.hb
  have hd : drift (a+y+z) N q = drift a N q + drift y N q + drift z N q := by
    unfold drift; ring
  have hi : inc (a+y+z) N q b = inc a N q b + inc y N q b + inc z N q b := by
    unfold inc; ring
  rw [hd,hi,hw,div_self hq.ne'] at h₁
  have i₀ := add_nonneg (inc_nonneg P.ha hq N b) (inc_nonneg P.hy hq N b)
  have i₁ := inc_nonneg hz hq N b
  have d₀ := add_nonneg (add_nonneg (drift_nonneg P.ha hq N)
    (drift_nonneg P.hy hq N)) (drift_nonneg hz hq N)
  have hd1 : drift a N q + drift y N q + drift z N q ≤ 1 := by linarith only [h₁,i₀,i₁]
  have ht := exp_small d₀ hd1
  have hi1 : inc a N q b + inc y N q b + inc z N q b ≤ 1 := by linarith only [h₁,d₀]
  have hc := cosh_diff i₀ (le_add_of_nonneg_right i₁) hi1
  rw [add_sub_cancel_left] at hc
  apply hx.mono
  have he : Real.exp (drift a N q + drift y N q + drift z N q) ≤ 3 := by
    linarith only [ht,hd1]
  calc
    _ ≤ 3 * (2 * (inc a N q b + inc y N q b + inc z N q b) * inc z N q b) / P.pop.M :=
      div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right he (by positivity))) P.pop.hM
    _ = _ := by
      rw [← hi,hw]
      change 3 * (2*inc q N q b * inc z N q b)/(q/(100*N)) = _
      unfold inc
      field_simp
      ring

theorem long_charge (hzN : b^2*z/N ≤ 1) :
    Charge (fun i => P.pop.genuine i - P.pop.model.hybrid i) P.pop.model.hybrid
      ((b^2*z/N)^2 + min 1 (4*b^2*(a+y)/N) * (2*(b^2*z/N))) := by
  have ha := P.ha
  have hy := P.hy
  have hz := P.hz
  have hN := P.hN
  have ht := P.pop.A.blind_long P.pop.B P.pop.D (same ha hN P.hb)
    (same hy hN P.hb) (same hz hN P.hb) (by positivity) (by positivity) hzN
  rw [show 4*(b^2*a/N+b^2*y/N)=4*b^2*(a+y)/N by ring] at ht
  exact P.pop.blind_long ht

end Sparse
end Joint
#print axioms Joint.Sparse.fake_charge
#print axioms Joint.Sparse.short_charge
#print axioms Joint.Sparse.long_charge
