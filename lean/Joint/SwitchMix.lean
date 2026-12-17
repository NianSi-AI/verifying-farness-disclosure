module

public import Joint.SwitchCharge

@[expose] public section

/-!
# The charge against the hybrid after adjoining the history

The two mask slots here have the same inverse mass. They are identical
components and hence count as only one level.
-/

noncomputable section
namespace Joint.Switch
open Estimate Tilt
variable {a y z N d b c e : ℝ} (P : Sparse a y z N d d b)
include P

def term (f : Counts → Counts → ℝ) (r : Counts → Counts → ℝ) (w : Cell) :=
  P.pop.L * fill (base a z N f) r w

theorem against_mask {f : Counts → Counts → ℝ} {r : Counts → Counts → ℝ}
    (hc : Charge (base a z N f) (base a z d (fun _ _ => 1)) c)
    (he : ∀ u, Charge (r u) P.pop.hs e) :
    Charge (term P f r) P.pop.model.hybrid (c*e / (d/(100*N))) := by
  have h := attach hc he (base_pos P.hd P.ha P.hz (fun _ _ => zero_le_one))
  have hw := (h.reduce_weight P.pop.hL P.pop.light_le).scale_ref P.pop.hH
  apply hw.ref
  intro i
  have hm := mul_nonneg (P.pop.valid.hm i.1) ((P.pop.pms.outer P.pop.pmv).1 i.2)
  have hl := mul_nonneg (P.pop.valid.hl' i.1)
    (((P.pop.A.report_law P.pop.B i.1).outer P.pop.D.hf).1 i.2)
  apply le_trans _ ((le_add_of_nonneg_right hm).trans (le_add_of_nonneg_right hl))
  change P.pop.H * ((P.pop.hu i.1 * P.pop.hv i.2.2 * 1) * P.pop.hs i.2.1) ≤
    P.pop.H * P.pop.hu i.1 * (P.pop.hs i.2.1 * P.pop.hv i.2.2)
  exact le_of_eq (by ring)

theorem against_light {f : Counts → Counts → ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (hc : Charge (base a z N f) (base a z N (fun u _ => g b u)) c) :
    Charge (term P f (P.pop.A.report P.pop.B)) P.pop.model.hybrid c := by
  have h := attach hc (r := P.pop.A.report P.pop.B) (s := P.pop.A.report P.pop.B)
    (fun u => (P.pop.A.report_law P.pop.B u).charge_self)
    (base_pos P.hN P.ha P.hz (fun u _ => g_nonneg hb hb' u))
  rw [mul_one] at h
  apply (h.both_weight P.pop.hL P.pop.light_le).ref
  intro i
  have ha := mul_nonneg (P.pop.valid.ha i.1) ((P.pop.phs.outer P.pop.phv).1 i.2)
  have hm := mul_nonneg (P.pop.valid.hm i.1) ((P.pop.pms.outer P.pop.pmv).1 i.2)
  apply le_trans _ (le_add_of_nonneg_left (add_nonneg ha hm))
  change P.pop.L * ((flat a N i.1 * flat z N i.2.2 * g b i.1) *
      P.pop.A.report P.pop.B i.1 i.2.1) ≤
    P.pop.L * (lit P.ha P.hN P.hb).mix i.1 * (P.pop.A.report P.pop.B i.1 i.2.1 *
      flat z N i.2.2)
  rw [lit_density]
  exact le_of_eq (by ring)

theorem change_full (hx : (a+z)/N ≤ 1/8) (hb : 0 ≤ b) (hb' : b ≤ 1/2) :
    Charge (term P (change ((a+z)/N) b) (fun _ => P.pop.hs)) P.pop.model.hybrid
      (129600 * (b^4 * (a+z)^2 * d / N^3)) := by
  have h := against_mask P (r := fun _ => P.pop.hs)
    (change_bound P.hN P.hd P.ha P.hz P.hxd P.hdN hx hb hb')
    (fun _ => P.pop.phs.charge_self)
  have hd := P.hd
  have hN := P.hN
  convert h using 1
  field_simp
  ring

theorem rest_full (hx : (a+z)/N ≤ 1/8) (hb : 0 ≤ b) (hb' : b ≤ 1/2) :
    Charge (term P (rest ((a+z)/N) b) (P.pop.A.report P.pop.B)) P.pop.model.hybrid
      (1620000 * (b^4 * (a+z)^2 * d / N^3)) := by
  apply (against_light P hb hb' (rest_bound P.hN P.ha P.hz hx hb hb')).mono
  have hd := P.hd
  have hN := P.hN
  have ha := P.ha
  have hz := P.hz
  calc
    _ = 1620000 * (b^4 * (a+z)^2 * (a+z) / N^3) := by ring
    _ ≤ _ := by gcongr; exact P.hxd

theorem edge_full_light (hx : (a+z)/N ≤ 1/8) (hb : 0 ≤ b) (hb' : b ≤ 1/2) :
    Charge (term P (edge ((a+z)/N) b) (P.pop.A.report P.pop.B)) P.pop.model.hybrid
      (1296 * (b^4 * z * (a+z) / N^2)) := by
  have h := against_light P hb hb' (edge_light P.hN P.ha P.hz hx hb hb')
  have hN := P.hN
  convert h using 1
  field_simp
  ring

theorem edge_full_mask (hx : (a+z)/N ≤ 1/8) (hb : 0 ≤ b) (hb' : b ≤ 1/2) :
    Charge (term P (edge ((a+z)/N) b) (P.pop.A.report P.pop.B)) P.pop.model.hybrid
      (129600 * (b^4 * z * (a+z) * d / N^3 * Real.exp (y/d))) := by
  have hm := moments P.hy P.hN P.hb P.hd
  have hh := Real.exp_le_exp.mpr (drift_inc_le P.hy P.hd P.hdN P.hb)
  have h := against_mask P (r := P.pop.A.report P.pop.B)
    (edge_bound P.hN P.hd P.ha P.hz P.hxd hx hb hb')
    (fun u => (P.pop.A.report_charge P.pop.B hm u).mono hh)
  have hd := P.hd
  have hN := P.hN
  convert h using 1
  field_simp
  ring

theorem all_three (hx : (a+z)/N ≤ 1/8) (hb : 0 ≤ b) (hb' : b ≤ 1/2) :
    Charge (fun u =>
        term P (change ((a+z)/N) b) (fun _ => P.pop.hs) u +
        term P (rest ((a+z)/N) b) (P.pop.A.report P.pop.B) u +
        term P (edge ((a+z)/N) b) (P.pop.A.report P.pop.B) u)
      P.pop.model.hybrid
      (10000000 * (b^4 * (a+z)^2 * d / N^3 +
        min (b^4 * z * (a+z) / N^2) (b^4 * z * (a+z) * d / N^3 * Real.exp (y/d)))) := by
  have h := change_full P hx hb hb'
  have hr := rest_full P hx hb hb'
  rcases le_total (b^4 * z * (a+z) / N^2)
      (b^4 * z * (a+z) * d / N^3 * Real.exp (y/d)) with hle|hle
  · rw [min_eq_left hle]
    have he := edge_full_light P hx hb hb'
    apply (h.add3 hr he).mono
    linarith only [h.nonneg,he.nonneg]
  · rw [min_eq_right hle]
    have he := edge_full_mask P hx hb hb'
    apply (h.add3 hr he).mono
    linarith only [h.nonneg,he.nonneg]

end Joint.Switch
#print axioms Joint.Switch.all_three
