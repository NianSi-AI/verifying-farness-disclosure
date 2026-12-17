module

public import Joint.RowClip

@[expose] public section

/-!
# Pricing a mask choice

At an enabled trusted slot the routing components, normalized by their
sum, form a law. Squaring the component and dividing by the population
weight leaves one copy of the original exponential response. The proof
also covers zero design weights.
-/
noncomputable section
namespace Joint.Stage.Rows.Grid.Build
open Draw
variable {s n N R M : ℕ} {K : ℝ} (ν : Design s)

abbrev layout (n N : ℕ) (ν : Design s) (S : Plan R M) :=
  line N S (flag n N ν)

theorem enabled_slot {S : Plan R M} {i : Fin R} {z : Fin 64}
    (ha : (layout n N ν S).enabled (slot S i z) = true) :
    (layout n N ν S).early (slot S i z) = true ∧
      length S i / n ≤ effect N ν (length S i) := by
  rw [layout,slot_paid,Bool.and_eq_true,flag,decide_eq_true_eq] at ha
  exact ha

theorem legal (hp : Pairs n N) (S : Plan R M) :
    (layout n N ν S).Allowed (baseRate N) (odds N ν) (share N ν) (send N ν S) := by
  refine ⟨share_nn ν hp.posN,(share_mass ν hp.posN).trans (by norm_num),
    fun _ => clip_pos hp.posN _,fun _ => clip_cap hp.pos _,
    fun _ => clip_chance hp _,?_,?_⟩
  · intro l hl
    have ht : certified S l = true := by
      have hh := (Bool.and_eq_true _ _).mp hl
      exact ((Bool.and_eq_true _ _).mp hh.1).1
    obtain ⟨i,z,rfl⟩ := (certified_iff S l).mp ht
    have hh := (enabled_slot ν hl).2
    have hk := zero_lt_one.trans_le (length_bounds S i).1
    have he' := (div_pos hk hp.posn).trans_le hh
    have he : 0 < effect N ν (locate S (slot S i z)) := by rwa [locate_slot]
    refine ⟨?_,?_⟩
    · intro j
      apply div_nonneg _ he.le
      have hw := ν.nonneg j
      have hy : 0 < odds N ν j := clip_pos hp.posN _
      rw [component,locate_slot]
      positivity
    · convert hasSum_fintype (send N ν S (slot S i z)) using 1
      simp only [send,div_eq_mul_inv,← Finset.sum_mul]
      exact (mul_inv_cancel₀ he.ne').symm
  · intro i j hj
    have hy : 0 < odds N ν j := clip_pos hp.posN _
    have hn := hp.posN
    have hw : ν.w j = 0 := by
      rcases (ν.nonneg j).eq_or_lt with h|h
      · exact h.symm
      · exact ((show 0 < share N ν j by unfold share; positivity).ne' hj).elim
    simp [send,component,hw]

theorem term_paid (hp : Pairs n N) (S : Plan R M) (i : Fin R) (z : Fin 64) (b : ℝ)
    {E : ℝ} (he : E = effect N ν (length S i)) (he' : 0 < E) (j : Fin ν.d) :
    (layout n N ν S).packetCost (baseRate N) b (odds N ν) (send N ν S) (slot S i z) j /
      share N ν j ≤
      (25600 * (slot S i z).val * N * b^4 * (baseRate N)^4 * length S i / E^2) *
        component N ν (length S i) j := by
  let y := odds N ν j
  let K := length S i
  let D := layout n N ν S
  let l := slot S i z
  have hy : 0 < y := clip_pos hp.posN _
  have hK : 0 < K := zero_lt_one.trans_le (length_bounds S i).1
  have hn := hp.posN
  rcases (ν.nonneg j).eq_or_lt with hw|hw
  · simp [Line.packetCost,share,component,←hw]
  have hev : Real.exp (D.span l*y) ≤ Real.exp (192*K*y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (length_span S D rfl i z) hy.le)
  have hq : 0 < share N ν j := by
    change 0 < ν.w j/(100*N*y)
    positivity
  rw [Line.packetCost,send,locate_slot,← he]
  have heq : 256*l.val*b^4*(component N ν K j/E)^2*
          Real.exp (192*K*y)*(baseRate N)^4/y^2/share N ν j =
      (25600*l.val*N*b^4*(baseRate N)^4*K/E^2)*component N ν K j := by
    change 256*l.val*b^4*((ν.w j*K*y*Real.exp (-(192*K*y)))/E)^2*
          Real.exp (192*K*y)*(baseRate N)^4/y^2/(ν.w j/(100*N*y)) =
      (25600*l.val*N*b^4*(baseRate N)^4*K/E^2)*(ν.w j*K*y*Real.exp (-(192*K*y)))
    rw [Real.exp_neg]
    field_simp
    ring
  apply le_trans _ heq.le
  apply div_le_div_of_nonneg_right _ hq.le
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left hev (by positivity)

theorem total_paid (hp : Pairs n N) (S : Plan R M) (i : Fin R) (z : Fin 64) (b : ℝ)
    (ha : (layout n N ν S).enabled (slot S i z) = true) :
    (layout n N ν S).paid (baseRate N) b (odds N ν) (share N ν) (send N ν S) (slot S i z) ≤
      25600 * (slot S i z).val * N * b^4 * (baseRate N)^4 * length S i /
        effect N ν (length S i) := by
  have hh := (enabled_slot ν ha).2
  have hk := zero_lt_one.trans_le (length_bounds S i).1
  have he := (div_pos hk hp.posn).trans_le hh
  rw [Line.paid,ite_eq_left ha]
  apply (Finset.sum_le_sum fun j _ => term_paid ν hp S i z b rfl he j).trans_eq
  rw [←Finset.mul_sum]
  generalize hx : effect N ν (length S i) = E at *
  have hx' : ∑ j, component N ν (length S i) j = E := hx
  rw [hx']
  field_simp

end Joint.Stage.Rows.Grid.Build
#print axioms Joint.Stage.Rows.Grid.Build.total_paid
