module

public import Joint.SwitchMix

@[expose] public section

/-!
# Two positive masses under each hypothesis

The null light label is split into an inflated mass and a zero mass.
These labels share one reporting kernel. Its coin depends on the public
endpoints, never on the blind counts.
-/
noncomputable section
namespace Joint

theorem Missing.sim_law {C : Type} [Fintype C] {k N : ℕ} (P : Missing C N k)
    {a z : ℝ} {W : Reporter C} (ha : 0 ≤ a) (hz : 0 ≤ z) (hw : ∀ j u, Law (W j u)) :
    Law (P.simCell a z W) := by
  let D (j : C) (w : Cell) := pair a (P.u j) 0 w.1 *
    (W j w.1 w.2.1 * pair z (P.u j) 0 w.2.2)
  have hD : ∀ j, Law (D j) := fun j =>
    (pair_zero_law ha (P.hu j)).cond
      (s := fun u => outer (W j u) (pair z (P.u j) 0))
      (fun u => (hw j u).outer (pair_zero_law hz (P.hu j)))
  refine ⟨fun w => Finset.sum_nonneg fun j _ => mul_nonneg (P.hw.1 j) ((hD j).1 w),?_⟩
  have h := hasSum_sum (s := Finset.univ) (fun j _ => (hD j).2.mul_left (P.w j))
  simpa only [mul_one,P.hw.sum_one,simCell,D] using! h

namespace Switch
open Estimate Model
open scoped Classical

def three {α : Type} (h m l : α) (i : Fin 3) :=
  if i = 0 then h else if i = 1 then m else l

theorem sum_three (f : Fin 3 → ℝ) : (∑ i, f i) = f 0 + (f 1 + f 2) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  rfl

theorem check_three {p : Fin 3 → Prop} (h : p 0) (m : p 1) (l : p 2) : ∀ i, p i := by
  intro i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · exact h
  · exact m
  · exact l

theorem three_law {q p η : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) (h : q+p = 1) (hη : 0 ≤ η) :
    Law (three q (p/(1+η)) (p*η/(1+η))) := by
  refine ⟨check_three hq (show 0 ≤ p/(1+η) by positivity)
    (show 0 ≤ p*η/(1+η) by positivity),?_⟩
  convert hasSum_fintype (three q (p/(1+η)) (p*η/(1+η))) using 1
  rw [sum_three]
  change 1 = q + (p/(1+η)+p*η/(1+η))
  rw [← add_div,show p+p*η=p*(1+η) by ring,mul_div_cancel_right₀ _ (by positivity),h]

theorem two_set (a b : ℝ) : ({a,b} : Finset ℝ).card ≤ 2 := by
  have h := Finset.card_insert_le a ({b} : Finset ℝ)
  rw [Finset.card_singleton] at h
  exact h

variable {a y z d b ε : ℝ} {N : ℕ} (P : Sparse a y z N d d b)
include P

def prior (hb : 0 ≤ b) (hb' : b ≤ 1/2) : Missing (Fin 3) N 2 where
  w := three (P.pop.H + P.pop.M) (P.pop.L/(1+b^2)) (P.pop.L*b^2/(1+b^2))
  u := three (1/d) ((1+b^2)/(N:ℝ)) 0
  pen := three 0 0 (1/(N:ℝ))
  hN := P.hN
  hw := three_law (add_nonneg P.pop.hH.le P.pop.hM) P.pop.hL P.pop.total (sq_nonneg b)
  hu := by
    have hN := P.hN
    have hd := P.hd
    exact check_three (show 0 ≤ 1/d by positivity)
      (show 0 ≤ (1+b^2)/(N:ℝ) by positivity) le_rfl
  hp := check_three le_rfl le_rfl (one_div_pos.mpr P.hN).le
  lower := by
    refine check_three ?_ ?_ ?_
    · change 1/(N:ℝ) ≤ 1/d+0
      rw [add_zero]
      exact one_div_le_one_div_of_le P.hd P.hdN
    · change 1/(N:ℝ) ≤ (1+b^2)/(N:ℝ)+0
      rw [add_zero]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg b)) P.hN.le
    · change 1/(N:ℝ) ≤ 0+1/(N:ℝ)
      exact (zero_add _).ge
  expense := by
    rw [sum_three]
    change (N:ℝ) * (_ * 0 + (_ * 0 + P.pop.L*b^2/(1+b^2)*(1/(N:ℝ)))) ≤ 1/5
    have hN := P.hN
    rw [mul_zero,mul_zero,zero_add,zero_add,mul_left_comm,
      mul_one_div_cancel hN.ne',mul_one]
    exact (div_le_iff₀ (by positivity)).mpr (by
      linarith only [mul_le_of_le_one_left (sq_nonneg b) P.pop.light_le,small_b hb hb'])
  levels := by
    refine ⟨{1/d,(1+b^2)/(N:ℝ)},two_set _ _,check_three ?_ ?_ ?_⟩
    · exact fun _ => Finset.mem_insert_self _ _
    · exact fun _ => Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · exact fun h => False.elim (h rfl)

def lightRow (u s : Counts) :=
  redirect (b^2) u * P.pop.hs s + (1-redirect (b^2) u) * P.pop.A.report P.pop.B u s

def rows : Reporter (Fin 3) :=
  fun i u => if i = 0 then P.pop.hs else lightRow P u

theorem rows_law (hb : 0 ≤ b) (hb' : b ≤ 1/2) (i : Fin 3) (u : Counts) :
    Law (rows P i u) := by
  unfold rows
  split
  · exact P.pop.phs
  · have h := redirect_range (sq_nonneg b) (small_b hb hb') u
    exact P.pop.phs.mix (P.pop.A.report_law P.pop.B u) h.1 (sub_nonneg.mpr h.2.1) (by ring)

def simulated (hb : 0 ≤ b) (hb' : b ≤ 1/2) :=
  (prior P hb hb').simCell a z (rows P)

theorem sim_law (hb : 0 ≤ b) (hb' : b ≤ 1/2) :
    Law (simulated P hb hb') :=
  (prior P hb hb').sim_law P.ha P.hz (rows_law P hb hb')

omit P in
theorem alt_two (A : Sparse a y z N d d (2*ε)) (he : 0 < ε) :
    ∃ s : Finset ℝ, s.card ≤ 2 ∧ ∀ j, (A.prior he).u j ∈ s := by
  refine ⟨{1/d,1/(N:ℝ)},two_set _ _,?_⟩
  rintro ⟨i,j⟩
  cases i <;> cases j <;> simp [Sparse.prior,Sparse.four]

end Switch
end Joint
#print axioms Joint.Switch.sim_law
#print axioms Joint.Switch.alt_two

