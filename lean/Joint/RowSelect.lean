module

public import Joint.RowChange

@[expose] public section

/-!
# Matching the two endpoint probabilities

A selected observation is trusted, early, active and preceded by exactly
one hit. Removal of a fixed fraction of the mismatching endpoint matches
the two probabilities individually. Selection is predictable. The
mismatch is checked only after seeing the observation, and may affect
the simulation only on future private steps.
-/
noncomputable section
namespace Joint.Stage.Rows.Line
open scoped Classical
variable {T : ℕ} {c b : ℝ} (D : Line T)

def selected (i : Fin T) (x : Trace T) :=
  D.auth i && D.early i && D.active i && seen i.val x == 1

def route (b : ℝ) (i : Fin T) (x : Trace T) (z : Entry) : Prop :=
  D.selected i x = true ∧ z ≠ none ∧ b*posterior b i.val x*endpoint z = -b^2

def keep (b : ℝ) : Kernel Entry T :=
  fun i x z => if D.route b i x z then 1-switchProb b else 1

def target (b : ℝ) (i : Fin T) (x : Trace T) :=
  if D.early i then (if 2 ≤ seen i.val x then 0 else b*posterior b i.val x)
  else 0

def increment (c b : ℝ) : Kernel Entry T :=
  fun i x => if D.auth i then
    changeAt c (D.excess c b i.val x) (D.target b i x) (D.selected i x)
  else fun _ => 0

def multiplier (c b : ℝ) : Kernel Entry T :=
  fun i x z => 1+D.increment c b i x z

def density (c b : ℝ) (r : ℕ) (x : Trace T) := run (D.multiplier c b) r x

theorem selected_iff (i : Fin T) (x : Trace T) :
    D.selected i x = true ↔ D.auth i = true ∧ D.early i = true ∧
        D.active i = true ∧ seen i.val x = 1 := by
  simp [selected,and_assoc]

theorem reference_target (c b : ℝ) (i : Fin T) (ht : D.auth i = true) (x : Trace T) :
    D.reference c b i x = trial c (D.target b i x) := by
  unfold reference target honest
  rw [ite_eq_left ht]
  split_ifs <;> rfl

theorem target_before (b : ℝ) (i : Fin T) : Before i.val (D.target b i) := by
  intro x y e
  unfold target
  rw [seen_before _ x y e,posterior_before _ _ x y e]

theorem selected_before (i : Fin T) : Before i.val (D.selected i) := by
  intro x y e
  unfold selected
  rw [seen_before _ x y e]

theorem route_before (b : ℝ) (i : Fin T) (z : Entry) :
    Before i.val (fun x => D.route b i x z) := by
  intro x y e
  simp only [route,D.selected_before i x y e,posterior_before _ _ x y e]

theorem increment_pred (c b : ℝ) : Predictable (D.increment c b) := by
  intro i x y e
  unfold increment excess
  rw [D.live_before _ _ _ x y e,D.target_before _ _ x y e,D.selected_before _ x y e]

theorem density_before (c b : ℝ) (r : ℕ) : Before r (D.density c b r) :=
  run_before (a := D.multiplier c b) (by
    intro i x y e
    unfold multiplier
    rw [D.increment_pred c b i x y e]) r

theorem density_next (c b : ℝ) (i : Fin T) (x : Trace T) :
    D.density c b (i.val+1) x = D.density c b i.val x*(1+D.increment c b i x (x i)) :=
  run_step _ _ _

theorem excess_seen (c b : ℝ) {i : Fin T} (he : D.early i = true)
    {x : Trace T} (hk : seen i.val x ≠ 0) : D.excess c b i.val x = b^2 := by
  simp [excess,D.live_early _ _ _ he,hk]

namespace Small
variable {D} (h : D.Small c b)
include h

theorem sign_bound (i : Fin T) (x : Trace T) :
    |D.target b i x| ≤ b^2 := by
  unfold target
  by_cases he : D.early i = true
  · rw [ite_eq_left he]
    by_cases h₂ : 2 ≤ seen i.val x
    · simp [h₂,sq_nonneg]
    rw [ite_eq_right h₂]
    obtain ⟨h₀,h₁⟩ := post_initial h.weak i.isLt.le x
    rcases (show seen i.val x = 0 ∨ seen i.val x = 1 by omega) with hk|hk
    · simp [h₀ hk,sq_nonneg]
    · rcases h₁ hk with hk'|hk' <;> simp [hk',← sq]
  · simp [he,sq_nonneg]

theorem sign_half (i : Fin T) (x : Trace T) :
    |D.target b i x| ≤ 1/2 := by linarith only [h.sign_bound i x,h.bound]

theorem exact_selected {i : Fin T} {x : Trace T} (hs : D.selected i x = true) (z : Bool) :
    trial c (D.target b i x) (some z) =
      fair (inflated c b) (some z)*D.keep b i x (some z) := by
  obtain ⟨_,he,_,hk⟩ := (D.selected_iff _ _).mp hs
  have hsig : b*posterior b i.val x*endpoint (some z) = b^2 ∨
      b*posterior b i.val x*endpoint (some z) = -b^2 := by
    rcases (post_initial h.weak i.isLt.le x).2 hk with h₁|h₁ <;>
      cases z <;> simp [h₁,endpoint,← sq]
  have hv : D.target b i x = b*posterior b i.val x := by simp [target,he,hk]
  rw [trial_density,fair_hit,fair_hit,hv]
  unfold keep route
  rcases hsig with hr|hr
  · have hne : b^2 ≠ -b^2 := by nlinarith only [h.hb]
    simp [hr,hne,inflated]
    ring
  · simp [hr,hs,switchProb,inflated]
    field_simp
    ring

theorem match_step (i : Fin T) (x : Trace T) (z : Entry) :
    D.reference c b i x z * D.multiplier c b i x z =
      D.incoming c b i x z * D.keep b i x z := by
  cases ht : D.auth i
  · simp [reference,multiplier,incoming,increment,ht,keep,route,selected]
  rw [D.reference_target _ _ i ht,incoming,ite_eq_left ht,multiplier,increment,ite_eq_left ht]
  have hv : D.live c b i.val x * inflated c b = c*(1+D.excess c b i.val x) := by
    unfold inflated excess
    ring
  cases hs : D.selected i x
  · rw [hv,step_deviation h.low (h.sign_half _ _)]
    simp [keep,route,hs]
  cases z with
  | none =>
    rw [hv]
    have e := step_deviation h.low (h.sign_half i x) (D.excess c b i.val x) none
    simpa only [keep,route,ne_eq,not_true_eq_false,false_and,and_false,ite_false,mul_one,changeAt]
      using e
  | some z =>
    obtain ⟨_,he,_,hk⟩ := (D.selected_iff _ _).mp hs
    have hh : D.live c b i.val x = 1 := by simp [D.live_early _ _ _ he,hk]
    simpa only [hh,one_mul,changeAt,ite_true,add_zero,mul_one] using h.exact_selected hs z

theorem multiplier_nonneg (i : Fin T) (x : Trace T) (z : Entry) :
    0 ≤ D.multiplier c b i x z := by
  apply nonneg_of_mul_nonneg_right _ (D.reference_pos h.hc h.low h.weak i x z)
  rw [h.match_step]
  apply mul_nonneg ((h.incoming_valid.2 i x).1 _)
  unfold keep
  split
  · exact sub_nonneg.mpr (switch_range h.hb' h.hb.le).2
  · norm_num

theorem density_nonneg (r : ℕ) (x : Trace T) : 0 ≤ D.density c b r x :=
  by
    unfold density run
    exact Finset.prod_nonneg fun i _ => h.multiplier_nonneg i x (x i)

theorem survivor_exact (x : Trace T) :
    product (D.incoming c b) x * product (D.keep b) x =
      product (D.reference c b) x * D.density c b T x := by
  rw [density,run_end]
  unfold product
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (h.match_step i x (x i)).symm

end Small
end Joint.Stage.Rows.Line
#print axioms Joint.Stage.Rows.Line.Small.survivor_exact
