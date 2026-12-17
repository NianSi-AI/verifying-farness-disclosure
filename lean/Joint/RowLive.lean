module

public import Joint.RowExposure

@[expose] public section

/-!
# Positive subtype weight under the null

Given no informative hit, the prior mass of the missing subtype is
still present in full. One informative hit rules it out. The deviation
of the conditional trusted rate from c is especially small before the
first contact. This saving determines the sparse part of the bound.
-/
noncomputable section
namespace Joint.Stage.Rows.Line
variable {T r : ℕ} {c b : ℝ} (D : Line T)

def emptyWeight (c b : ℝ) (r : ℕ) :=
  (D.emptyMass c b r - missing b) / D.emptyMass c b r

def live (c b : ℝ) (r : ℕ) (x : Trace T) :=
  if watched D.watch r x = 0 then D.emptyWeight c b r else 1

def excess (c b : ℝ) (r : ℕ) (x : Trace T) :=
  (1+b^2)*D.live c b r x - 1

theorem live_before (c b : ℝ) (r : ℕ) : Before r (D.live c b r) := by
  intro x y e
  unfold live
  rw [watched_before _ _ x y e]

theorem live_early (c b : ℝ) (i : Fin T) (he : D.early i = true) (x : Trace T) :
    D.live c b i.val x = if seen i.val x = 0 then D.emptyWeight c b i.val else 1 := by
  rw [live,D.watch_initial i he]

theorem live_start (c b : ℝ) (x : Trace T) :
    D.live c b 0 x = 1 - missing b := by simp [live,emptyWeight]

theorem live_after (c b : ℝ) {i : Fin T} {x : Trace T}
    (h : watched D.watch i.val x ≠ 0) : D.live c b (i.val+1) x = 1 := by
  unfold live
  rw [watched_step,ite_eq_right (show watched D.watch i.val x + _ ≠ 0 from
    (Nat.add_pos_left (Nat.pos_of_ne_zero h) _).ne')]

theorem live_hit (c b : ℝ) {i : Fin T} (hw : D.watch i = true) {x : Trace T}
    (hz : x i ≠ none) : D.live c b (i.val+1) x = 1 := by
  unfold live
  rw [watched_step,ite_eq_left hw]
  rcases e : x i with _|u
  · exact (hz e).elim
  · simp [hits]

namespace Small
variable {D} (h : D.Small c b)
include h

theorem empty_pos (hr : r ≤ T) : 0 < D.emptyMass c b r := by
  linarith only [h.empty_large hr]

theorem weight_range (hr : r ≤ T) :
    3/4 ≤ D.emptyWeight c b r ∧ D.emptyWeight c b r ≤ 1 := by
  have hz := missing_range h.hb' h.hb.le
  rw [emptyWeight,le_div_iff₀ (h.empty_pos hr),div_le_iff₀ (h.empty_pos hr)]
  constructor <;> linarith only [h.empty_large hr,hz.1,hz.2]

theorem live_range (hr : r ≤ T) (x : Trace T) :
    3/4 ≤ D.live c b r x ∧ D.live c b r x ≤ 1 := by
  unfold live
  split
  · exact h.weight_range hr
  · norm_num

theorem weight_excess (hr : r ≤ T) :
    -(3*b^2*((occasions D.watch r:ℝ)*c)) ≤ (1+b^2)*D.emptyWeight c b r - 1 ∧
    (1+b^2)*D.emptyWeight c b r - 1 ≤ 0 := by
  have he : (1+b^2)*D.emptyWeight c b r - 1 =
      b^2*(D.emptyMass c b r-1)/D.emptyMass c b r := by
    have hp := h.empty_pos hr
    unfold emptyWeight missing
    field_simp
    ring
  rw [he,le_div_iff₀ (h.empty_pos hr),div_nonpos_iff]
  have hc := h.hc
  have h₀ : 0 ≤ b^2*((occasions D.watch r:ℝ)*c) := by positivity
  have h₁ := mul_le_mul_of_nonneg_left (h.empty_large hr) h₀
  have h₂ := mul_le_mul_of_nonneg_left (h.empty_bounds hr).1 (sq_nonneg b)
  exact ⟨by linarith only [h₀,h₁,h₂],Or.inr ⟨mul_nonpos_of_nonneg_of_nonpos
    (sq_nonneg b) (sub_nonpos.mpr (h.empty_bounds hr).2),(h.empty_pos hr).le⟩⟩

theorem excess_bound (hr : r ≤ T) (x : Trace T) :
    |D.excess c b r x| ≤ b^2 := by
  unfold excess live
  split
  · have h₀ := mul_le_mul_of_nonneg_left (h.rare_prefix hr) (sq_nonneg b)
    have h₁ := h.weight_excess hr
    rw [abs_le]
    constructor <;> linarith only [h₀,h₁.1,h₁.2,sq_nonneg b]
  · simp

theorem initial_excess (i : Fin T) (he : D.early i = true)
    {x : Trace T} (hk : seen i.val x = 0) :
    -(3*b^2*((i.val:ℝ)*c)) ≤ D.excess c b i.val x ∧ D.excess c b i.val x ≤ 0 := by
  rw [excess,D.live_early _ _ i he,ite_eq_left hk]
  obtain ⟨hl,hu⟩ := h.weight_excess i.isLt.le
  have haux := mul_le_mul_of_nonneg_right
    (show (occasions D.watch i.val:ℝ) ≤ i.val by exact_mod_cast occasions_le D.watch i.isLt.le)
    h.hc.le
  exact ⟨by linarith only [hl,mul_le_mul_of_nonneg_left haux (sq_nonneg b)],hu⟩

end Small
end Joint.Stage.Rows.Line

