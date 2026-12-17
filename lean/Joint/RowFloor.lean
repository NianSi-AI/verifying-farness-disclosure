module

public import Joint.RowSelect

@[expose] public section

/-!
# A deterministic lower bound at single-hit prefixes

The mean increment at a selected time is negative. For the linear
term in the squared error it is enough to control the likelihood ratio
from below on the prefix with exactly one hit.
-/
noncomputable section
namespace Joint.Stage.Rows.Line.Small
variable {T : ℕ} {c b : ℝ} {D : Line T} (h : D.Small c b)
include h

theorem before_hit (i : Fin T) (he : D.early i = true) {x : Trace T} (hk : seen i.val x = 0) :
    D.multiplier c b i x none ≥ 1 ∧ ∀ z, z ≠ none →
        D.multiplier c b i x z ≥ 1-3*b^2*((i.val:ℝ)*c) := by
  obtain ⟨hl,hu⟩ := h.initial_excess i he hk
  have hc := h.hc
  have hp : 0 ≤ 3*b^2*((i.val:ℝ)*c) := by positivity
  unfold multiplier increment
  cases ht : D.auth i
  · simp only [Bool.false_eq_true,ite_false,add_zero,ge_iff_le,le_refl,true_and]
    exact fun _ _ => sub_le_self _ hp
  rw [ite_eq_left rfl]
  have ha : D.target b i x = 0 := by
    simp [target,he,hk,(post_initial h.weak i.isLt.le x).1 hk]
  have hs : D.selected i x = false := by simp [selected,hk]
  rw [ha,hs]
  constructor
  · rw [changeAt]
    exact le_add_of_nonneg_right
      (div_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hc.le hu))
        (sub_nonneg.mpr h.low.le))
  · rintro (_|z) hz
    · exact (hz rfl).elim
    · simp [changeAt]
      linarith only [hl]

theorem one_miss (i : Fin T) (he : D.early i = true) {x : Trace T} (hk : seen i.val x = 1) :
    D.multiplier c b i x none ≥ 1-2*b^2*c := by
  have hc := h.hc
  unfold multiplier increment
  cases ht : D.auth i
  · simp only [Bool.false_eq_true,ite_false,add_zero,ge_iff_le]
    exact sub_le_self _ (by positivity)
  rw [ite_eq_left rfl,changeAt,D.excess_seen _ _ he (by omega : seen i.val x ≠ 0)]
  have h₀ : -(2*b^2*c) ≤ -(c*b^2)/(1-c) := by
    rw [le_div_iff₀ (sub_pos.mpr h.low)]
    linarith only [mul_nonneg (mul_nonneg (sq_nonneg b) hc.le)
      (show 0 ≤ 1-2*c by linarith only [h.hc'])]
  linarith only [h₀]

theorem density_floor {r : ℕ} (hr : r ≤ T)
    (he : ∀ i : Fin T, i.val < r → D.early i = true) (x : Trace T) :
    (seen r x = 0 → 1 ≤ D.density c b r x) ∧
    (seen r x = 1 → 1-3*b^2*((r:ℝ)*c) ≤ D.density c b r x) := by
  induction r with
  | zero => simp [density]
  | succ r ih =>
    let i : Fin T := ⟨r,hr⟩
    have hi := he i (Nat.lt_succ_self _)
    obtain ⟨h₀,h₁⟩ := ih (Nat.le_of_succ_le hr) (fun j hj => he j (Nat.lt_succ_of_lt hj))
    have hc := h.hc
    have hpos : 0 ≤ 3*b^2*c := by positivity
    rw [show r+1 = i.val+1 from rfl,seen_step]
    have hval : D.density c b (i.val+1) x =
        D.density c b r x * D.multiplier c b i x (x i) := run_step _ i _
    rw [hval]
    constructor
    · intro he'
      have hn : x i = none := by
        cases e : x i with
        | none => rfl
        | some z => simp [e,hits] at he'
      have hk : seen i.val x = 0 := Nat.eq_zero_of_add_eq_zero_right he'
      rw [hn]
      exact one_le_mul_of_one_le_of_one_le (h₀ hk) (h.before_hit i hi hk).1
    · intro he'
      have hl := h.multiplier_nonneg i x (x i)
      have hs : 1-3*b^2*((i.val.succ:ℝ)*c) =
          1-3*b^2*((r:ℝ)*c)-3*b^2*c := by
        simp only [i,Nat.cast_succ]
        ring
      rw [hs]
      by_cases hn : x i = none
      · rw [hn] at he' hl ⊢
        have hk : seen i.val x = 1 := by simpa [hits] using he'
        apply le_trans _ (mul_le_mul_of_nonneg_right (h₁ hk) hl)
        have hₘ := h.one_miss i hi hk
        have hr' : 0 ≤ 1-3*b^2*((r:ℝ)*c) := by
          have hs' := h.early_small i hi
          change ((r:ℝ)+1)*c ≤ _ at hs'
          linarith only [h.bound, mul_le_mul_of_nonneg_left
            (show (r:ℝ)*c ≤ 1/100 by linarith only [hc,hs']) (sq_nonneg b)]
        apply le_trans _ (mul_le_mul_of_nonneg_left hₘ hr')
        linarith only [hpos,show 0 ≤ b^4*r*c^2 by positivity]
      · have hk : seen i.val x = 0 := by
          have hx : hits (x i) = 1 := by cases e : x i <;> simp_all only [hits,not_true_eq_false]
          omega
        have hm := (h.before_hit i hi hk).2 (x i) hn
        apply le_trans _ (le_mul_of_one_le_left hl (h₀ hk))
        exact (sub_le_self _ hpos).trans hm

end Joint.Stage.Rows.Line.Small
#print axioms Joint.Stage.Rows.Line.Small.density_floor
