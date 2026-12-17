module

public import Joint.RowScale

@[expose] public section

/-!
# Early and late regions for an arbitrary schedule

Split at the last position at which the prefix together with the whole
trusted budget is small. Splitting a group of 64 poses no problem.
If R=0 every column is late by convention.
-/
noncomputable section
namespace Joint.Stage.Rows.Grid
open Draw
variable {N n R M : ℕ} {b : ℝ} {S : Plan R M} {a : ℝ → Bool}

def line (N : ℕ) (S : Plan R M) (a : ℝ → Bool) : Line (Draw.size R M) where
  auth := certified S
  early := fun i => if R = 0 then false else first R N i
  active := fun i => a (locate S i)
  initial := by
    intro i j hij hj
    by_cases hr : R = 0
    · simp [hr] at hj
    rw [ite_eq_right hr,first_iff] at hj ⊢
    apply le_trans _ hj
    apply mul_le_mul_of_nonneg_right
    · have h : (i.val:ℝ) ≤ j.val := by exact_mod_cast hij.le
      linarith only [h]
    · unfold baseRate; positivity

theorem line_auth (N : ℕ) (S : Plan R M) (a : ℝ → Bool) : (line N S a).auth = certified S := rfl

theorem slot_paid (N : ℕ) (S : Plan R M) (a : ℝ → Bool) (i : Fin R) (z : Fin 64) :
    (line N S a).enabled (slot S i z) =
      ((line N S a).early (slot S i z) && a (length S i)) := by
  simp [Line.enabled,line,certified_slot,locate_slot]

theorem early_iff (i : Fin R) (z : Fin 64) :
    (line N S a).early (slot S i z) = true ↔
      (((slot S i z).val:ℝ)+1+64*R)*baseRate N ≤ 1/100 := by
  have hr : R ≠ 0 := by have := i.isLt; omega
  unfold line
  simp only [ite_eq_right hr,first_iff]

theorem big_N (he : ∃ i, (line N S a).early i = true) : 1000 ≤ N := by
  obtain ⟨i,hi⟩ := he
  have hR : R ≠ 0 := by intro h; simp [line,h] at hi
  simp only [line,ite_eq_right hR,first_iff,baseRate] at hi
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hi
  have hR' : 1 ≤ (R:ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  exact_mod_cast (show (1000:ℝ) ≤ N by linarith only [hi,hR',Nat.cast_nonneg (α := ℝ) i.val])

theorem line_small (hp : Pairs n N) (hb : 0 < b) (hb' : b ≤ 1/2)
    (he : ∃ i, (line N S a).early i = true) : (line N S a).Small (baseRate N) b := by
  have hn : 1000 ≤ (N:ℝ) := by exact_mod_cast big_N he
  refine ⟨hp.rate.1,?_,hb,hb',?_⟩
  · rw [baseRate,div_le_iff₀ (by positivity)]
    linarith only [hn]
  let D := line N S a
  let u := Finset.univ.filter fun j => D.early j = true
  have hu : u.Nonempty := by
    obtain ⟨i,hi⟩ := he
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image u Fin.val hu
  have hei : D.early i = true := (Finset.mem_filter.mp hi).2
  have hR : R ≠ 0 := by intro h; simp [D,line,h] at hei
  simp only [D,line,ite_eq_right hR,first_iff] at hei
  have hbound : (occasions D.watch (Draw.size R M):ℝ) ≤
      ∑ j, ((if j ≤ i then (1:ℝ) else 0) + (if certified S j then (1:ℝ) else 0)) := by
    rw [occasions,past_end,Nat.cast_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : D.early j = true
    · have hj' : j ≤ i := hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
      cases certified S j <;> simp [Line.watch,hj,hj']
    · have hout : D.auth j = certified S j := rfl
      cases h₁ : certified S j <;> by_cases hji : j ≤ i <;>
        simp [Line.watch,hj,hout,h₁,hji]
  rw [Finset.sum_add_distrib,prefix_count,certified_count] at hbound
  exact (mul_le_mul_of_nonneg_right hbound hp.rate.1.le).trans hei

theorem low_length (hp : Pairs n N) {i : Fin R} {z : Fin 64}
    (he : (line N S a).early (slot S i z) = true) :
    length S i / n ≤ 1/6400 ∧ 192 * length S i / N ≤ 1 := by
  have hh := (mul_le_mul_of_nonneg_right (position_bounds S i z).2.1 hp.rate.1.le).trans
    ((early_iff _ _).mp he)
  have hk := (length_bounds S i).1
  have hl := mul_le_mul_of_nonneg_left hp.lower (zero_le_one.trans hk)
  have hm : 1/(N:ℝ) ≤ 2*baseRate N := by
    rw [baseRate,← mul_div_assoc,div_le_div_iff₀ hp.posN (by positivity)]
    linarith only [show 1 ≤ (N:ℝ) by exact_mod_cast hp.pos]
  have hl' := mul_le_mul_of_nonneg_left hm (zero_le_one.trans hk)
  rw [← mul_div_assoc,mul_one] at hl hl'
  rw [mul_div_assoc 192]
  constructor <;> linarith only [hh,hl,hl']

theorem high_length (hp : Pairs n N) {i : Fin R} {z : Fin 64}
    (he : (line N S a).early (slot S i z) ≠ true) : 1/38400 ≤ length S i / n := by
  have hh := lt_of_not_ge (mt (early_iff _ _).mpr he)
  have h₁ := mul_le_mul_of_nonneg_right (position_bounds S i z).2.2 hp.rate.1.le
  have h₂ := mul_le_mul_of_nonneg_left hp.upper (zero_le_one.trans (length_bounds S i).1)
  rw [show length S i * (2/n) = 2*(length S i/n) by ring] at h₂
  linarith only [hh,h₁,h₂]

end Joint.Stage.Rows.Grid
#print axioms Joint.Stage.Rows.Grid.line_small
