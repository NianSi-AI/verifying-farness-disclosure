module

public import Joint.RowLive

@[expose] public section

/-!
# The two null subtypes before any switch

The trusted distribution of a subtype never changes. Only a private
observation in the early part with no preceding hit is adjusted.
-/
noncomputable section
namespace Joint.Stage.Rows.Line
variable {T : ℕ} {c b : ℝ} (D : Line T)

def reality (c b : ℝ) (v : Bool) := fair (if v then inflated c b else 0)

def original (c b : ℝ) (v : Bool) : Kernel Entry T :=
  fun i x => if D.auth i then reality c b v
    else if D.early i && seen i.val x == 0 then
      fair (if v then c/D.emptyWeight c b i.val else 0)
    else honest T c b i x

def incoming (c b : ℝ) : Kernel Entry T :=
  fun i x => if D.auth i then fair (D.live c b i.val x * inflated c b)
    else honest T c b i x

theorem original_pred (c b : ℝ) (v : Bool) : Predictable (D.original c b v) := by
  intro i x y e
  unfold original honest
  rw [seen_before _ x y e,posterior_before _ _ x y e]

theorem incoming_pred (c b : ℝ) : Predictable (D.incoming c b) := by
  intro i x y e
  unfold incoming honest
  rw [D.live_before _ _ _ x y e,posterior_before _ _ x y e]

namespace Small
variable {D} (h : D.Small c b)
include h

theorem real_law (v : Bool) : Law (reality c b v) := by
  cases v
  · exact fair_law le_rfl zero_le_one
  · exact fair_law h.inflate.1.le h.inflate.2.2.le

theorem weight_pos {r : ℕ} (hr : r ≤ T) : 0 < D.emptyWeight c b r := by
  linarith only [(h.weight_range hr).1]

theorem scaled_rate (i : Fin T) :
    0 ≤ c/D.emptyWeight c b i.val ∧ c/D.emptyWeight c b i.val ≤ 2*c := by
  have hp := h.weight_pos i.isLt.le
  exact ⟨div_nonneg h.hc.le hp.le,(div_le_iff₀ hp).mpr (by
    linarith only [mul_le_mul_of_nonneg_left (h.weight_range i.isLt.le).1 h.hc.le,h.hc])⟩

theorem original_valid (v : Bool) : Valid (D.original c b v) := by
  refine ⟨D.original_pred c b v,?_⟩
  intro i x
  unfold original
  split
  · exact h.real_law v
  · split
    · cases v
      · exact fair_law le_rfl zero_le_one
      · exact fair_law (h.scaled_rate i).1 (show c/D.emptyWeight c b i.val ≤ 1 by linarith only [(h.scaled_rate i).2,h.hc'])
    · exact (honest_valid h.hc.le h.low.le h.weak).2 _ _

theorem incoming_valid : Valid (D.incoming c b) := by
  refine ⟨D.incoming_pred _ _,?_⟩
  intro i x
  unfold incoming
  split
  · have ha := h.live_range i.isLt.le x
    exact fair_law (mul_nonneg (by linarith only [ha.1]) h.inflate.1.le)
      ((mul_le_of_le_one_left h.inflate.1.le ha.2).trans h.inflate.2.2.le)
  · exact (honest_valid h.hc.le h.low.le h.weak).2 _ _

end Small

def Balanced (a a' p q k : ℝ) : Prop := a*p=k*a' ∧ (1-a)*q=k*(1-a')

theorem balanced_same (a p : ℝ) : Balanced a a p p p := by
  unfold Balanced
  constructor <;> ring

theorem balanced_certain (p q : ℝ) : Balanced 1 1 p q p := by
  simp [Balanced,mul_comm]

theorem balanced_hit (a q : ℝ) (z : Bool) :
    Balanced a 1 (fair q (some z)) (fair 0 (some z)) (fair (a*q) (some z)) := by
  simp only [Balanced,fair_hit]
  constructor <;> ring

theorem balanced_miss {G H z q : ℝ} (hg : 0 < G) (hh : 0 < H)
    (he : H=G-(G-z)*q) :
    Balanced ((G-z)/G) ((H-z)/H) (1-q) 1 (1-(G-z)/G*q) := by
  unfold Balanced
  constructor <;> field_simp <;> rw [he] <;> ring

theorem balanced_trial {G H z q : ℝ} (hg : 0 < G) (hh : 0 < H)
    (he : H=G-(G-z)*q) (y : Entry) :
    Balanced ((G-z)/G) (if y=none then (H-z)/H else 1)
      (fair q y) (fair 0 y) (fair ((G-z)/G*q) y) := by
  cases y with
  | none =>
    rw [ite_eq_left rfl,show fair 0 none = 1 by norm_num [fair,trial]]
    exact balanced_miss hg hh he
  | some z =>
    rw [ite_eq_right (by simp)]
    exact balanced_hit _ _ _

end Joint.Stage.Rows.Line
