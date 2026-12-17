module

public import Joint.RowLottery

@[expose] public section

/-!
# A product majorant for a routed prefix

On the switched submeasure the first hit and the pivot are the only
hits through the pivot position. Keeping their locations but forgetting
their directions makes the square-integrable majorant a product law
with two exceptional factors.
-/
noncomputable section
namespace Joint.Stage.Rows
variable {T : ℕ} {c b : ℝ} {J : Type}
open scoped Classical

theorem unique_earlier {x : Trace T} {l : Fin T} (h : seen l.val x = 1) :
    ∃ r ∈ past T l.val, x r ≠ none ∧ ∀ i, i < l → i ≠ r → x i = none := by
  unfold seen at h
  obtain ⟨r,hr,hh⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
  refine ⟨r,hr,fun h' => hh (by rw [h']; rfl),?_⟩
  have hk : hits (x r) = 1 := by
    cases e : x r
    · exact (hh (by rw [e]; rfl)).elim
    · rfl
  have he := Finset.add_sum_erase _ (fun i => hits (x i)) hr
  rw [h,hk] at he
  have hv : ∑ i ∈ (past T l.val).erase r, hits (x i) = 0 := by omega
  intro i hi hne
  have hm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Nat.zero_le (hits (x i)))).mp hv i
    (Finset.mem_erase.mpr ⟨hne,mem_past.mpr hi⟩)
  cases e : x i
  · rfl
  · simp [e,hits] at hm

theorem atom_le_one {A : Type} [Fintype A] {p : A → ℝ} (hp : Law p) (z : A) : p z ≤ 1 :=
  (Finset.single_le_sum (f := p) (fun i _ => hp.1 i) (Finset.mem_univ z)).trans_eq
    (Decision.mass hp)

def hitOnly (c : ℝ) (z : Entry) : ℝ := if z = none then 0 else c
def missOnly (z : Entry) : ℝ := if z = none then 1 else 0

namespace Line
variable (D : Line T)

def cover (c b y : ℝ) (r l i : Fin T) :=
  if l < i then D.continuation c b y true i
  else if i=r ∨ i=l then hitOnly c
  else missOnly

def maskPath (T : ℕ) (y : ℝ) := tensor (fair (chance y)) T

def exposure (l i : Fin T) : ℝ := if i ≤ l ∨ D.auth i = true then 1 else 0

def span (l : Fin T) : ℝ := ∑ i, D.exposure l i

theorem mask_path_law {y : ℝ} (hy : 0 ≤ y) : Law (maskPath T y) :=
  tensor_law (fair_law (chance_bounds hy).1 (chance_bounds hy).2.le) T

theorem mask_path_pos {y : ℝ} (hy : 0 < y) (x : Trace T) : 0 < maskPath T y x :=
  by
    unfold maskPath tensor
    exact Finset.prod_pos fun i _ => fair_pos (chance_pos hy) (chance_bounds hy.le).2 (x i)

namespace Small
variable {D} (h : D.Small c b)
include h

theorem original_hit (i : Fin T) (x : Trace T) (z : Bool) :
    D.original c b true i x (some z) ≤ c := by
  unfold original
  split
  · simp only [reality,ite_true,fair_hit]
    linarith only [h.inflate.2.1]
  split
  · simp only [ite_true,fair_hit]
    linarith only [(h.scaled_rate i).2]
  have hm := post_bias h.weak i.val x
  have hd := abs_lt.mp hm
  unfold honest
  cases z <;> simp only [trial] <;> nlinarith only [h.hc,hd.1,hd.2]

theorem cover_nn {y : ℝ} (hy : 0 ≤ y) (r l i : Fin T) (z : Entry) :
    0 ≤ D.cover c b y r l i z := by
  unfold cover
  split
  · exact (h.continuation_law hy true i).1 z
  · split
    · unfold hitOnly; split <;> first | exact h.hc.le | rfl
    · unfold missOnly; split <;> norm_num

theorem cover_point {y : ℝ} (hy : 0 ≤ y) {l : Fin T} {x : Trace T}
    (hp : D.pivot b l x) {r : Fin T} (hr : x r ≠ none)
    (he : ∀ i, i < l → i ≠ r → x i = none) (i : Fin T) :
    0 ≤ D.changed c b y true l i x (x i) ∧
    D.changed c b y true l i x (x i) ≤ D.cover c b y r l i (x i) := by
  unfold changed cover
  split
  · exact ⟨(h.continuation_law hy true i).1 _,le_rfl⟩
  next hle =>
    refine ⟨((h.original_valid true).2 i x).1 _,?_⟩
    split
    next hhit =>
      have hn : x i ≠ none := by
        rcases hhit with rfl|rfl
        · exact hr
        · exact hp.2.1
      rw [hitOnly,ite_eq_right hn]
      cases ez : x i
      · exact (hn ez).elim
      · exact h.original_hit _ _ _
    next hn =>
      have hh : x i = none := he i (lt_of_le_of_ne (le_of_not_gt hle)
        (fun hi => hn (.inr hi))) (fun hi => hn (.inl hi))
      rw [missOnly,ite_eq_left hh]
      exact atom_le_one ((h.original_valid true).2 _ _) _

theorem changed_sq {y : ℝ} (hy : 0 ≤ y) {l : Fin T} {x : Trace T}
    (hp : D.pivot b l x) {r : Fin T} (hr : x r ≠ none)
    (he : ∀ i, i < l → i ≠ r → x i = none) :
    (product (D.changed c b y true l) x)^2 ≤ (∏ i, D.cover c b y r l i (x i))^2 := by
  apply pow_le_pow_left₀
  · exact Finset.prod_nonneg fun i _ => (h.cover_point hy hp hr he i).1
  · exact Finset.prod_le_prod₀ (fun i _ => (h.cover_point hy hp hr he i).1)
      (fun i _ => (h.cover_point hy hp hr he i).2)

end Small
end Line
end Joint.Stage.Rows
