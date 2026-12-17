module

public import Joint.DrawSlots

@[expose] public section

/-!
# Deterministic replay of a row strategy

Table entries are indexed by time and by the strict prefix, padded with
empty entries. A trusted time simply copies its raw input. Existence and
uniqueness of a complete output follow by successively fixing a longer
prefix. These are pathwise results, independent of all probability laws.
-/

noncomputable section
namespace Joint.Stage.Draw
open Rows Decision
open scoped Classical
variable {T : ℕ}

abbrev Script (T : ℕ) := Fin T → Trace T → Entry

/-- A canonical representative of a history before the current column. -/
def cut (j : Fin T) (x : Trace T) : Trace T :=
  fun k => if k < j then x k else none

theorem cut_eq (j : Fin T) {x y : Trace T} (hx : ∀ k, k < j → x k = y k) :
    cut j x = cut j y := by
  funext k
  unfold cut
  split
  next h => exact hx k h
  · rfl

theorem cut_kernel {a : Kernel Entry T} (ha : Predictable a) (j : Fin T) (x : Trace T) :
    a j (cut j x) = a j x :=
  ha j _ _ fun _ hk => ite_eq_left hk

/-- The raw inputs at private times can be arbitrary. -/
def response (D : Line T) (s : Script T) (z : Trace T) (j : Fin T) (x : Trace T) : Entry :=
  if D.auth j then z j else s j (cut j x)

theorem response_pred (D : Line T) (s : Script T) (z : Trace T) :
    Predictable (response D s z) := by
  intro j x y he
  rw [response,response,cut_eq j he]

/-- No future entry is needed to fill the next coordinate. -/
theorem response_exists (D : Line T) (s : Script T) (z : Trace T) :
    ∃ x : Trace T, ∀ j, response D s z j x = x j := by
  have partial_run (n : ℕ) :
      ∃ x : Trace T, ∀ j, j.val < n → response D s z j x = x j := by
    induction n with
    | zero => exact ⟨fun _ => none,fun _ h => by omega⟩
    | succ n ih =>
      obtain ⟨x,hx⟩ := ih
      let y : Trace T := fun k => if k.val = n then response D s z k x else x k
      refine ⟨y,fun j hj => ?_⟩
      have h (k : Fin T) (hk : k < j) : y k = x k := ite_eq_right (by omega)
      rw [response_pred D s z j y x h]
      by_cases he : j.val = n
      · exact (ite_eq_left he).symm
      · exact (hx j (by omega)).trans (ite_eq_right he).symm
  obtain ⟨x,hx⟩ := partial_run T
  exact ⟨x, fun j => hx j j.isLt⟩

def replay (D : Line T) (s : Script T) (z : Trace T) : Trace T :=
  Classical.choose (response_exists D s z)

theorem replay_eq (D : Line T) (s : Script T) (z : Trace T) (j : Fin T) :
    response D s z j (replay D s z) = replay D s z j :=
  Classical.choose_spec (response_exists D s z) j

theorem replay_auth (D : Line T) (s : Script T) (z : Trace T) {j : Fin T}
    (hj : D.auth j = true) : replay D s z j = z j := by
  rw [← replay_eq,response,ite_eq_left hj]

/-- Two solutions agree wherever their trusted inputs have agreed so far. -/
theorem solution_prefix {D : Line T} {s : Script T} {z z' x y : Trace T}
    (hx : ∀ j, response D s z j x = x j) (hy : ∀ j, response D s z' j y = y j)
    (n : ℕ) (hz : ∀ j, j.val < n → D.auth j = true → z j = z' j) :
    ∀ j : Fin T, j.val < n → x j = y j := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    have he : ∀ k, k < j → x k = y k :=
      fun k hk => ih (fun t ht => hz t (by omega)) k (by omega)
    rw [← hx j,← hy j,response_pred D s z j x y he,response,response]
    split
    next h => exact hz j hj h
    · rfl

theorem replay_prefix (D : Line T) (s : Script T) {z z' : Trace T}
    (n : ℕ) (hz : ∀ j, j.val < n → z j = z' j) :
    ∀ j : Fin T, j.val < n → replay D s z j = replay D s z' j :=
  solution_prefix (replay_eq D s z) (replay_eq D s z') n fun j hj _ => hz j hj

/-- For a proposed output y, all table addresses in its atom event are
fixed by y itself. This lets the mass calculation use ordinary products. -/
theorem replay_atom (D : Line T) (s : Script T) (z y : Trace T) :
    point (replay D s z) y = ∏ j, point (response D s z j y) (y j) := by
  have h : replay D s z = y ↔ (fun j => response D s z j y) = y := by
    constructor
    · rintro rfl
      exact funext (replay_eq D s z)
    · intro he
      funext j
      exact solution_prefix (replay_eq D s z) (congrFun he) T (fun _ _ _ => rfl) j j.isLt
  rw [← point_independent (fun j => response D s z j y) y]
  by_cases he : replay D s z = y
  · simp only [point,ite_eq_left he,ite_eq_left (h.mp he)]
  · simp only [point,ite_eq_right he,ite_eq_right (mt h.mpr he)]

end Joint.Stage.Draw

#print axioms Joint.Stage.Draw.replay_prefix
#print axioms Joint.Stage.Draw.replay_atom
