module

public import Joint.RowSurvive
public import Joint.DrawKernel

@[expose] public section

/-!
# Predictable routing to a mask

One selector can be drawn for every time before the experiment.
The implementation sees the selector of a pivot only on subsequent
steps. A pivot, if any, is the unique second hit in its row.
-/
noncomputable section
namespace Joint.Stage.Rows.Line
open scoped Classical
variable {T : ℕ} {c b : ℝ} {J : Type} (D : Line T)

def enabled (i : Fin T) := D.auth i && D.early i && D.active i

def pivot (b : ℝ) (i : Fin T) (x : Trace T) := D.route b i x (x i)

def Authentic (w : Entry → ℝ) (a : Kernel Entry T) : Prop :=
  Valid a ∧ ∀ i, D.auth i = true → ∀ x, a i x = w

theorem pivot_hits {i : Fin T} {x : Trace T} (h : D.pivot b i x) :
    D.enabled i = true ∧ seen i.val x = 1 ∧ x i ≠ none ∧ seen (i.val+1) x = 2 := by
  obtain ⟨ht,he,ha,hk⟩ := (D.selected_iff _ _).mp h.1
  refine ⟨by simp [enabled,ht,he,ha],hk,h.2.1,?_⟩
  rw [seen_step,hk]
  cases e : x i
  · exact (h.2.1 e).elim
  · rfl

theorem pivot_unique {i j : Fin T} {x : Trace T} (hi : D.pivot b i x) (hj : D.pivot b j x) :
    i = j := by
  obtain ⟨_,hi₁,_,hi₂⟩ := D.pivot_hits hi
  obtain ⟨_,hj₁,_,hj₂⟩ := D.pivot_hits hj
  rcases lt_trichotomy i j with h|h|h
  · have := seen_mono x (show i.val+1 ≤ j.val from h)
    dsimp only at this
    omega
  · exact h
  · have := seen_mono x (show j.val+1 ≤ i.val from h)
    dsimp only at this
    omega

def chooseFrom (s : Fin T → Option J) (p : Fin T → Prop) :=
  if h : ∃ i, p i then s h.choose else none

def mode (b : ℝ) (s : Fin T → Option J) (i : Fin T) (x : Trace T) :=
  chooseFrom s (fun j => j < i ∧ D.pivot b j x)

theorem mode_pred (b : ℝ) (s : Fin T → Option J) : Predictable (D.mode b s) := by
  intro i x y e
  apply congrArg (chooseFrom s)
  funext j
  by_cases h : j < i
  · rw [pivot,pivot,e j h]
    have he := D.route_before b j (y j) x y (fun k hk => e k (lt_trans hk h))
    dsimp only at he
    rw [he]
  · simp [h]

theorem mode_none {b : ℝ} (s : Fin T → Option J) (i : Fin T) {x : Trace T}
    (hn : ∀ j, j < i → ¬D.pivot b j x) : D.mode b s i x = none := by
  unfold mode chooseFrom
  rw [dite_eq_right]
  exact fun ⟨j,hj,hp⟩ => hn j hj hp

theorem mode_pivot (s : Fin T → Option J) (i : Fin T) {l : Fin T} {x : Trace T}
    (hp : D.pivot b l x) : D.mode b s i x = if l < i then s l else none := by
  by_cases hl : l < i
  · have hex : ∃ j, j < i ∧ D.pivot b j x := ⟨l,hl,hp⟩
    rw [mode,chooseFrom,dite_eq_left hex,ite_eq_left hl]
    exact congrArg s (D.pivot_unique hex.choose_spec.2 hp)
  rw [ite_eq_right hl]
  apply D.mode_none
  rintro j hj h
  exact hl ((D.pivot_unique h hp) ▸ hj)

def continuation (c b y : ℝ) (v : Bool) (i : Fin T) : Entry → ℝ :=
  if D.auth i then reality c b v else fair (chance y)

def policyAt (c b : ℝ) (y : J → ℝ) (v : Bool) (s : Fin T → Option J) : Kernel Entry T :=
  fun i x => match D.mode b s i x with
    | none => D.original c b v i x
    | some j => D.continuation c b (y j) v i

def changed (c b y : ℝ) (v : Bool) (l : Fin T) : Kernel Entry T :=
  fun i x => if l < i then D.continuation c b y v i else D.original c b v i x

theorem policy_pred (c b : ℝ) (y : J → ℝ) (v : Bool) (s : Fin T → Option J) :
    Predictable (D.policyAt c b y v s) := by
  intro i x z e
  unfold policyAt
  rw [D.mode_pred b s i x z e,D.original_pred c b v i x z e]

namespace Small
variable {D} (h : D.Small c b)
include h

theorem continuation_law {y : ℝ} (hy : 0 ≤ y) (v : Bool) (i : Fin T) :
    Law (D.continuation c b y v i) := by
  unfold continuation
  split
  · exact h.real_law _
  · exact fair_law (chance_bounds hy).1 (chance_bounds hy).2.le

theorem policy_auth {y : J → ℝ} (hy : ∀ j, 0 ≤ y j) (v : Bool) (s : Fin T → Option J) :
    D.Authentic (reality c b v) (D.policyAt c b y v s) := by
  refine ⟨⟨D.policy_pred c b y v s,?_⟩,?_⟩
  · intro i x
    unfold policyAt
    split
    · exact (h.original_valid v).2 _ _
    · exact h.continuation_law (hy _) _ _
  · intro i ht x
    unfold policyAt
    split <;> simp [original,continuation,ht]

end Small

theorem policy_no_change (c b : ℝ) (y : J → ℝ) (v : Bool) (s : Fin T → Option J)
    {x : Trace T} (hn : ∀ l, ¬D.pivot b l x) :
    product (D.policyAt c b y v s) x = product (D.original c b v) x := by
  apply Finset.prod_congr rfl
  intro i _
  simp only [policyAt,D.mode_none s i (fun j _ => hn j)]

theorem policy_change (c : ℝ) (y : J → ℝ) (v : Bool) (s : Fin T → Option J)
    {l : Fin T} {x : Trace T} (hp : D.pivot b l x) :
    product (D.policyAt c b y v s) x =
      match s l with
      | none => product (D.original c b v) x
      | some j => product (D.changed c b (y j) v l) x := by
  cases hs : s l with
  | none =>
    apply Finset.prod_congr rfl
    intro i _
    simp [policyAt,D.mode_pivot s i hp,hs]
  | some j =>
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : l < i <;> simp [policyAt,D.mode_pivot s i hp,hs,changed,h]

end Joint.Stage.Rows.Line
#print axioms Joint.Stage.Rows.Line.Small.policy_auth
