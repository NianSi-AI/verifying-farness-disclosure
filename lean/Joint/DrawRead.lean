module

public import Joint.DrawKernel

@[expose] public section

/-!
# Reading one usable label from a column

A success indicator is observable from each column. Conditional on success
two fixed maps can push the label law to two arbitrary target laws.
No inverse maps, positivity of individual atoms or agreement between the
target laws are assumed.
-/

noncomputable section
namespace Joint.Stage.Draw
open Online Decision
open scoped Classical

variable {A X Y : Type} {R M t : ℕ}

/-- Consecutive groups of 64 columns. -/
abbrev Tape (A : Type) (t : ℕ) := Fin (64*t) → A

/-- Only the report positions committed at the current release are constrained. -/
def CausalTape (S : Plan R M) (a : Tape A R → Tape A M) :=
  ∀ (i : Fin R) (x y : Tape A R), (∀ j, j.val < 64*i.val → x j = y j) →
    ∀ j : Fin (64*M), j.val < 64*S.H i → a x j = a y j

/-- Joint masses of success and each extracted label. -/
def Reads (read : A → Option Y) (w : A → ℝ) (r : Y → ℝ) :=
  ∃ c : ℝ, 1/5 ≤ c ∧ ∀ y, accept w (fun a => if read a = some y then 1 else 0) = c*r y

/-- A deterministic pushforward of the conditional label law. -/
def Sends (g : Y → X) (r : Y → ℝ) (p : X → ℝ) :=
  ∀ f : X → ℝ, accept r (fun y => f (g y)) = accept p f

def mark (read : A → Option Y) (a : A) : Bool := (read a).isSome

def marks (read : A → Option Y) (a : Tape A t) : Tape Bool t := fun i => mark read (a i)

def value [Nonempty Y] (read : A → Option Y) (a : A) : Y :=
  (read a).getD (Classical.arbitrary Y)

/-- This is an unconditional identity. If success is certain, the zero-mass
failure branch uses the total posterior supplied by Decision.posterior. -/
theorem split_flags [Fintype A] {w : A → ℝ} (hw : Law w) (read : A → Option Y)
    (T : Tape Bool t → Tape A t → ℝ) :
    accept (tensor w (64*t)) (fun a => T (marks read a) a) =
      accept (tensor (extract w (mark read)) (64*t)) (fun b =>
        accept (independent fun i => posterior w (mark read) (b i)) (T b)) :=
  split_labels (v := tensor (extract w (mark read)) (64*t)) (fun _ : Fin (64*t) => hw) (fun _ => mark read)
    (fun i (b : Tape Bool t) => b i) (marks read) (fun _ _ h => h) (fun _ _ => rfl) (fun _ => rfl) T

variable [Fintype A] [Fintype Y] [Nonempty Y]
  {w : A → ℝ} {r : Y → ℝ} {p : X → ℝ}
  {read : A → Option Y} {g : Y → X}

/-- Integrate an arbitrary statistic of the success label before normalizing. -/
theorem Reads.weighted (hr : Law r) (h : Reads read w r) :
    1/5 ≤ extract w (mark read) true ∧
    ∀ f : Y → ℝ, accept w (fun a => point (mark read a) true * f (value read a)) =
      extract w (mark read) true * accept r f := by
  obtain ⟨c,hc,hy⟩ := h
  have e (f : Y → ℝ) :
      accept w (fun a => point (mark read a) true * f (value read a)) = c * accept r f := by
    have hd (a : A) : point (mark read a) true * f (value read a) =
        ∑ y, (if read a = some y then (1:ℝ) else 0) * f y := by
      cases ha : read a <;> simp [mark,value,ha,point,ite_mul]
    simp only [hd,accept,tsum_fintype,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [← Finset.sum_mul]
    exact congrArg (· * f y) (by simpa only [accept,tsum_fintype] using hy y)
  have he : extract w (mark read) true = c := by
    simpa only [extract,mixture,mul_one,accept_const hr] using e (fun _ => 1)
  rw [he]
  exact ⟨hc,e⟩

/-- Pulling a success column through the given deterministic map produces
the required law, even when many labels have the same image. -/
theorem Reads.conditional (hw : Law w) (hr : Law r) (h : Reads read w r)
    (hg : Sends g r p) (f : X → ℝ) :
    accept (posterior w (mark read) true) (fun a => f (g (value read a))) = accept p f := by
  obtain ⟨hc,he⟩ := h.weighted hr
  apply mul_left_cancel₀ (show extract w (mark read) true ≠ 0 by linarith only [hc])
  rw [← hg f, ← he (fun y => f (g y))]
  simp only [accept,tsum_fintype,Finset.mul_sum,← mul_assoc,posterior_recovers hw]

theorem Reads.project [Fintype X] (hw : Law w) (hr : Law r) (h : Reads read w r)
    (hg : Sends g r p) (x : X) :
    extract (posterior w (mark read) true) (fun a => some (g (value read a))) (some x) = p x := by
  have e := h.conditional hw hr hg (fun z => point (some z) (some x))
  simpa [extract,mixture,point,accept,tsum_fintype,mul_ite] using e

end Joint.Stage.Draw

#print axioms Joint.Stage.Draw.split_flags
#print axioms Joint.Stage.Draw.Reads.conditional
