module

public import Joint.Decision

@[expose] public section

/-!
# The finite two-source experiment

For each of the public archive, private history and blind check, the source
labels are fixed in advance. The table in the null constraint may use the
whole archive, but cannot use the blind check. The common test averages
the protocol's coins for each fixed triple of strings.
-/

noncomputable section
namespace Joint.Model

variable {X : Type*} {N : ℕ}

/-- Concatenate the two strings in source order, with `k` entries from each. -/
abbrev Sample (X : Type*) (k : ℕ) := Fin (2 * k) → X

/-- The mass of a labelled sample, including the empty sample. -/
def sample (p q : X → ℝ) (k : ℕ) (x : Sample X k) : ℝ :=
  ∏ j, if j.val < k then p (x j) else q (x j)

/-- Total variation on a finite alphabet. -/
def dist [Fintype X] (p q : X → ℝ) : ℝ := (∑ i, |p i - q i|) / 2

/-- Exact fixed-budget test formulation. All distributions share a single
test. Each fixed null is protected against every archive-dependent report. -/
def Feasible (n h m t : ℕ) (ε : ℝ) : Prop :=
  ∃ f : Sample (Fin n) h × Sample (Fin n) m × Sample (Fin n) t → ℝ,
    Test f ∧
    (∀ p : Fin n → ℝ, Law p →
      Decision.TableSound (sample p p h) (fun _ => sample p p t) f (1/3)) ∧
    (∀ p q : Fin n → ℝ, Law p → Law q → ε ≤ dist p q →
      2/3 ≤ accept (outer (sample p q h) (outer (sample p q m) (sample p q t))) f)

/-- Each index labels a pair of letters. -/
abbrev Letter (N : ℕ) := Fin N × Bool

/-- Interchange the letters within each pair. -/
def flip (x : Letter N) : Letter N := (x.1, !x.2)

/-- Restricted experiment after interchanging the second source's letters.
Each of the three observed strings now has a single i.i.d. law. -/
def Paired (N h m t : ℕ) (ε : ℝ) : Prop :=
  ∃ f : Sample (Letter N) h × Sample (Letter N) m × Sample (Letter N) t → ℝ,
    Test f ∧
    (∀ p : Letter N → ℝ, Law p → (∀ i, p (flip i) = p i) →
      Decision.TableSound (tensor p (2*h)) (fun _ => tensor p (2*t)) f (1/3)) ∧
    (∀ p : Letter N → ℝ, Law p → ε ≤ dist p (fun i => p (flip i)) →
      2/3 ≤ accept (outer (tensor p (2*h)) (outer (tensor p (2*m)) (tensor p (2*t)))) f)

end Joint.Model
