module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
Real mass functions. A charge bounds a signed squared density, with an
explicit nonnegative summable envelope. It is valid even at zero mass.
-/
noncomputable section
namespace Joint
variable {α β : Type*}

/-- A probability law in counting coordinates. -/
def Law (p : α → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ HasSum p 1

/-- An upper bound for a weighted squared norm. The first argument can be signed. -/
def Charge (f q : α → ℝ) (c : ℝ) : Prop :=
  ∃ w : α → ℝ, (∀ i, 0 ≤ w i) ∧ Summable w ∧ (∑' i, w i) ≤ c ∧
    ∀ i, (f i) ^ 2 ≤ q i * w i

/-- Independent product, also useful for signed and unnormalized factors. -/
def outer (p : α → ℝ) (q : β → ℝ) (i : α × β) : ℝ := p i.1 * q i.2

/-- Identically distributed independent copies, including the empty product. -/
def tensor (p : α → ℝ) (n : ℕ) (x : Fin n → α) : ℝ := ∏ j, p (x j)

/-- Randomized binary decision. -/
def Test (f : α → ℝ) : Prop := ∀ x, 0 ≤ f x ∧ f x ≤ 1

/-- Expected confirmation probability. -/
def accept (p f : α → ℝ) : ℝ := ∑' i, p i * f i

end Joint
