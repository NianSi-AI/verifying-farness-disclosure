module

public import Joint.DrawArray
public import Joint.RowMixture

@[expose] public section

/-!
# Input feasibility and an output test gap

The two hypotheses of the input table carry the same nonzero-level
budget. A gap is witnessed by one bounded test on the full row product.
-/

noncomputable section
namespace Joint.Stage.Draw
open Online Rows
variable {R M : ℕ}

def Works (S : Plan R M) (s n : ℕ) (ε : ℝ) :=
  ∃ f : Trials (Fin n) M → Trials (Fin n) R → ℝ, (∀ u, Test (f u)) ∧
    (∀ p : Fin n → ℝ, Law p → Model.Levels s p p →
       ∀ a, Causal S a → accept (data p p R) (fun x => f (a x) x) ≤ 1/3) ∧
    (∀ p q : Fin n → ℝ, Law p → Law q → Model.Levels s p q →
       ε ≤ Model.dist p q → 2/3 ≤ accept (data p q M) (fun u => accept (data p q R) (f u)))

def Gap (N : ℕ) {T : ℕ} (p q : Trace T → ℝ) :=
  Law p ∧ Law q ∧ ∃ G : (Fin N → Trace T) → ℝ, Test G ∧
    1/5 ≤ accept (tensor p N) G - accept (tensor q N) G

end Joint.Stage.Draw

#print axioms Joint.Stage.Draw.Works
#print axioms Joint.Stage.Draw.Gap
