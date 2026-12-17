module

public import Joint.DrawLoss

@[expose] public section

/-!
# A common test on the two tapes

Column laws and letter laws are quantified after the test. The null
simulation allows two distinct marginals and the original test can read
all M private pairs, even positions never committed during the releases.
The representation of the target law unfolds Stage.data to work on any
finite alphabet.
-/

noncomputable section
namespace Joint.Stage.Draw

variable {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y] [Nonempty Y] {R M : ℕ}

/-- Transfer from paired experiments to partially readable column tapes,
uniformly in the compatible laws, including either empty tape. -/
theorem transfer (S : Plan R M) (read : A → Option Y) (g h : Y → X)
    (f : Trials X M → Trials X R → ℝ) (hf : ∀ u, Test (f u)) :
    ∃ F : Tape A M → Tape A R → ℝ, (∀ u, Test (F u)) ∧
      ∀ (w : A → ℝ) (r : Y → ℝ) (p q : X → ℝ), Law w → Law r → Law p → Law q →
        Reads read w r → Sends g r p → Sends h r q →
        (2/3 ≤ accept (tensor (outer p q) M) (fun u => accept (tensor (outer p q) R) (f u)) →
          13/20 ≤ accept (tensor w (64*M)) (fun u => accept (tensor w (64*R)) (F u))) ∧
        ((∀ a, Causal S a → accept (tensor (outer p q) R) (fun x => f (a x) x) ≤ 1/3) →
          ∀ a, CausalTape S a → accept (tensor w (64*R)) (fun x => F (a x) x) ≤ 7/20) := by
  refine ⟨lifted read g h f,lifted_test read g h hf,?_⟩
  intro w r p q hw hr hp hq hs hg hh
  constructor
  · intro hc
    refine le_trans ?_ (honest_loss hw hr hp hq hs hg hh hf)
    linarith only [hc]
  · intro hn a ha
    exact (sound_loss hw hr hs hg hh hf (by norm_num) hn ha).trans (by norm_num)

end Joint.Stage.Draw

#print axioms Joint.Stage.Draw.transfer
