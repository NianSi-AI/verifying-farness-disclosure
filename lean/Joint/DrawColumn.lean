module

public import Joint.DrawLetter

@[expose] public section

/-!
# Reduction from promised tests to independent Bernoulli columns

The signed-row embedding is fixed before the odds or biases are known.
On a good configuration the two embedded laws obey the same level
constraint, and both unused letters and zero rows are allowed.
-/

noncomputable section
namespace Joint.Stage.Draw
open Model Model.PairEmbedding
open scoped Classical

variable {N n R M s : ℕ} {ε : ℝ}

/-- A single column test, with the null guarantee against all causal tape
strategies and power for all good separated configurations. -/
theorem reduction (hN : 0 < N) (hn : 2*N ≤ n) (S : Plan R M)
    (f : Trials (Fin n) M → Trials (Fin n) R → ℝ) (hf : ∀ u, Test (f u))
    (hs : ∀ p : Fin n → ℝ, Law p → Model.Levels s p p →
       ∀ a, Causal S a → accept (data p p R) (fun x => f (a x) x) ≤ 1/3)
    (hp : ∀ p q : Fin n → ℝ, Law p → Law q → Model.Levels s p q →
       ε ≤ Model.dist p q → 2/3 ≤ accept (data p q M) (fun u => accept (data p q R) (f u))) :
    ∃ F : Tape (Column N) M → Tape (Column N) R → ℝ, (∀ u, Test (F u)) ∧
      (∀ u : Fin N → ℝ, Good s u → ∀ a, CausalTape S a →
        accept (tensor (columnLaw u (fun _ => 0)) (64*R)) (fun x => F (a x) x) ≤ 7/20) ∧
      (∀ u b : Fin N → ℝ, Good s u → (∀ i, |b i| ≤ 1) →
        ε * (∑ i, u i) ≤ ∑ i, u i*|b i| →
        13/20 ≤ accept (tensor (columnLaw u b) (64*M)) (fun v =>
          accept (tensor (columnLaw u b) (64*R)) (F v))) := by
  let : Nonempty (Letter N) := ⟨(⟨0,hN⟩,true)⟩
  have hcard : Fintype.card (Letter N) ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_fin,Nat.mul_comm]
    exact hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨F,hF,h⟩ := transfer S readColumn e (fun y => e (Model.flip y)) f hf
  refine ⟨F,hF,?_,?_⟩
  · intro u hu
    have hb : ∀ _ : Fin N, |(0:ℝ)| ≤ 1 := by intro; norm_num
    have hr := hu.letter_law hb
    have hg := sends_pad e (letterLaw u (fun _ => 0))
    have hh := sends_other e (letterLaw u (fun _ => 0))
    have hl := hu.levels (fun _ => 0)
    rw [zero_symmetric] at hh hl
    have h₀ := pad_law e hr
    exact (h _ _ _ _ (column_law hu.1 hb) hr h₀ h₀ (hu.reads _) hg hh).2
      (hs _ h₀ ((pad_levels_iff e _ _).mpr hl))
  · intro u b hu hb hd
    have hr := hu.letter_law hb
    have h₁ := pad_law e hr
    have h₂ := pad_law e (flip_law hr)
    refine (h _ _ _ _ (column_law hu.1 hb) hr h₁ h₂ (hu.reads _) (sends_pad e _)
      (sends_other e _)).1 (hp _ _ h₁ h₂ ((pad_levels_iff e _ _).mpr (hu.levels b)) ?_)
    rwa [pad_dist,hu.distance,le_div_iff₀ hu.total_pos]

end Joint.Stage.Draw

#print axioms Joint.Stage.Draw.reduction
