module

public import Joint.DrawLift

@[expose] public section

/-!
# Transfer to independent row experiments on one chronological line

One common test works simultaneously for all good configurations and
for every product of authentic row strategies. The schedule can include
zero increments, an uncommitted private tail and either empty tape.
-/

noncomputable section
namespace Joint.Stage.Draw
open Online Rows
variable {N n R M s : ℕ} {ε : ℝ}

/-- Terminal array reduction for the finite converse. The null condition
on the input table is needed only on laws with the prescribed number of
nonzero levels. No prior, routing choice or hidden assignment enters G. -/
theorem array_reduction (hN : 0 < N) (hn : 2*N ≤ n) (S : Plan R M)
    (D : Line (size R M)) (hD : D.auth = certified S)
    (f : Trials (Fin n) M → Trials (Fin n) R → ℝ) (hf : ∀ u, Test (f u))
    (hs : ∀ p : Fin n → ℝ, Law p → Model.Levels s p p →
       ∀ a, Causal S a → accept (data p p R) (fun x => f (a x) x) ≤ 1/3)
    (hp : ∀ p q : Fin n → ℝ, Law p → Law q → Model.Levels s p q →
       ε ≤ Model.dist p q → 2/3 ≤ accept (data p q M) (fun u => accept (data p q R) (f u))) :
    ∃ G : (Fin N → Trace (size R M)) → ℝ, Test G ∧
      (∀ u : Fin N → ℝ, Good s u →
       ∀ a : Fin N → Kernel Entry (size R M),
        (∀ i, D.Authentic (fair (chance (u i))) (a i)) →
        accept (independent fun i => product (a i)) G ≤ 7/20) ∧
      (∀ u b : Fin N → ℝ, Good s u → (∀ i, |b i| ≤ 1) →
        ε * (∑ i, u i) ≤ ∑ i, u i*|b i| →
        13/20 ≤ accept (independent fun i => tensor (trial (chance (u i)) (b i)) (size R M)) G) := by
  obtain ⟨F,hF,h₀,h₁⟩ := reduction hN hn S f hf hs hp
  refine ⟨gridTest S F,fun y => hF _ _,?_,?_⟩
  · intro u hu a ha
    exact grid_sound S hD
      (fun i => fair_law (chance_bounds (hu.1 i)).1 (chance_bounds (hu.1 i)).2.le)
      ha (h₀ u hu)
  · intro u b hu hb hd
    rw [grid_honest S (fun i => trial (chance (u i)) (b i))]
    exact h₁ u b hu hb hd

end Joint.Stage.Draw

#print axioms Joint.Stage.Draw.array_reduction
