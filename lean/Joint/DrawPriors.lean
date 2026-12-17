module

public import Joint.DrawDense
public import Joint.DrawAlt
public import Joint.DrawNull

@[expose] public section

/-!
# Independent priors force a gap between the array laws

The original product of blended rows is retained on each side. The
alternative loses at most 1/50 and the null at most 1/50 + 4/N.
A true subtype bit on a mask also certifies its minimum odds, so the
stronger margin lemma needs no separate bound on the mask fraction.
-/

noncomputable section
namespace Joint.Stage.Draw
open Online Rows
open scoped Classical
variable {J : Type} [Fintype J] {N n R M s : ℕ} {ε : ℝ}

/-- The quantitative comparison before relaxing the margin to one fifth. -/
theorem sparse_margin (hN : 1000 ≤ N) (hn : 2*N ≤ n)
    (he : 0 < ε) (he' : ε ≤ 1/4) (S : Plan R M)
    (D : Line (size R M)) (hD : D.auth = certified S)
    {y β : J → ℝ} {ρ : Fin (size R M) → J → ℝ}
    (ha : D.Allowed (1/((N:ℝ)+1)) y β ρ)
    (hsmall : D.Small (1/((N:ℝ)+1)) (2*ε))
    (hy : ∀ j, 1/(N:ℝ) ≤ y j)
    (hpay : (N:ℝ) * (∑ j, β j*y j) ≤ 1/100)
    (hlev : ∃ A : Finset ℝ, A.card < s ∧ ∀ j, 0 < β j → y j ∈ A)
    (h : Works S s n ε) :
    ∃ G : (Fin N → Trace (size R M)) → ℝ, Test G ∧
      32/125 ≤
        accept (tensor (Line.blend y β (actual (size R M) (1/((N:ℝ)+1)) (2*ε))) N) G -
        accept (tensor (Line.blend y β (D.simulated (1/((N:ℝ)+1)) (2*ε) y ρ)) N) G := by
  have hpos : 0 < N := by omega
  obtain ⟨G,hG⟩ := h.handles hpos hn hD
  have h₁ := hG.sparse_power hpos he he' ha hy hpay hlev
  have h₀ := hG.sparse_sound hN hsmall ha hy hpay hlev
  have hₙ : (1000:ℝ) ≤ N := by exact_mod_cast hN
  have hfrac : 4/(N:ℝ) ≤ 1/250 := by
    rw [div_le_iff₀ (show 0 < (N:ℝ) by exact_mod_cast hpos)]
    linarith only [hₙ]
  exact ⟨G,hG.bounded,by linarith only [h₁,h₀,hfrac]⟩

/-- Standard gap interface for the sparse case. The explicit fraction
assumption is retained for callers supplying the original mask budgets. -/
theorem sparse_gap (hN : 1000 ≤ N) (hn : 2*N ≤ n)
    (he : 0 < ε) (he' : ε ≤ 1/4) (S : Plan R M)
    (D : Line (size R M)) (hD : D.auth = certified S)
    {y β : J → ℝ} {ρ : Fin (size R M) → J → ℝ}
    (ha : D.Allowed (1/((N:ℝ)+1)) y β ρ)
    (hsmall : D.Small (1/((N:ℝ)+1)) (2*ε))
    (hy : ∀ j, 1/(N:ℝ) ≤ y j)
    (hm : ∑ j, β j ≤ 1/100)
    (hpay : (N:ℝ) * (∑ j, β j*y j) ≤ 1/100)
    (hlev : ∃ A : Finset ℝ, A.card < s ∧ ∀ j, 0 < β j → y j ∈ A)
    (h : Works S s n ε) :
    Gap N (Line.blend y β (actual (size R M) (1/((N:ℝ)+1)) (2*ε)))
      (Line.blend y β (D.simulated (1/((N:ℝ)+1)) (2*ε) y ρ)) := by
  have valid : D.Allowed (1/((N:ℝ)+1)) y β ρ := { ha with mass := hm.trans (by norm_num) }
  obtain ⟨G,hG,hgap⟩ := sparse_margin hN hn he he' S D hD valid hsmall hy hpay hlev h
  exact ⟨genuine_blend_law ha hsmall,simulated_blend_law ha hsmall,G,hG,
    le_trans (by norm_num) hgap⟩

end Joint.Stage.Draw

#print axioms Joint.Stage.Draw.dense_gap
#print axioms Joint.Stage.Draw.sparse_margin
#print axioms Joint.Stage.Draw.sparse_gap
