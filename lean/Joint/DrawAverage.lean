module

public import Joint.DrawGap

@[expose] public section

/-!
# Factoring a finite prior through the array test

The full assignment of latent row types is averaged under its original
product law. Pointwise constraints are needed only on positive-mass
assignments outside a specified exceptional event.
-/

noncomputable section
namespace Joint.Stage.Draw
open Online Rows Decision
open scoped Classical

variable {N T n R M s : ℕ} {ε : ℝ}

/-- The three conclusions of the reduction with one common array test. -/
structure Handles (D : Line T) (s : ℕ) (ε : ℝ) (G : Grid N T → ℝ) : Prop where
  bounded : Test G
  sound : ∀ u : Fin N → ℝ, Good s u → ∀ a : Fin N → Kernel Entry T,
    (∀ i, D.Authentic (fair (chance (u i))) (a i)) →
    accept (independent fun i => product (a i)) G ≤ 7/20
  power : ∀ u b : Fin N → ℝ, Good s u → (∀ i, |b i| ≤ 1) →
    ε * (∑ i, u i) ≤ ∑ i, u i*|b i| →
    13/20 ≤ accept (independent fun i => tensor (trial (chance (u i)) (b i)) T) G

theorem Works.handles {S : Plan R M} (h : Works S s n ε) (hN : 0 < N) (hn : 2*N ≤ n)
    {D : Line (size R M)} (hD : D.auth = certified S) :
    ∃ G : Grid N (size R M) → ℝ, Handles D s ε G := by
  obtain ⟨f,hf,hs,hp⟩ := h
  obtain ⟨G,hG,h₀,h₁⟩ := array_reduction hN hn S D hD f hf hs hp
  exact ⟨G,hG,h₀,h₁⟩

variable {A X : Type} [Fintype A] [Fintype X] {w : A → ℝ}

/-- An iid mixture is the product prior on assignments followed by the
corresponding independent row laws. -/
theorem average_rows (hw : Law w) {r : A → X → ℝ} (hr : ∀ a, Law (r a))
    (G : (Fin N → X) → ℝ) :
    accept (tensor (mixture w r) N) G =
      accept (tensor w N) (fun θ => accept (independent fun i => r (θ i)) G) := by
  have h : tensor (mixture w r) N =
      mixture (tensor w N) (fun θ => independent fun i => r (θ i)) := by
    funext x
    exact (product_expect (fun _ => w) (fun i a => r a (x i))).symm
  rw [h,accept_mixture (tensor_law hw N) (fun θ => law_independent fun i => hr (θ i))]

omit [Fintype A] in
theorem supported_coordinate {θ : Fin N → A} (h : tensor w N θ ≠ 0) (i : Fin N) :
    w (θ i) ≠ 0 :=
  fun he => h (Finset.prod_eq_zero (Finset.mem_univ i) he)

/-- Expected comparison permitting an exceptional event of mass d. -/
theorem average_except (hw : Law w) {bad : A → Prop} {d : ℝ} (hb : prob w bad ≤ d)
    {u v : A → ℝ} (hu : ∀ z, u z ≤ 1) (hv : ∀ z, 0 ≤ v z)
    (he : ∀ z, w z ≠ 0 → ¬bad z → u z ≤ v z) :
    accept w u ≤ accept w v + d := by
  have h : accept w u ≤ accept w (fun z => v z + if bad z then 1 else 0) := by
    simp only [accept,tsum_fintype]
    apply Finset.sum_le_sum
    intro z _
    by_cases hz : w z = 0
    · rw [hz,zero_mul,zero_mul]
    apply mul_le_mul_of_nonneg_left _ (hw.1 z)
    split
    · exact (hu z).trans (le_add_of_nonneg_left (hv z))
    next hg => rw [add_zero]; exact he z hz hg
  rw [avg_add,← prob_eq] at h
  exact h.trans (add_le_add le_rfl hb)

theorem lower_average (hw : Law w) {r : A → X → ℝ} (hr : ∀ a, Law (r a))
    {G : (Fin N → X) → ℝ} (hG : Test G)
    {bad : (Fin N → A) → Prop} {d : ℝ} (hb : prob (tensor w N) bad ≤ d)
    (he : ∀ θ, tensor w N θ ≠ 0 → ¬bad θ →
      13/20 ≤ accept (independent fun i => r (θ i)) G) :
    13/20 - d ≤ accept (tensor (mixture w r) N) G := by
  rw [average_rows hw hr,sub_le_iff_le_add]
  have hθ := tensor_law hw N
  refine (accept_const hθ _).symm.le.trans (average_except hθ hb (fun _ => by norm_num) ?_ he)
  exact fun θ => (accept_range (law_independent fun i => hr (θ i)) hG).1

theorem upper_average (hw : Law w) {r : A → X → ℝ} (hr : ∀ a, Law (r a))
    {G : (Fin N → X) → ℝ} (hG : Test G)
    {bad : (Fin N → A) → Prop} {d : ℝ} (hb : prob (tensor w N) bad ≤ d)
    (he : ∀ θ, tensor w N θ ≠ 0 → ¬bad θ →
      accept (independent fun i => r (θ i)) G ≤ 7/20) :
    accept (tensor (mixture w r) N) G ≤ 7/20 + d := by
  rw [average_rows hw hr]
  have hθ := tensor_law hw N
  refine (average_except hθ hb ?_ (fun _ => by norm_num) he).trans_eq ?_
  · exact fun θ => (accept_range (law_independent fun i => hr (θ i)) hG).2
  · rw [accept_const hθ]

end Joint.Stage.Draw

#print axioms Joint.Stage.Draw.Works.handles
#print axioms Joint.Stage.Draw.average_rows
#print axioms Joint.Stage.Draw.lower_average
#print axioms Joint.Stage.Draw.upper_average
