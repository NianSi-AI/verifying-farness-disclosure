module

public import Joint.Accumulation

@[expose] public section

/-!
# Verification on every deterministic disclosure schedule

The verifier uses only the present cumulative length, the commitment
through that length, and previously released trusted pairs to choose
its bet. The significance bound permits a mixture of arbitrary causal
tables, including a table chosen with knowledge of the common law.
The construction uses neither the accuracy nor the cap on levels.
-/
noncomputable section
namespace Joint.Stage
open Online

variable {R M s n : ℕ} {p q : Fin n → ℝ} {ε : ℝ}

theorem check_power (S : Plan R M) (hn : 2 ≤ n) (hp : Law p) (hq : Law q)
    (he : 0 < ε) (he' : ε ≤ 1/4) (hd : ε ≤ Model.dist p q)
    (hs : Model.Levels s p q) (h : AboveCutoff s n ε S.H (5*10^15)) :
    19/20 ≤ accept (data p q M) (fun u => accept (data p q R) (check S u)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨ν,hc⟩ := common_design hp hq hs hn'
  have cap : ∑ i, ν.price n ε (lengthAt S.H i) ≤ ∑ _ : Fin R, (1:ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    exact (min_le_left _ _).trans (show ε^2 ≤ 1 by nlinarith only [he,he'])
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at cap
  have hR : 8 ≤ R := by exact_mod_cast (show (8:ℝ) ≤ R by linarith only [h ν,cap])
  have ht := retained_price S.order hn' (by omega : 0 < R) ν h
  exact check_power_at hp hq hn' he he' hd hc S hR ht

theorem check_visible {X : Type} (S : Plan R M) {u v : Trials X M}
    (h : ∀ i : Fin R, ∀ j : Fin M, j.val < S.H i → u j = v j) :
    check S u = check S v := by
  have h₁ : policy S (fun _ => u) = policy S (fun _ => v) := by
    funext i x
    unfold policy step
    split
    · split
      · apply prep_prefix
        exact fun j hj => h i j (hj.trans_le ((width_limit _).trans (Nat.div_le_self _ _)))
      · rfl
    · rfl
  unfold check
  rw [h₁]

abbrev Strategy (X : Type) (S : Plan R M) :=
  {a : Trials X R → Trials X M // Causal S a}

open scoped Classical in
theorem mixed_sound (S : Plan R M) (hp : Law p)
    (σ : Strategy (Fin n) S → ℝ) (hσ : Law σ) :
    accept σ (fun a => accept (data p p R) (fun x => check S (a.val x) x)) ≤ 1/16 := by
  refine (Decision.accept_mono hσ fun a => check_sound hp a.property).trans_eq ?_
  exact Decision.accept_const hσ _

/-- The null guarantee is against each causal strategy separately.
A randomized version appears in mixed_sound. The same deterministic
terminal table gives power simultaneously for every level bound. -/
theorem deterministic_upper (n : ℕ) (hn : 2 ≤ n) (S : Plan R M) :
    ∃ f : Trials (Fin n) M → Trials (Fin n) R → ℝ,
      (∀ u, Test (f u)) ∧
      (∀ u v, (∀ i : Fin R, ∀ j : Fin M, j.val < S.H i → u j = v j) → f u = f v) ∧
      (∀ p : Fin n → ℝ, Law p →
        ∀ a, Causal S a → accept (data p p R) (fun x => f (a x) x) ≤ 1/16) ∧
      (∀ s ε, 0 < ε → ε ≤ 1/4 → AboveCutoff s n ε S.H (5*10^15) →
        ∀ p q : Fin n → ℝ, Law p → Law q → ε ≤ Model.dist p q → Model.Levels s p q →
          19/20 ≤ accept (data p q M) (fun u => accept (data p q R) (f u))) := by
  exact ⟨check S,check_test S,fun _ _ => check_visible S,
    fun _ hp _ ha => check_sound hp ha,
    fun _ _ he he' h _ _ hp hq hd hs => check_power S hn hp hq he he' hd hs h⟩

theorem all_levels (p q : Fin n → ℝ) : Model.Levels n p q := by
  classical
  exact ⟨Finset.univ.image (fun i => p i + q i),
    Finset.card_image_le.trans (by simp), fun i _ =>
      Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩

theorem unrestricted_power (S : Plan R M) (hn : 2 ≤ n) (hp : Law p) (hq : Law q)
    (he : 0 < ε) (he' : ε ≤ 1/4) (hd : ε ≤ Model.dist p q)
    (h : AboveCutoff n n ε S.H (5*10^15)) :
    19/20 ≤ accept (data p q M) (fun u => accept (data p q R) (check S u)) :=
  check_power S hn hp hq he he' hd (all_levels p q) h

end Joint.Stage
#print axioms Joint.Stage.deterministic_upper
#print axioms Joint.Stage.unrestricted_power
#print axioms Joint.Stage.mixed_sound

