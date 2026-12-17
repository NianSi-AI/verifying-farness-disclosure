module

public import Joint.FilterTests
public import Joint.LevelBoundary

@[expose] public section

/-!
# The profile boundary on the two sides of the promise

One finite experiment, one table chosen before the accuracy and the
profile cap, and a lower bound even under the matching null promise.
The input k counts distinct positive pooled masses, not letters.
-/

noncomputable section
namespace Joint
open Model Budget Online Online.Training

variable {n h m t k l : ℕ} {ε : ℝ}

def Budget.profileScore (k : ℕ) (n h m t ε : ℝ) :=
  if k=1 then flatScore n h m t ε
  else if k=2 then twoScore n h m t ε else score n h m t ε

theorem Model.Levels.mono {p q : Fin n → ℝ} (h : Levels k p q) (hle : k ≤ l) :
    Levels l p q := by
  obtain ⟨s,hs,hm⟩ := h
  exact ⟨s,hs.trans hle,hm⟩

theorem Model.Bilateral.weaken (hb : Bilateral l n h m t ε) (hle : k ≤ l) :
    Bilateral k n h m t ε := by
  obtain ⟨f,hf,hn,ha⟩ := hb
  exact ⟨f,hf,fun p hp h₁ => hn p hp (h₁.mono hle),
    fun p q hp hq hd h₁ => ha p q hp hq hd (h₁.mono hle)⟩

theorem profile_lower (hn : 2 ≤ n) (hk : 1 ≤ k) (he : 0 < ε) (he' : ε ≤ 1/4)
    (hs : profileScore k n h m t ε ≤ 1/10^60) :
    ¬ Bilateral k n h m t ε := by
  unfold profileScore at hs
  split at hs
  · subst k
    exact one_level_bilateral_lower hn he he' (hs.trans (by norm_num))
  split at hs
  · subst k
    exact two_level_bilateral_lower hn he he' hs
  exact fun hb => three_level_bilateral_lower hn he he' (hs.trans (by norm_num))
    (hb.weaken (by omega))

theorem profile_wins (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/4)
    {p q : Fin n → ℝ} (hp : Law p) (hq : Law q)
    (hd : ε ≤ Model.dist p q) (hl : Levels k p q) (hs : 10^18 ≤ profileScore k n h m t ε) :
    wins p q (front h t) (back h t) ∨ wins p q m t := by
  rcases le_or_gt (10^8) (score n h m t ε) with hf|hf
  · exact default_wins hp hq hn he he' hd hf
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [profileScore] at hs
  by_cases hk : k = 1
  · subst k
    rw [ite_eq_left rfl] at hs
    exact one_wins hp hq hn' he he' hd hl hf (by linarith only [hs])
  rw [ite_eq_right hk] at hs
  by_cases ht : k = 2
  · subst k
    rw [ite_eq_left rfl] at hs
    exact two_wins hp hq hn' he he' hd hl hf hs
  rw [ite_eq_right ht] at hs
  linarith only [hs,hf]

/-- The same level-adaptive, accuracy-adaptive table is sound on every
equality null. It also attains the faster ordinary cutoff 10^8. -/
theorem universal_profile_test (hn : 2 ≤ n) (h m t : ℕ) :
    ∃ f : Sample (Fin n) h × Sample (Fin n) m × Sample (Fin n) t → ℝ,
      Test f ∧
      (∀ p : Fin n → ℝ, Law p →
        Decision.TableSound (sample p p h) (fun _ => sample p p t) f (1/4)) ∧
      (∀ (ε : ℝ), 0 < ε → ε ≤ 1/4 → ∀ p q : Fin n → ℝ, Law p → Law q →
        ε ≤ Model.dist p q →
        (10^8 ≤ score n h m t ε ∨
         ∃ k : ℕ, 1 ≤ k ∧ Levels k p q ∧ 10^18 ≤ profileScore k n h m t ε) →
        2/3 ≤ accept (outer (sample p q h) (outer (sample p q m) (sample p q t))) f) := by
  obtain ⟨f,hf,hs,hw⟩ := covers.four n h m t
  refine ⟨f,hf,hs,?_⟩
  intro ε he he' p q hp hq hd hcase
  apply hw p q hp hq
  rcases hcase with ha|⟨k,_,hl,hk⟩
  · exact default_wins hp hq hn he he' hd ha
  · exact profile_wins hn he he' hp hq hd hl hk

theorem profile_upper (hn : 2 ≤ n) (hk : 1 ≤ k) (he : 0 < ε) (he' : ε ≤ 1/4)
    (hs : 10^18 ≤ profileScore k n h m t ε) :
    Profile k n h m t ε := by
  obtain ⟨f,hf,h₀,h₁⟩ := universal_profile_test hn h m t
  refine ⟨f,hf,fun p hp u => (h₀ p hp u).trans (by norm_num),?_⟩
  exact fun p q hp hq hd hl =>
    h₁ _ he he' p q hp hq hd (Or.inr ⟨k,hk,hl,hs⟩)

/-- Lower bound with the more restrictive null and upper bound with
unrestricted nulls, for the same profile score at every positive cap. -/
theorem profile_boundary (hn : 2 ≤ n) (hk : 1 ≤ k) (he : 0 < ε) (he' : ε ≤ 1/4) :
    (profileScore k n h m t ε ≤ 1/10^60 → ¬ Bilateral k n h m t ε) ∧
    (10^18 ≤ profileScore k n h m t ε → Profile k n h m t ε) :=
  ⟨profile_lower hn hk he he',profile_upper hn hk he he'⟩

end Joint
#print axioms Joint.universal_profile_test
#print axioms Joint.profile_boundary

