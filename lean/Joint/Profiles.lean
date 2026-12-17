module

public import Joint.Embed

@[expose] public section

/-!
# Alternatives with few pooled mass levels

The promise is imposed only on alternatives. In particular it leaves the
class of null distributions and the quantifier over report tables unchanged.
Unused letters of zero pooled mass do not count toward the level budget.
-/

noncomputable section
namespace Joint.Model
open scoped Classical

variable {X : Type*} {k n N h m t : ℕ} {ε : ℝ}

/-- The nonzero pooled masses take at most `k` distinct values. -/
def Levels (k : ℕ) (p q : X → ℝ) : Prop :=
  ∃ s : Finset ℝ, s.card ≤ k ∧ ∀ i, p i + q i ≠ 0 → p i + q i ∈ s

/-- Original experiment with a promise on the alternative profile. -/
def Profile (k n h m t : ℕ) (ε : ℝ) : Prop :=
  ∃ f : Sample (Fin n) h × Sample (Fin n) m × Sample (Fin n) t → ℝ,
    Test f ∧
    (∀ p : Fin n → ℝ, Law p →
      Decision.TableSound (sample p p h) (fun _ => sample p p t) f (1/3)) ∧
    (∀ p q : Fin n → ℝ, Law p → Law q → ε ≤ dist p q → Levels k p q →
      2/3 ≤ accept (outer (sample p q h) (outer (sample p q m) (sample p q t))) f)

/-- Paired experiment with the same promise on the alternative profile. -/
def PairedProfile (k N h m t : ℕ) (ε : ℝ) : Prop :=
  ∃ f : Sample (Letter N) h × Sample (Letter N) m × Sample (Letter N) t → ℝ,
    Test f ∧
    (∀ p : Letter N → ℝ, Law p → (∀ i, p (flip i) = p i) →
      Decision.TableSound (tensor p (2*h)) (fun _ => tensor p (2*t)) f (1/3)) ∧
    (∀ p : Letter N → ℝ, Law p → ε ≤ dist p (fun i => p (flip i)) →
      Levels k p (fun i => p (flip i)) →
      2/3 ≤ accept (outer (tensor p (2*h)) (outer (tensor p (2*m)) (tensor p (2*t)))) f)

/-- Solving all alternatives solves each restricted family with the same test. -/
theorem Feasible.profile (hf : Feasible n h m t ε) (k : ℕ) : Profile k n h m t ε := by
  obtain ⟨f,ht,hs,hc⟩ := hf
  exact ⟨f,ht,hs,fun p q hp hq hd _ => hc p q hp hq hd⟩

open PairEmbedding

/-- Zero padding leaves the set of nonzero pooled masses unchanged. -/
theorem pad_levels_iff (e : Letter N ↪ X) (p q : Letter N → ℝ) :
    Levels k (pad e p) (pad e q) ↔ Levels k p q := by
  constructor
  · rintro ⟨s,hs,h⟩
    refine ⟨s,hs,fun i => ?_⟩
    simpa only [pad_apply] using h (e i)
  · rintro ⟨s,hs,h⟩
    refine ⟨s,hs,fun x => ?_⟩
    by_cases hx : x ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hx
      simpa only [pad_apply] using h i
    · simp only [pad_zero e p hx, pad_zero e q hx, add_zero, ne_eq, not_true_eq_false,
        false_implies]

/-- The same paired restriction works for every profile budget, including
when the original alphabet has odd size. -/
theorem Profile.paired (hf : Profile k n h m t ε) (hn : 2 ≤ n) :
    PairedProfile k (n / 2) h m t ε := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨e⟩ := exists_embedding n
  obtain ⟨f,ht,hs,hc⟩ := hf
  refine ⟨pull e f, fun _ => ht _, ?_, ?_⟩
  · intro p hp hsym
    exact sound e p hsym f _ (hs _ (pad_law e hp))
  · intro p hp hd hl
    have hd' : ε ≤ dist (pad e p) (pad e (fun i => p (flip i))) := by
      rwa [pad_dist]
    have hc' := hc _ _ (pad_law e hp) (pad_law e (flip_law hp)) hd'
      ((pad_levels_iff e _ _).mpr hl)
    exact hc'.trans_eq (honest e p f)

/-- Two disjoint point masses have a single nonzero pooled mass value. -/
theorem levels_point {i j : X} (hij : i ≠ j) (hk : 1 ≤ k) :
    Levels k (Decision.point i) (Decision.point j) := by
  refine ⟨{1}, by simpa using hk, fun x hx => ?_⟩
  by_cases hi : i = x
  · subst x
    simp [Decision.point, Ne.symm hij]
  by_cases hj : j = x
  · simp [Decision.point, hi, hj]
  · simp [Decision.point, hi, hj] at hx

/-- Even a one-level alternative suffices for impossibility in the absence
of trusted samples, irrespective of the history budget. -/
theorem no_trusted_profile (hn : 2 ≤ n) (he : ε ≤ 1) (hk : 1 ≤ k) :
    ¬ Profile k n 0 m 0 ε := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, hn⟩
  let : Nonempty (Fin n) := ⟨i⟩
  let : Unique (Sample (Fin n) 0) := inferInstanceAs (Unique (Fin 0 → Fin n))
  have hij : i ≠ j := by
    intro h
    exact Nat.zero_ne_one (congrArg Fin.val h)
  have hi := Decision.law_point i
  have hj := Decision.law_point j
  have ha := Decision.law_outer (sample_law hi hj 0)
    (Decision.law_outer (sample_law hi hj m) (sample_law hi hj 0))
  rintro ⟨f,ht,hs,hc⟩
  exact Decision.no_trusted_data (sample_law hi hi 0) (fun _ => sample_law hi hi 0)
    ha (by norm_num : (1/3 : ℝ) < 2/3)
    ⟨f,ht,hs _ hi,hc _ _ hi hj (he.trans_eq (dist_point hij).symm) (levels_point hij hk)⟩

end Joint.Model

#print axioms Joint.Model.Feasible.profile
#print axioms Joint.Model.pad_levels_iff
#print axioms Joint.Model.Profile.paired
#print axioms Joint.Model.no_trusted_profile
