module

public import Joint.Fixed
public import Joint.Impossibility

@[expose] public section

/-!
# Pooled mass levels on both sides of the promise
A zero-mass letter does not use a level. The positive values may be
different under the null and the alternative.
-/

noncomputable section
namespace Joint.Model
open scoped Classical
variable {X : Type*} {k n N h m t : ℕ} {ε : ℝ}

/-- Original experiment with a pooled-level promise under both hypotheses. -/
def Bilateral (k n h m t : ℕ) (ε : ℝ) : Prop :=
  ∃ f : Sample (Fin n) h × Sample (Fin n) m × Sample (Fin n) t → ℝ,
    Test f ∧
    (∀ p : Fin n → ℝ, Law p → Levels k p p →
      Decision.TableSound (sample p p h) (fun _ => sample p p t) f (1/3)) ∧
    (∀ p q : Fin n → ℝ, Law p → Law q → ε ≤ dist p q → Levels k p q →
      2/3 ≤ accept (outer (sample p q h) (outer (sample p q m) (sample p q t))) f)

/-- Paired experiment with the same pooled-level promise under both hypotheses. -/
def PairedBilateral (k N h m t : ℕ) (ε : ℝ) : Prop :=
  ∃ f : Sample (Letter N) h × Sample (Letter N) m × Sample (Letter N) t → ℝ,
    Test f ∧
    (∀ p : Letter N → ℝ, Law p → (∀ i, p (flip i) = p i) → Levels k p p →
      Decision.TableSound (tensor p (2*h)) (fun _ => tensor p (2*t)) f (1/3)) ∧
    (∀ p : Letter N → ℝ, Law p → ε ≤ dist p (fun i => p (flip i)) →
      Levels k p (fun i => p (flip i)) →
      2/3 ≤ accept (outer (tensor p (2*h)) (outer (tensor p (2*m)) (tensor p (2*t)))) f)


theorem Profile.bilateral (hp : Profile k n h m t ε) :
    Bilateral k n h m t ε := by
  obtain ⟨f,ht,hs,hc⟩ := hp
  exact ⟨f,ht,fun p h _ => hs p h,hc⟩

open PairEmbedding

/-- The same paired restriction works for every profile budget, including
when the original alphabet has odd size. -/
theorem Bilateral.paired (hf : Bilateral k n h m t ε) (hn : 2 ≤ n) :
    PairedBilateral k (n / 2) h m t ε := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨e⟩ := exists_embedding n
  obtain ⟨f,ht,hs,hc⟩ := hf
  refine ⟨pull e f, fun _ => ht _, ?_, ?_⟩
  · intro p hp hsym hl
    exact sound e p hsym f _ (hs _ (pad_law e hp) ((pad_levels_iff e p p).mpr hl))
  · intro p hp hd hl
    have hd' : ε ≤ dist (pad e p) (pad e (fun i => p (flip i))) := by
      rwa [pad_dist]
    have hc' := hc _ _ (pad_law e hp) (pad_law e (flip_law hp)) hd'
      ((pad_levels_iff e _ _).mpr hl)
    exact hc'.trans_eq (honest e p f)


theorem point_both (i : X) (hk : 1 ≤ k) :
    Levels k (Decision.point i) (Decision.point i) := by
  refine ⟨{2}, by simpa using hk, fun x hx => ?_⟩
  by_cases hi : i = x
  · simp [Decision.point, hi]
    norm_num
  · simp [Decision.point, hi] at hx

/-- Even a one-level alternative suffices for impossibility in the absence
of trusted samples, irrespective of the history budget. -/
theorem no_trusted_bilateral (hn : 2 ≤ n) (he : ε ≤ 1) (hk : 1 ≤ k) :
    ¬ Bilateral k n 0 m 0 ε := by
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
    ⟨f,ht,hs _ hi (point_both i hk),hc _ _ hi hj (he.trans_eq (dist_point hij).symm) (levels_point hij hk)⟩


end Joint.Model

namespace Joint.Prior
open Model
variable {N h m t k : ℕ} {C : Type} [Fintype C] {ε : ℝ}
variable (P : Prior C N ε)

theorem null_levels (θ : Fin N → C) {s : Finset ℝ} (hs : s.card ≤ k)
    (hu : ∀ j, P.u j ∈ s) : Levels k (P.nullProb θ) (P.nullProb θ) := by
  classical
  refine ⟨s.image (fun a => a / P.total θ),Finset.card_image_le.trans hs,fun i _ => ?_⟩
  refine Finset.mem_image.mpr ⟨P.u (θ i.1),hu _,?_⟩
  rcases i with ⟨i,b⟩
  cases b <;> simp [nullProb,prob] <;> ring

/-- A feasible fixed-budget procedure forces a gap for the count experiments,
even on the restricted profile. This holds for any archive-only reporter. -/
theorem bilateral_gap {W : Reporter C} (hW : ∀ j c, Law (W j c))
    {s : Finset ℝ} (hs : s.card ≤ k) (hu : ∀ j, P.u j ∈ s)
    (hp : PairedBilateral k N h m t ε) :
    ∃ g : (Fin N → Cell) → ℝ, Test g ∧
      28/100 < accept (tensor (P.realCell (32*h) (32*m) (32*t)) N) g -
        accept (tensor (P.simCell (32*h) (32*t) W) N) g := by
  have hn : 0 < N := by exact_mod_cast P.hN
  let : Nonempty (Letter N) := ⟨⟨⟨0,hn⟩,true⟩⟩
  obtain ⟨f,hf,hnull,halt⟩ := hp
  let g := Bridge.lift (order h) (order m) (order t) f
  have hg : Test g := Bridge.test_lift (order_law h) (order_law m) (order_law t) hf
  refine ⟨fun x => g (arrays N x),fun x => hg _,?_⟩
  rw [evaluate_mixture (arrays N) (P.real_factor _ _ _)
        (P.real_arrays_law (by positivity) (by positivity) (by positivity)) hg,
      evaluate_mixture (arrays N) (P.sim_factor _ _ _)
        (P.sim_arrays_law (by positivity) (by positivity) hW) hg, ← Finset.sum_sub_distrib]
  have hw := tensor_law P.hw N
  let c : ℝ := 2/3-3/1000-(1/3+2/1000)
  apply lt_of_lt_of_le (b := ∑ θ, tensor P.w N θ * (c - 2*P.loss θ))
  · simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hw.sum_one,one_mul]
    have he : (∑ θ, tensor P.w N θ * (2 * P.loss θ)) =
        2*(∑ θ, tensor P.w N θ * P.loss θ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [he]
    unfold c
    linarith only [P.mean_loss]
  · refine Finset.sum_le_sum fun θ _ => ?_
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (hw.1 θ)
    have hreal := P.real_cond hf θ
      (fun hd => halt _ (P.alt_law θ) hd (P.few_levels θ hs hu))
    have hsim := P.sim_cond hW hf θ (hnull _ (P.null_law θ) (P.symmetric θ) (P.null_levels θ hs hu))
    unfold c g
    linarith only [hreal,hsim]

end Joint.Prior

#print axioms Joint.Model.Bilateral.paired
#print axioms Joint.Model.no_trusted_bilateral
#print axioms Joint.Prior.bilateral_gap
