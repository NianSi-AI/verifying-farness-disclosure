module

public import Joint.Factor
public import Joint.Profiles

@[expose] public section

/-!
# Restoring the fixed experiment

This step is independent of the second moment estimates. One and the same
test orders all three arrays on both sides. In the simulated experiment
soundness is applied separately at each fixed latent assignment.
-/
noncomputable section
namespace Joint
open Model
variable {N h m t k : ℕ} {C : Type} [Fintype C] {ε : ℝ}
namespace Prior
variable (P : Prior C N ε)

/-- Bound the number of distinct positive pooled masses after normalization. -/
theorem few_levels (θ : Fin N → C) {s : Finset ℝ} (hs : s.card ≤ k)
    (hu : ∀ j, P.u j ∈ s) :
    Levels k (P.alt θ) (fun i => P.alt θ (Model.flip i)) := by
  classical
  refine ⟨s.image (fun a => a / P.total θ),Finset.card_image_le.trans hs,fun i _ => ?_⟩
  refine Finset.mem_image.mpr ⟨P.u (θ i.1),hu _,?_⟩
  rcases i with ⟨i,b⟩
  cases b <;> simp [alt,prob,Model.flip] <;> ring

theorem extracted_decimal [Nonempty (Letter N)] (θ : Fin N → C) {v : C → ℝ}
    (hv : ∀ j, |v j| < 1) (k : ℕ) (x : Sample (Letter N) k) :
    0.999 * tensor (P.prob θ v) (2*k) x ≤
      Decision.mixture (P.marginal θ v (32*k)) (order k) x := by
  rw [show (0.999 : ℝ) = 999/1000 by norm_num]
  exact P.extracted θ hv k x

section Fixed
variable [Nonempty (Letter N)]
variable {f : Sample (Letter N) h × Sample (Letter N) m × Sample (Letter N) t → ℝ}

theorem real_cond (hf : Test f) (θ : Fin N → C)
    (hc : ε ≤ Model.dist (P.alt θ) (fun i => P.alt θ (Model.flip i)) →
      2/3 ≤ accept (outer (tensor (P.alt θ) (2*h)) (outer (tensor (P.alt θ) (2*m))
        (tensor (P.alt θ) (2*t)))) f) :
    2/3-3/1000-2*P.loss θ ≤ accept (P.realArrays (32*h) (32*m) (32*t) θ)
      (Bridge.lift (order h) (order m) (order t) f) := by
  rcases P.separation θ with hd|hl
  · have hp := P.alt_law θ
    apply le_trans (sub_le_self _ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (P.loss_nonneg θ)))
    exact Bridge.lift_complete (P.marginal_law θ P.hb (by positivity))
      (P.marginal_law θ P.hb (by positivity)) (P.marginal_law θ P.hb (by positivity))
      (order_law h) (order_law m) (order_law t)
      (tensor_law hp _) (tensor_law hp _) (tensor_law hp _) hf
      (P.extracted_decimal θ P.hb h) (P.extracted_decimal θ P.hb m)
      (P.extracted_decimal θ P.hb t) (hc hd)
  · apply le_trans _ (Decision.accept_range
      (P.real_arrays_law (by positivity) (by positivity) (by positivity) θ)
        (Bridge.test_lift (order_law h) (order_law m) (order_law t) hf)).1
    linarith only [hl]

theorem sim_cond {W : Reporter C} (hW : ∀ j c, Law (W j c)) (hf : Test f)
    (θ : Fin N → C)
    (hs : Decision.TableSound (tensor (P.nullProb θ) (2*h))
      (fun _ => tensor (P.nullProb θ) (2*t)) f (1/3)) :
    accept (P.simArrays (32*h) (32*t) W θ)
      (Bridge.lift (order h) (order m) (order t) f) ≤ 1/3 + 2/1000 := by
  have hp := P.null_law θ
  have hzero : ∀ _ : C, |(0:ℝ)| < 1 := by intro; norm_num
  exact Bridge.lift_sound (P.marginal_law θ hzero (by positivity)) (reports_law hW θ)
    (P.marginal_law θ hzero (by positivity)) (order_law h) (order_law m) (order_law t)
    (tensor_law hp _) (tensor_law hp _) hf
    (P.extracted_decimal θ hzero h) (P.extracted_decimal θ hzero t) hs

end Fixed

/-- A feasible fixed-budget procedure forces a gap for the count experiments,
even on the restricted profile. This holds for any archive-only reporter. -/
theorem gap {W : Reporter C} (hW : ∀ j c, Law (W j c))
    {s : Finset ℝ} (hs : s.card ≤ k) (hu : ∀ j, P.u j ∈ s)
    (hp : PairedProfile k N h m t ε) :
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
    have hsim := P.sim_cond hW hf θ (hnull _ (P.null_law θ) (P.symmetric θ))
    unfold c g
    linarith only [hreal,hsim]

end Prior
end Joint

#print axioms Joint.Prior.real_cond
#print axioms Joint.Prior.sim_cond
#print axioms Joint.Prior.gap
