module

public import Joint.Missing

@[expose] public section

/-!
# Mixing the two priors without revealing either assignment

The genuine and simulated experiments can have different priors on
different type spaces. An archive-dependent fake history is scored by the
same test as the honest history.
-/
noncomputable section
namespace Joint.Missing
open Model
variable {N k h m t : ℕ} {C : Type} [Fintype C] (P : Missing C N k)

def simCell (a z : ℝ) (W : Reporter C) (c : Cell) :=
  ∑ j, P.w j * (pair a (P.u j) 0 c.1 * (W j c.1 c.2.1 * pair z (P.u j) 0 c.2.2))

def simArrays (a z : ℝ) (W : Reporter C) (θ : Fin N → C) :=
  Bridge.withReport (P.marginal θ a) (reports W θ) (P.marginal θ z)

theorem sim_factor (a z : ℝ) (W : Reporter C) (x : Fin N → Cell) :
    tensor (P.simCell a z W) N x =
      ∑ θ, tensor P.w N θ * P.simArrays a z W θ (arrays N x) := by
  have h := factor_mix P.w (fun j c => pair a (P.u j) 0 c.1 *
    (W j c.1 c.2.1 * pair z (P.u j) 0 c.2.2)) x
  simpa only [Finset.prod_mul_distrib,simArrays,Bridge.withReport,reports,marginal,
    arrays,Equiv.coe_fn_mk] using! h

theorem sim_arrays_law {a z : ℝ} {W : Reporter C} (ha : 0 ≤ a) (hz : 0 ≤ z)
    (hw : ∀ j c, Law (W j c)) (θ : Fin N → C) : Law (P.simArrays a z W θ) := by
  exact Bridge.law_withReport (P.marginal_law θ ha) (reports_law hw θ)
    (P.marginal_law θ hz)


theorem sim_cond [Nonempty (Letter N)] {W : Reporter C} (hW : ∀ j c, Law (W j c))
    {f : Sample (Letter N) h × Sample (Letter N) m × Sample (Letter N) t → ℝ}
    (hf : Test f) (θ : Fin N → C)
    (hs : ∀ p : Letter N → ℝ, Law p → (∀ i, p (Model.flip i) = p i) → Levels k p p →
      Decision.TableSound (tensor p (2*h)) (fun _ => tensor p (2*t)) f (1/3)) :
    accept (P.simArrays (32*h) (32*t) W θ)
      (Bridge.lift (order h) (order m) (order t) f) ≤ 1/3 + 2/1000 + 4/3 * P.loss θ := by
  by_cases ht : 1/2 ≤ P.total θ
  · have hp := P.prob_law (by linarith : 0 < P.total θ)
    refine le_trans ?_ (le_add_of_nonneg_right
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 4/3) (P.loss_nonneg θ)))
    exact Bridge.lift_sound (P.marginal_law θ (by positivity)) (reports_law hW θ)
      (P.marginal_law θ (by positivity)) (order_law h) (order_law m) (order_law t)
      (tensor_law hp _) (tensor_law hp _) hf
      (P.extracted ht h) (P.extracted ht t) (hs _ hp (fun _ => rfl) (P.prob_levels θ))
  · apply le_trans (Decision.accept_range
      (P.sim_arrays_law (by positivity) (by positivity) hW θ)
        (Bridge.test_lift (order_law h) (order_law m) (order_law t) hf)).2
    linarith only [P.total_loss θ,ht]

variable {D : Type} [Fintype D] {ε : ℝ}

/-- Uniformly positive product gap from the actual fixed-budget table.
The loss for absent null types is controlled by a first moment. -/
theorem gap (A : Prior D N ε) {W : Reporter C} (hW : ∀ j c, Law (W j c))
    {s : Finset ℝ} (hs : s.card ≤ k) (hu : ∀ j, A.u j ∈ s)
    (hp : PairedBilateral k N h m t ε) :
    ∃ g : (Fin N → Cell) → ℝ, Test g ∧
      2/100 < accept (tensor (A.realCell (32*h) (32*m) (32*t)) N) g -
        accept (tensor (P.simCell (32*h) (32*t) W) N) g := by
  have hn : 0 < N := by exact_mod_cast P.hN
  let : Nonempty (Letter N) := ⟨⟨⟨0,hn⟩,true⟩⟩
  obtain ⟨f,hf,hnull,halt⟩ := hp
  let g := Bridge.lift (order h) (order m) (order t) f
  have hg : Test g := Bridge.test_lift (order_law h) (order_law m) (order_law t) hf
  refine ⟨fun x => g (arrays N x),fun x => hg _,?_⟩
  rw [evaluate_mixture (arrays N) (A.real_factor _ _ _)
        (A.real_arrays_law (by positivity) (by positivity) (by positivity)) hg,
      evaluate_mixture (arrays N) (P.sim_factor _ _ _)
        (P.sim_arrays_law (by positivity) (by positivity) hW) hg]
  have hw := tensor_law A.hw N
  have hw' := tensor_law P.hw N
  have hreal := Finset.sum_le_sum (s := Finset.univ) fun θ _ =>
    mul_le_mul_of_nonneg_left (A.real_cond hf θ
      (fun hd => halt _ (A.alt_law θ) hd (A.few_levels θ hs hu))) (hw.1 θ)
  have hsim := Finset.sum_le_sum (s := Finset.univ) fun θ _ =>
    mul_le_mul_of_nonneg_left (P.sim_cond hW hf θ hnull) (hw'.1 θ)
  have ar (θ : Fin N → D) :
      tensor A.w N θ * (2/3-3/1000-2*A.loss θ) =
      tensor A.w N θ * (2/3-3/1000) - 2 * (tensor A.w N θ * A.loss θ) := by ring
  have asim (θ : Fin N → C) :
      tensor P.w N θ * (1/3+2/1000+4/3*P.loss θ) =
      tensor P.w N θ * (1/3+2/1000) + 4/3 * (tensor P.w N θ * P.loss θ) := by ring
  simp only [ar,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,
    hw.sum_one,one_mul] at hreal
  simp only [asim,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    hw'.sum_one,one_mul] at hsim
  unfold g
  linarith only [hreal,hsim,A.mean_loss,P.mean_loss]

end Joint.Missing
#print axioms Joint.Missing.sim_cond
#print axioms Joint.Missing.gap
