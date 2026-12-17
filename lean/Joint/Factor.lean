module

public import Joint.Ordering
public import Joint.Bridge

@[expose] public section

/-!
# Finite mixing and the information pattern of the count experiment

A fixed latent assignment gives three independent arrays on the genuine
side. On the simulated side only the reported array is different. Its
conditional law is allowed to look at the archive array but not the blind one.
-/

noncomputable section
namespace Joint

variable {N : ℕ} {C : Type} [Fintype C] {ε : ℝ}

/-- Swap the finite latent mixture with a bounded test on a count space,
including the reordering of the observable arrays. -/
theorem evaluate_mixture {D Y X : Type*} [Fintype D] {p : X → ℝ} {q : D → Y → ℝ}
    {w : D → ℝ} {f : Y → ℝ} (e : X ≃ Y)
    (hp : ∀ x, p x = ∑ d, w d * q d (e x))
    (hq : ∀ d, Law (q d)) (hf : Test f) :
    accept p (fun x => f (e x)) = ∑ d, w d * accept (q d) f := by
  have hs : HasSum (fun y => ∑ d, w d * (q d y * f y)) (∑ d, w d * accept (q d) f) :=
    hasSum_sum (f := fun d y => w d * (q d y * f y)) fun d _ =>
      (TensorTools.accept_hasSum (hq d) hf).mul_left (w d)
  apply HasSum.tsum_eq
  refine (e.hasSum_iff.mpr hs).congr_fun ?_
  intro x
  simp only [hp,Finset.sum_mul,mul_assoc,Function.comp_apply]

/-- Factor the mixture over assignments to the N pairs. -/
theorem factor_mix (w : C → ℝ) (r : C → Cell → ℝ) (x : Fin N → Cell) :
    tensor (fun c => ∑ j, w j * r j c) N x =
      ∑ θ, tensor w N θ * ∏ i, r (θ i) (x i) := by
  rw [tensor, Fintype.prod_sum (fun i j => w j * r j (x i))]
  simp only [Finset.prod_mul_distrib,tensor]

abbrev Reporter (C : Type) := C → Counts → Counts → ℝ

def reports (W : Reporter C) (θ : Fin N → C) (u s : Array2 N) :=
  ∏ i, W (θ i) (u i) (s i)

omit [Fintype C] in
theorem reports_law {W : Reporter C} (hw : ∀ j c, Law (W j c))
    (θ : Fin N → C) (u : Array2 N) : Law (reports W θ u) :=
  independent_law _ (fun i => hw (θ i) (u i))

namespace Prior
variable (P : Prior C N ε)

def realCell (a y z : ℝ) (c : Cell) :=
  ∑ j, P.w j * (pair a (P.u j) (P.b j) c.1 *
    (pair y (P.u j) (P.b j) c.2.1 * pair z (P.u j) (P.b j) c.2.2))

def simCell (a z : ℝ) (W : Reporter C) (c : Cell) :=
  ∑ j, P.w j * (pair a (P.u j) 0 c.1 * (W j c.1 c.2.1 * pair z (P.u j) 0 c.2.2))

def realArrays (a y z : ℝ) (θ : Fin N → C) :=
  outer (P.marginal θ P.b a) (outer (P.marginal θ P.b y) (P.marginal θ P.b z))

def simArrays (a z : ℝ) (W : Reporter C) (θ : Fin N → C) :=
  Bridge.withReport (P.marginal θ (fun _ => 0) a) (reports W θ) (P.marginal θ (fun _ => 0) z)

theorem real_factor (a y z : ℝ) (x : Fin N → Cell) :
    tensor (P.realCell a y z) N x =
      ∑ θ, tensor P.w N θ * P.realArrays a y z θ (arrays N x) := by
  have h := factor_mix P.w (fun j c => pair a (P.u j) (P.b j) c.1 *
    (pair y (P.u j) (P.b j) c.2.1 * pair z (P.u j) (P.b j) c.2.2)) x
  simpa only [Finset.prod_mul_distrib,realArrays,outer,marginal,arrays,Equiv.coe_fn_mk]
    using! h

theorem sim_factor (a z : ℝ) (W : Reporter C) (x : Fin N → Cell) :
    tensor (P.simCell a z W) N x =
      ∑ θ, tensor P.w N θ * P.simArrays a z W θ (arrays N x) := by
  have h := factor_mix P.w (fun j c => pair a (P.u j) 0 c.1 *
    (W j c.1 c.2.1 * pair z (P.u j) 0 c.2.2)) x
  simpa only [Finset.prod_mul_distrib,simArrays,Bridge.withReport,reports,marginal,
    arrays,Equiv.coe_fn_mk] using! h

theorem real_arrays_law {a y z : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (hz : 0 ≤ z) (θ : Fin N → C) :
    Law (P.realArrays a y z θ) :=
  (P.marginal_law θ P.hb ha).outer ((P.marginal_law θ P.hb hy).outer
    (P.marginal_law θ P.hb hz))

theorem sim_arrays_law {a z : ℝ} {W : Reporter C} (ha : 0 ≤ a) (hz : 0 ≤ z)
    (hw : ∀ j c, Law (W j c)) (θ : Fin N → C) : Law (P.simArrays a z W θ) := by
  have hzero : ∀ _ : C, |(0:ℝ)| < 1 := by intro; norm_num
  exact Bridge.law_withReport (P.marginal_law θ hzero ha) (reports_law hw θ)
    (P.marginal_law θ hzero hz)

end Prior
end Joint

#print axioms Joint.Prior.real_factor
#print axioms Joint.Prior.sim_factor
#print axioms Joint.evaluate_mixture
