module

public import Joint.Prior
public import Joint.Sparse
public import Joint.Extract

@[expose] public section

/-!
# Ordering the three arrays of counts

Each observed letter stands for one endpoint of a pair. Once the known
second-source permutation has been made, both halves of a sample are iid
with the same distribution. Thus the full block can be ordered at once.
The ordering kernel has no knowledge of masses, signs or latent types.
-/
noncomputable section
namespace Joint

variable {N : ℕ} {C : Type} [Fintype C] {ε : ℝ}

/-- Nonidentical product kernels, in particular the fake history kernel. -/
theorem independent_law {X : Type*} (p : Fin N → X → ℝ)
    (hp : ∀ i, Law (p i)) : Law (fun x : Fin N → X => ∏ i, p i (x i)) := by
  induction N with
  | zero =>
    refine ⟨fun x => by simp, ?_⟩
    simp
  | succ n ih =>
    refine ⟨fun x => Finset.prod_nonneg (fun i _ => (hp i).1 (x i)), ?_⟩
    apply (Fin.consEquiv (n := n) fun _ => X).hasSum_iff.mp
    have hh := (hp 0).outer (ih (fun i => p i.succ) (fun i => hp i.succ))
    refine hh.2.congr_fun fun z => ?_
    simp only [Function.comp_apply, Fin.consEquiv_apply, outer, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ]

abbrev Array2 (N : ℕ) := Fin N → Counts
abbrev Arrays (N : ℕ) := Array2 N × Array2 N × Array2 N

def arrays (N : ℕ) : (Fin N → Cell) ≃ Arrays N where
  toFun x := (fun i => (x i).1, fun i => (x i).2.1, fun i => (x i).2.2)
  invFun x := fun i => (x.1 i, x.2.1 i, x.2.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

def endpoints (N : ℕ) : Array2 N ≃ (Model.Letter N → ℕ) where
  toFun c := fun x => if x.2 then (c x.1).1 else (c x.1).2
  invFun d := fun i => (d (i,true),d (i,false))
  left_inv _ := rfl
  right_inv d := by funext ⟨i,b⟩; cases b <;> rfl

def order [Nonempty (Model.Letter N)] (k : ℕ) (c : Array2 N) :
    Model.Sample (Model.Letter N) k → ℝ :=
  Extract.draw (2*k) (endpoints N c)

theorem order_law [Nonempty (Model.Letter N)] (k : ℕ) (c : Array2 N) :
    Law (order k c) := Extract.draw_law _ _

namespace Prior
variable (P : Prior C N ε)

def marginal (θ : Fin N → C) (v : C → ℝ) (t : ℝ) (c : Array2 N) :=
  ∏ i, pair t (P.u (θ i)) (v (θ i)) (c i)

theorem marginal_law (θ : Fin N → C) {v : C → ℝ} (hv : ∀ j, |v j| < 1)
    {t : ℝ} (ht : 0 ≤ t) :
    Law (P.marginal θ v t) :=
  independent_law _ (fun i => pair_law ht (P.u_pos (θ i)) (hv (θ i)))

theorem marginal_endpoints (θ : Fin N → C) (v : C → ℝ) (t : ℝ) :
    P.marginal θ v t = (fun a => ∏ x, poi (t * P.total θ * P.prob θ v x)
      (endpoints N a x)) := by
  have ht := (P.total_pos θ).ne'
  funext a
  rw [marginal,Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_bool]
  simp only [endpoints,Equiv.coe_fn_mk,prob,Bool.false_eq_true,ite_true,ite_false,pair,outer]
  congr 2 <;> field_simp

/-- This inequality is one-sided, since failure to supply the prefix leads to an
arbitrary completed string. It holds also for a requested length of zero. -/
theorem extracted [Nonempty (Model.Letter N)] (θ : Fin N → C) {v : C → ℝ}
    (hv : ∀ j, |v j| < 1) (k : ℕ) (x : Model.Sample (Model.Letter N) k) :
    (999/1000) * tensor (P.prob θ v) (2*k) x ≤
      Decision.mixture (P.marginal θ v (32*k)) (order k) x := by
  have hk : 16 * ((2*k : ℕ) : ℝ) ≤ 32 * (k : ℝ) * P.total θ := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (P.one_le θ) (Nat.cast_nonneg (α := ℝ) k)]
  have h := Extract.draw_lower_normalized (P.prob_law θ hv) hk x
  rw [← (endpoints N).tsum_eq] at h
  rw [Decision.mixture,accept,P.marginal_endpoints θ v (32*k)]
  exact h

end Prior
end Joint
#print axioms Joint.independent_law
#print axioms Joint.Prior.extracted
