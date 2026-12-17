module

public import Joint.DrawReplay

@[expose] public section

/-!
# Probability law of the deterministic replay

The raw input has a full independent tape in each row. Only trusted
entries of that tape are read. The other randomness is an independent
script, with one independent value for every time and possible prefix.
After fixing the script we will apply the original deterministic
soundness guarantee.
-/

noncomputable section
namespace Joint.Stage.Draw
open Rows Online Decision
open scoped Classical

private theorem pair_expect {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
    (u : I → A → ℝ) (v : I → B → ℝ) (F : (I → A × B) → ℝ) :
    accept (independent fun i => outer (u i) (v i)) F =
      accept (outer (independent u) (independent v)) (fun z => F (fun i => (z.1 i,z.2 i))) := by
  simp only [accept,tsum_fintype]
  apply Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow I (fun _ => A) (fun _ => B))
  intro t
  simp only [Equiv.arrowProdEquivProdArrow_apply,independent,outer,Finset.prod_mul_distrib]

private theorem eval_mass {A : Type} [Fintype A] (w : A → ℝ) (a : A) :
    accept w (fun b => point b a) = w a := by
  simp [accept,tsum_fintype,point,mul_ite]

variable {T N : ℕ} {D : Line T} {w : Entry → ℝ} {a : Kernel Entry T}

/-- Independent script entries drawn before seeing the trusted tape. -/
def scriptLaw (a : Kernel Entry T) : Script T → ℝ :=
  independent fun j => independent (a j)

theorem script_law (ha : Valid a) : Law (scriptLaw a) :=
  law_independent fun j => law_independent (ha.2 j)

private theorem answer_mass (hw : Law w) (ha : D.Authentic w a) (j : Fin T) (y : Trace T) :
    accept (outer (independent (a j)) w)
      (fun t => point (if D.auth j then t.2 else t.1 (cut j y)) (y j)) = a j y (y j) := by
  rw [avg_prod]
  by_cases h : D.auth j = true
  · simp only [ite_eq_left h,eval_mass,accept_const (law_independent (ha.1.2 j)),ha.2 j h y]
  · simp only [ite_eq_right h,accept_const hw]
    rw [coordinate_expect (ha.1.2 j) (cut j y) (fun z => point z (y j)),eval_mass,
      cut_kernel ha.1.1]

/-- For a fixed row, the pushforward of the script and independent
raw entries is the full prescribed product of predictable kernels. -/
theorem replay_law (hw : Law w) (ha : D.Authentic w a) :
    extract (outer (scriptLaw a) (tensor w T)) (fun z => replay D z.1 z.2) = product a := by
  funext y
  let F (j : Fin T) (t : (Trace T → Entry) × Entry) :=
    point (if D.auth j then t.2 else t.1 (cut j y)) (y j)
  have he := product_expect (fun j => outer (independent (a j)) w) F
  rw [pair_expect (fun j => independent (a j)) (fun _ => w)] at he
  change accept (outer (scriptLaw a) (tensor w T)) (fun z => point (replay D z.1 z.2) y) = _
  simp only [replay_atom]
  exact he.trans (Finset.prod_congr rfl (fun j _ => answer_mass hw ha j y))

/-- The independent row product is a mixture over complete scripts. No
mixing or conditioning on an actual realized history remains on the right. -/
theorem grid_replay {p : Fin N → Entry → ℝ} (hp : ∀ i, Law (p i))
    {a : Fin N → Kernel Entry T} (ha : ∀ i, D.Authentic (p i) (a i))
    (G : (Fin N → Trace T) → ℝ) :
    accept (independent fun i => product (a i)) G =
      accept (independent fun i => scriptLaw (a i)) (fun s =>
        accept (independent fun i => tensor (p i) T) (fun z =>
          G (fun i => replay D (s i) (z i)))) := by
  have he := independent_image
    (fun i => law_outer (script_law (ha i).1) (tensor_law (hp i) T))
    (fun _ z => replay D z.1 z.2) G
  rw [pair_expect (fun i => scriptLaw (a i)) (fun i => tensor (p i) T),avg_prod] at he
  simpa only [replay_law (hp _) (ha _)] using he.symm

end Joint.Stage.Draw

#print axioms Joint.Stage.Draw.replay_law
#print axioms Joint.Stage.Draw.grid_replay
