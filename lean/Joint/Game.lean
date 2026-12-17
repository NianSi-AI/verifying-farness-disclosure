module

public import Joint.LevelMain

@[expose] public section

/-!
# Complete strategies and one-message verification

The normal form may have an infinite space of prover strategies. Each
strategy includes the whole contingent plan, including its reaction to
public coins and all subsequent challenges. The payoff is the probability
of confirmation given a public string, the verifier's string, and the plan.
The verifier may use its string when generating challenges. No dependence
on a private history is available except through the choice of plan.

In the reverse direction the normal form is realized by one message.
The response strategies there include every randomized report.
-/

noncomputable section
namespace Joint.Game
open Model Decision Budget

variable {U S V W : Type}

/-- A normal form, after integrating protocol coins at fixed inputs. -/
structure Form (U S V W : Type) where
  plan : U → S → W
  value : U → V → W → ℝ
  bounded : ∀ u v w, 0 ≤ value u v w ∧ value u v w ≤ 1

namespace Form

variable (g : Form U S V W)

/-- The prover can choose a plan at each public observation. Its behavior
during play may depend on messages from the verifier. -/
def Sound (p : U → ℝ) (q : U → V → ℝ) (α : ℝ) : Prop :=
  ∀ d : U → W, accept p (fun u => accept (q u) (fun v => g.value u v (d u))) ≤ α

def honest (x : U × S × V) := g.value x.1 x.2.2 (g.plan x.1 x.2.1)

theorem test : Test g.honest := fun _ => g.bounded _ _ _

/-- Feed the strategy the output of any fixed public-data-dependent
fabrication. No maximization over the hidden input is allowed. -/
theorem imitate {p : U → ℝ} {q : U → V → ℝ} {α : ℝ}
    (hs : g.Sound p q α) : TableSound p q g.honest α :=
  fun d => hs fun u => g.plan u (d u)

end Form

/-- A one-message randomized strategy. -/
abbrev Report (S : Type) := {r : S → ℝ // Law r}

/-- Receive a report before any challenge. Flip a coin of the indicated
bias after observing the report. -/
def commit [Fintype S] (f : U × S × V → ℝ) (hf : Test f) :
    Form U S V (Report S) where
  plan _ s := ⟨point s,law_point s⟩
  value u v r := accept r.val fun s => f (u,s,v)
  bounded u v r := accept_range r.property fun s => hf (u,s,v)

@[simp]
theorem honest_commit [Fintype S] {f : U × S × V → ℝ} (hf : Test f) :
    (commit f hf).honest = f := by
  funext x
  rcases x with ⟨u,s,v⟩
  exact accept_point s fun s => f (u,s,v)

theorem sound_commit [Fintype U] [Fintype S] [Nonempty S] [Fintype V]
    {p : U → ℝ} {q : U → V → ℝ} {f : U × S × V → ℝ} {α : ℝ}
    (hp : Law p) (hf : Test f) (h : TableSound p q f α) :
    (commit f hf).Sound p q α := by
  intro d
  have h' := (public_minimax hp q f α).1.mp h (fun u => (d u).val) (fun u => (d u).property)
  rw [accept_experiment] at h'
  refine le_trans (accept_mono hp ?_) h'
  intro u
  change accept (q u) (fun v => accept (d u).val fun s => f (u,s,v)) ≤ _
  simp only [payoff, accept, tsum_fintype, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply le_of_eq
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun v _ => mul_left_comm _ _ _

variable {k n h m t : ℕ} {ε : ℝ}
abbrev LawVec (n : ℕ) := Fin n → ℝ

/-- The same mechanism at all laws, with arbitrary side conditions on
the null and the alternative. -/
def Can (n h m t : ℕ) (ε : ℝ) (N : LawVec n → Prop) (A : LawVec n → LawVec n → Prop) :=
  ∃ (W : Type) (g : Form (Sample (Fin n) h) (Sample (Fin n) m) (Sample (Fin n) t) W),
    (∀ p, Law p → N p → g.Sound (sample p p h) (fun _ => sample p p t) (1/3)) ∧
    (∀ p q, Law p → Law q → ε ≤ Model.dist p q → A p q →
      2/3 ≤ accept (outer (sample p q h) (outer (sample p q m) (sample p q t))) g.honest)

theorem reduce (hn : 2 ≤ n) (h m t : ℕ) (ε : ℝ)
    (N : LawVec n → Prop) (A : LawVec n → LawVec n → Prop) :
    Can n h m t ε N A ↔
    ∃ f : Sample (Fin n) h × Sample (Fin n) m × Sample (Fin n) t → ℝ,
      Test f ∧
      (∀ p, Law p → N p → TableSound (sample p p h) (fun _ => sample p p t) f (1/3)) ∧
      (∀ p q, Law p → Law q → ε ≤ Model.dist p q → A p q →
        2/3 ≤ accept (outer (sample p q h) (outer (sample p q m) (sample p q t))) f) := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  constructor
  · rintro ⟨W,g,hs,hc⟩
    exact ⟨g.honest,g.test,fun p hp hN => g.imitate (hs p hp hN),hc⟩
  · rintro ⟨f,hf,hs,hc⟩
    refine ⟨_,commit f hf,fun p hp hN =>
      sound_commit (sample_law hp hp h) hf (hs p hp hN),?_⟩
    rwa [honest_commit]

theorem unrestricted (hn : 2 ≤ n) (h m t : ℕ) (ε : ℝ) :
    Can n h m t ε (fun _ => True) (fun _ _ => True) ↔ Feasible n h m t ε := by
  simp only [reduce hn, Feasible, true_implies]

theorem all_budgets (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/4) :
    (score n h m t ε ≤ 1/10^14 → ¬ Can n h m t ε (fun _ => True) (fun _ _ => True)) ∧
    (10^8 ≤ score n h m t ε → Can n h m t ε (fun _ => True) (fun _ _ => True)) := by
  rw [unrestricted hn]
  exact joint_boundary hn he he'

theorem all_profiles (hn : 2 ≤ n) (hk : 1 ≤ k) (he : 0 < ε) (he' : ε ≤ 1/4) :
    (profileScore k n h m t ε ≤ 1/10^60 →
      ¬ Can n h m t ε (fun p => Levels k p p) (Levels k)) ∧
    (10^18 ≤ profileScore k n h m t ε →
      Can n h m t ε (fun _ => True) (Levels k)) := by
  simp only [reduce hn, true_implies]
  exact profile_boundary hn hk he he'

end Joint.Game
#print axioms Joint.Game.reduce
#print axioms Joint.Game.all_budgets
#print axioms Joint.Game.all_profiles
