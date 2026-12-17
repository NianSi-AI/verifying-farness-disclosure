module

public import Joint.Game

@[expose] public section

/-!
# An extensive-form lower bound with arbitrarily many turns

Both parties have access to a public tape. Each also has a private tape.
The verifier sees its blind string throughout and can ask questions based
on it. A reply includes the entire preceding transcript in its input.
Silence or an infinite play without a terminal decision has payoff zero.
A terminal decision may use an extra independent Bernoulli lottery.

Only the range of the coin average is used for the impossibility result.
For the one-question witness, the only additional property needed is
integration of functions of a single finite answer, including silence.
-/

noncomputable section
namespace Joint.Dialogue
open Game Model Budget Decision
open scoped Classical

abbrev Reward := {x : ℝ // 0 ≤ x ∧ x ≤ 1}
def no : Reward := ⟨0,by norm_num⟩

variable {U S V C P D A B : Type}

/-- C is public, P belongs to the prover, D belongs to the verifier.
The averaging rule is the same at every input. -/
structure Coins (C P D : Type) where
  average : ((C × P × D) → Reward) → ℝ
  bounded : ∀ f, 0 ≤ average f ∧ average f ≤ 1

/-- A finite-answer law under the tapes, independent of the data.
The lower theorem will not require this axiom. -/
def Coins.FiniteLaw (c : Coins C P D) (B : Type) : Prop :=
  ∀ g : C → P → B, ∃ p : B → ℝ, Law p ∧
    ∀ f : B → Reward, c.average (fun z => f (g z.1 z.2.1)) =
      accept p (fun b => (f b).val)

abbrev Log (A B : Type) := List (A × B)
abbrev Plan (C P A B : Type) := C → P → Log A B → A → Option B
abbrev Judge (U V C D A B : Type) := U → V → C → D → Log A B → A ⊕ Reward

/-- First n turns, where a turn is a verifier action followed, for a
question, by a prover action. Most recent question and answer come first. -/
def path (j : Judge U V C D A B) (w : Plan C P A B)
    (u : U) (v : V) (z : C × P × D) : ℕ → Log A B ⊕ Reward
  | 0 => Sum.inl []
  | n+1 =>
    match path j w u v z n with
    | Sum.inr r => Sum.inr r
    | Sum.inl l =>
      match j u v z.1 z.2.2 l with
      | Sum.inr r => Sum.inr r
      | Sum.inl a =>
        match w z.1 z.2.1 l a with
        | none => Sum.inr no
        | some b => Sum.inl ((a,b)::l)

/-- Any terminal value is permanent. -/
theorem stable (j : Judge U V C D A B) (w : Plan C P A B)
    (u : U) (v : V) (z : C × P × D) {r : Reward} {m n : ℕ}
    (hm : path j w u v z m = Sum.inr r) (hle : m ≤ n) :
    path j w u v z n = Sum.inr r := by
  induction n, hle using Nat.le_induction with
  | base => exact hm
  | succ n _ ih => rw [path,ih]

def outcome (j : Judge U V C D A B) (w : Plan C P A B)
    (u : U) (v : V) (z : C × P × D) : Reward :=
  if e : ∃ r, ∃ n, path j w u v z n = Sum.inr r then Classical.choose e else no

theorem concluded (j : Judge U V C D A B) (w : Plan C P A B)
    (u : U) (v : V) (z : C × P × D) {r : Reward} {m : ℕ}
    (hm : path j w u v z m = Sum.inr r) : outcome j w u v z = r := by
  have e : ∃ r, ∃ n, path j w u v z n = Sum.inr r := ⟨r,m,hm⟩
  rw [outcome, dite_eq_left e]
  obtain ⟨n,hn⟩ := Classical.choose_spec e
  exact Sum.inr.inj ((stable j w u v z hn (le_max_right m n)).symm.trans
    (stable j w u v z hm (le_max_left m n)))

def form (c : Coins C P D) (j : Judge U V C D A B) (a : U → S → Plan C P A B) :
    Form U S V (Plan C P A B) where
  plan := a
  value u v w := c.average (outcome j w u v)
  bounded _ _ _ := c.bounded _

variable {k n h m t : ℕ} {ε : ℝ}
abbrev Str (n h : ℕ) := Sample (Fin n) h

/-- The adversary can have any reaction rule for every public input,
at each null separately. -/
def Works (N : LawVec n → Prop) (G : LawVec n → LawVec n → Prop)
    (ε : ℝ) (c : Coins C P D) (j : Judge (Str n h) (Str n t) C D A B)
    (a : Str n h → Str n m → Plan C P A B) : Prop :=
  (∀ p, Law p → N p → ∀ w : Str n h → Plan C P A B,
    accept (sample p p h) (fun u => accept (sample p p t) fun v =>
      c.average (outcome j (w u) u v)) ≤ 1/3) ∧
  (∀ p q, Law p → Law q → ε ≤ Model.dist p q → G p q →
    2/3 ≤ accept (outer (sample p q h) (outer (sample p q m) (sample p q t)))
      (fun x => c.average (outcome j (a x.1 x.2.1) x.1 x.2.2)))

theorem to_normal {N : LawVec n → Prop} {G : LawVec n → LawVec n → Prop}
    {c : Coins C P D} {j : Judge (Str n h) (Str n t) C D A B}
    {a : Str n h → Str n m → Plan C P A B} (hs : Works N G ε c j a) :
    Can n h m t ε N G :=
  ⟨_,form c j a,hs⟩

theorem impossible (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/4)
    (hs : score n h m t ε ≤ 1/10^14)
    (c : Coins C P D) (j : Judge (Str n h) (Str n t) C D A B)
    (a : Str n h → Str n m → Plan C P A B) :
    ¬ Works (fun _ => True) (fun _ _ => True) ε c j a :=
  fun hf => (all_budgets hn he he').1 hs (to_normal hf)

theorem impossible_profiles (hn : 2 ≤ n) (hk : 1 ≤ k) (he : 0 < ε) (he' : ε ≤ 1/4)
    (hs : profileScore k n h m t ε ≤ 1/10^60)
    (c : Coins C P D) (j : Judge (Str n h) (Str n t) C D A B)
    (a : Str n h → Str n m → Plan C P A B) :
    ¬ Works (fun p => Levels k p p) (Levels k) ε c j a :=
  fun hf => (all_profiles hn hk he he').1 hs (to_normal hf)

end Joint.Dialogue
#print axioms Joint.Dialogue.impossible
#print axioms Joint.Dialogue.impossible_profiles
