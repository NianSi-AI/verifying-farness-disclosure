module

public import Joint.Dialogue

@[expose] public section

/-!
# One-question implementation against arbitrary randomized replies

Silence contributes zero. The tapes have no need to remain hidden from
the prover, because the judge does not consult them before the terminal
independent lottery. The same program works with every distribution on
the tapes admitting integration against its finite answer probabilities.
-/

noncomputable section
namespace Joint.Dialogue
open Game Model Budget Decision
open scoped Classical

variable {U S V C P D : Type} {f : U × S × V → ℝ} {c : Coins C P D}

def fixedTape : Coins Unit Unit Unit where
  average f := (f ((),(),())).val
  bounded f := (f ((),(),())).property

theorem fixed_law (B : Type) [Fintype B] : fixedTape.FiniteLaw B := by
  intro g
  exact ⟨point (g () ()),law_point _,fun f => (accept_point _ (fun b => (f b).val)).symm⟩

def ask (hf : Test f) : Judge U V C D Unit S
  | _,_,_,_,[] => Sum.inl ()
  | u,v,_,_,(_,s)::_ => Sum.inr ⟨f (u,s,v),hf _⟩

def tell : U → S → Plan C P Unit S := fun _ s _ _ _ _ => some s

def pay (hf : Test f) (u : U) (v : V) : Option S → Reward
  | none => no
  | some s => ⟨f (u,s,v),hf _⟩

theorem ends (hf : Test f) (u : U) (v : V) (w : Plan C P Unit S) (z : C × P × D) :
    outcome (ask hf) w u v z = pay hf u v (w z.1 z.2.1 [] ()) := by
  apply concluded (m := 2)
  cases he : w z.1 z.2.1 [] () <;> simp [path,ask,he,pay]

theorem honest_one (hf : Test f) (hl : c.FiniteLaw (Option S)) :
    (form c (ask hf) tell).honest = f := by
  funext x
  obtain ⟨u,s,v⟩ := x
  obtain ⟨p,hp,hg⟩ := hl fun _ _ => none
  have h := hg (fun _ => (⟨f (u,s,v),hf _⟩ : Reward))
  rw [accept_const hp] at h
  change c.average (fun z => outcome (ask hf) (tell u s) u v z) = _
  simp only [ends,tell,pay]
  exact h

private theorem silence_bound [Fintype S] [Nonempty S] [Fintype V]
    (q : U → V → ℝ) (hq : ∀ u, Law (q u)) (hf : Test f) (u : U) (b : Option S) :
    accept (q u) (fun v => (pay hf u v b).val) ≤ best q f u := by
  cases b with
  | some s => exact Finset.le_sup' (payoff q f u) (Finset.mem_univ s)
  | none =>
    obtain ⟨s⟩ := (inferInstance : Nonempty S)
    have h : 0 ≤ payoff q f u s := (accept_range (hq u) fun v => hf (u,s,v)).1
    change accept (q u) (fun _ => (0:ℝ)) ≤ _
    rw [accept_const (hq u)]
    exact h.trans (Finset.le_sup' _ (Finset.mem_univ s))

theorem sound_one [Fintype U] [Fintype S] [Nonempty S] [Fintype V]
    {p : U → ℝ} {q : U → V → ℝ} {α : ℝ}
    (hp : Law p) (hq : ∀ u, Law (q u)) (hf : Test f)
    (hl : c.FiniteLaw (Option S)) (hs : TableSound p q f α) :
    (form c (ask hf) tell).Sound p q α := by
  intro d
  refine le_trans (accept_mono hp ?_) (table_to_best hs)
  intro u
  obtain ⟨k,hk,hg⟩ := hl fun e o => d u e o [] ()
  have he (v : V) :
      (form c (ask hf) tell).value u v (d u) =
        accept k (fun b => (pay hf u v b).val) := by
    change c.average (fun z => outcome (ask hf) (d u) u v z) = _
    simp only [ends]
    exact hg (pay hf u v)
  simp only [he]
  have ht := accept_mono hk (silence_bound q hq hf u)
  rw [accept_const hk] at ht
  refine le_trans (le_of_eq ?_) ht
  simp only [accept, tsum_fintype, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun v _ => mul_left_comm _ _ _

variable {k n h m t : ℕ} {ε : ℝ}

theorem realize (hn : 2 ≤ n) {N : LawVec n → Prop} {G : LawVec n → LawVec n → Prop}
    (hg : Can n h m t ε N G) :
    ∃ (f : Str n h × Str n m × Str n t → ℝ) (hf : Test f),
      ∀ (C P D : Type) (c : Coins C P D), c.FiniteLaw (Option (Str n m)) →
        Works N G ε c (ask hf) tell := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨f,hf,hs,hc⟩ := (reduce hn h m t ε N G).mp hg
  refine ⟨f,hf,?_⟩
  intro C P D c hl
  constructor
  · intro p hp hN
    exact sound_one (sample_law hp hp h) (fun _ => sample_law hp hp t)
      hf hl (hs p hp hN)
  · intro p q hp hq hd hG
    change 2/3 ≤ accept _ (form c (ask hf) tell).honest
    rw [honest_one hf hl]
    exact hc p q hp hq hd hG

theorem unrestricted_upper (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/4)
    (hs : 10^8 ≤ score n h m t ε) :
    ∃ (f : Str n h × Str n m × Str n t → ℝ) (hf : Test f),
      ∀ (C P D : Type) (c : Coins C P D), c.FiniteLaw (Option (Str n m)) →
        Works (fun _ => True) (fun _ _ => True) ε c (ask hf) tell :=
  realize hn ((all_budgets hn he he').2 hs)

theorem profile_upper (hn : 2 ≤ n) (hk : 1 ≤ k) (he : 0 < ε) (he' : ε ≤ 1/4)
    (hs : 10^18 ≤ profileScore k n h m t ε) :
    ∃ (f : Str n h × Str n m × Str n t → ℝ) (hf : Test f),
      ∀ (C P D : Type) (c : Coins C P D), c.FiniteLaw (Option (Str n m)) →
        Works (fun _ => True) (Levels k) ε c (ask hf) tell :=
  realize hn ((all_profiles hn hk he he').2 hs)

end Joint.Dialogue
#print axioms Joint.Dialogue.realize
#print axioms Joint.Dialogue.unrestricted_upper
#print axioms Joint.Dialogue.profile_upper
