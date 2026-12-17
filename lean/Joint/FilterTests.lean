module

public import Joint.FilterWins

@[expose] public section

/-!
# A single, accuracy-independent table

Combine the two tests at each of two training lengths by pointwise
maximum. This is a randomized test in the same finite experiment. Each
fixed report table faces the sum of four size bounds, and the same input
table dominates any of the four guaranteed powers.
-/
noncomputable section
namespace Joint.Online.Training
open Model Budget

variable {n h m t K v : ℕ} {α β : ℝ}

abbrev PairLaw (n : ℕ) := (Fin n → ℝ) → (Fin n → ℝ) → Prop

def covers (n h m t : ℕ) (α : ℝ) (A : PairLaw n) :=
  ∃ f : Sample (Fin n) h × Sample (Fin n) m × Sample (Fin n) t → ℝ,
    Test f ∧
    (∀ p : Fin n → ℝ, Law p →
      Decision.TableSound (sample p p h) (fun _ => sample p p t) f α) ∧
    (∀ p q : Fin n → ℝ, Law p → Law q → A p q →
      2/3 ≤ accept (outer (sample p q h) (outer (sample p q m) (sample p q t))) f)

theorem covers.join {A B : PairLaw n}
    (ha : covers n h m t α A) (hb : covers n h m t β B) :
    covers n h m t (α+β) (fun p q => A p q ∨ B p q) := by
  obtain ⟨f,hf,hs,hp⟩ := ha
  obtain ⟨g,hg,ht,hq⟩ := hb
  refine ⟨fun i => max (f i) (g i),
    fun i => ⟨(hf i).1.trans (le_max_left _ _),max_le (hf i).2 (hg i).2⟩,?_,?_⟩
  · intro p h₀ u
    refine le_trans ?_ (add_le_add (hs p h₀ u) (ht p h₀ u))
    rw [← mean_add]
    apply Decision.accept_mono (sample_law h₀ h₀ h)
    intro x
    unfold Decision.payoff
    rw [← mean_add]
    apply Decision.accept_mono (sample_law h₀ h₀ t)
    intro y
    exact max_le (le_add_of_nonneg_right (hg _).1) (le_add_of_nonneg_left (hf _).1)
  · intro p q h₁ h₂ hor
    have hw := (sample_law h₁ h₂ h).outer ((sample_law h₁ h₂ m).outer (sample_law h₁ h₂ t))
    rcases hor with h₃|h₃
    · exact (hp p q h₁ h₂ h₃).trans (Decision.accept_mono hw (fun _ => le_max_left _ _))
    · exact (hq p q h₁ h₂ h₃).trans (Decision.accept_mono hw (fun _ => le_max_right _ _))

theorem covers.one (f : Draws (Fin n) K → Fin n → ℝ)
    (hb : (K=m ∧ v=t) ∨ K+v=h+t) :
    covers n h m t (1/16) (fun p q => 2/3 ≤ power p q v f) := by
  obtain ⟨g,hg,hs,he⟩ := realize (f := fun x => checkScore (f x) (v := v))
    (fun x => test_checkScore _ _) (fun _ hp x => null_checkScore hp (f x) v) hb
  refine ⟨g,hg,hs,?_⟩
  intro p q hp hq hd
  rw [he p q hp hq]
  exact hd

theorem covers.pair (hb : (K=m ∧ v=t) ∨ K+v=h+t) :
    covers n h m t (1/8) (fun p q => wins p q K v) := by
  have hs : K/2+(K-K/2)=K := by omega
  rw [show (1:ℝ)/8=1/16+1/16 by norm_num]
  exact (covers.one (@learn (Fin n) K) hb).join
    (covers.one (filtered (K/2) (K-K/2)) (by rw [hs]; exact hb))

theorem covers.four (n h m t : ℕ) :
    covers n h m t (1/4) (fun p q => wins p q (front h t) (back h t) ∨ wins p q m t) := by
  rw [show (1:ℝ)/4=1/8+1/8 by norm_num]
  exact (covers.pair (Or.inr (split_lengths h t))).join (covers.pair (Or.inl ⟨rfl,rfl⟩))

end Joint.Online.Training
#print axioms Joint.Online.Training.covers.four

