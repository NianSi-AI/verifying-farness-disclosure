module

public import Joint.FilterSeparation

@[expose] public section

/-!
# Winning one of four fixed tests

We use no oracle that knows which masses are present. The disjunction
is in the proof of power, not in the input to the test.
-/
noncomputable section
namespace Joint.Online.Training
open Budget Model
open scoped Classical

variable {n h m t K v : ℕ} {ε : ℝ} {p q : Fin n → ℝ}

theorem Plan.obstruction (H : Plan n K v ε) (hp : Law p) (hq : Law q)
    (hn : 0 < (n:ℝ)) (he : 0 < ε) (he' : ε ≤ 1/4) (hd : ε ≤ Model.dist p q)
    (hmiss : ¬ wins p q K v) :
    ∃ i j, 0 < p j+q j ∧ p j+q j < p i+q i ∧ inside n K v ε (p i+q i) :=
  forced_letter hp hq hn H.hk H.hkn H.hv H.hvk he he' hd H.budget hmiss

theorem Plan.single (H : Plan n K v ε) (hp : Law p) (hq : Law q)
    (hn : 0 < (n:ℝ)) (he : 0 < ε) (he' : ε ≤ 1/4) (hd : ε ≤ Model.dist p q)
    (hl : Levels 1 p q) : wins p q K v := by
  by_contra hx
  obtain ⟨i,j,hj,hij,_⟩ := H.obstruction hp hq hn he he' hd hx
  obtain ⟨s,hs,hmem⟩ := hl
  exact hij.ne (Finset.card_le_one.mp hs _ (hmem j hj.ne') _ (hmem i (hj.trans hij).ne'))

theorem one_wins (hp : Law p) (hq : Law q)
    (hn : 0 < (n:ℝ)) (he : 0 < ε) (he' : ε ≤ 1/4) (hd : ε ≤ Model.dist p q)
    (hl : Levels 1 p q) (hF : score n h m t ε < 10^8) (h₁ : 10^14 ≤ flatScore n h m t ε) :
    wins p q (front h t) (back h t) ∨ wins p q m t := by
  have hfirst (hu : 10^14 ≤ trusted n h t ε) :=
    (trusted_plan hn he he' hF hu).single hp hq hn he he' hd hl
  rcases le_max_iff.mp h₁ with hu|hg
  · exact Or.inl (hfirst hu)
  · rcases le_total m (h+t) with hm|hm
    · exact Or.inl (hfirst (hg.trans (second_to_first hm)))
    · exact Or.inr ((second_plan hn he he' hF hg (by omega)).single hp hq hn he he' hd hl)

theorem three_members {s : Finset ℝ} {x y z : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (hxy : x < y) (hyz : y < z) : 3 ≤ s.card := by
  have ht : ({x,y,z} : Finset ℝ) ⊆ s := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> assumption
  have h₁ : x ∉ ({y,z} : Finset ℝ) := by simp [hxy.ne,(hxy.trans hyz).ne]
  have h₂ := Finset.card_le_card ht
  rw [Finset.card_insert_of_notMem h₁,Finset.card_pair hyz.ne] at h₂
  exact h₂

theorem two_wins (hp : Law p) (hq : Law q)
    (hn : 0 < (n:ℝ)) (he : 0 < ε) (he' : ε ≤ 1/4) (hd : ε ≤ Model.dist p q)
    (hl : Levels 2 p q) (hF : score n h m t ε < 10^8) (h₂ : 10^18 ≤ twoScore n h m t ε) :
    wins p q (front h t) (back h t) ∨ wins p q m t := by
  obtain ⟨ht,hm,hx⟩ := extra hn he he' hF h₂
  by_contra! ha
  obtain ⟨i,_,_,_,hi⟩ := ht.obstruction hp hq hn he he' hd ha.1
  obtain ⟨j,k,hk,hkj,hj⟩ := hm.obstruction hp hq hn he he' hd ha.2
  have hji := not_overlap ht.hk hx hi hj
  obtain ⟨s,hs,hmem⟩ := hl
  have hJ := hk.trans hkj
  have hcard := three_members (hmem k hk.ne') (hmem j hJ.ne') (hmem i (hJ.trans hji).ne')
    hkj hji
  omega

theorem default_wins (hp : Law p) (hq : Law q) (hn : 2 ≤ n)
    (he : 0 < ε) (he' : ε ≤ 1/4) (hd : ε ≤ Model.dist p q)
    (hF : 10^8 ≤ score n h m t ε) :
    wins p q (front h t) (back h t) ∨ wins p q m t := by
  obtain ⟨k,v,hk,hv,hbud,hs⟩ := precise_allocation hn he he' hF
  have hl := energy_bound hp hq hk he hd
  rw [Fintype.card_fin] at hl
  obtain ⟨h₁,h₂,h₃⟩ := hs _ hl
  have hw : wins p q k v :=
    Or.inl (honest hp hq hk hv he hd h₁ h₂ (by rwa [Fintype.card_fin]))
  rcases hbud with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inr hw
  · exact Or.inl hw

end Joint.Online.Training
#print axioms Joint.Online.Training.default_wins
#print axioms Joint.Online.Training.one_wins
#print axioms Joint.Online.Training.two_wins
