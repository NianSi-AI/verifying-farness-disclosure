module

public import Joint.OneQuestion

@[expose] public section

/-!
# Exact strategic equivalence and a concrete family of tape laws
-/

noncomputable section
namespace Joint.Dialogue
open Game Decision Model Budget
open scoped Classical

variable {C P D S B : Type}

def finiteCoins {p : C × P × D → ℝ} (hp : Law p) : Coins C P D where
  average f := accept p fun z => (f z).val
  bounded f := accept_range hp fun z => (f z).property

theorem finite_coins_law [Fintype C] [Fintype P] [Fintype D]
    {p : C × P × D → ℝ} (hp : Law p) (B : Type) [Fintype B] :
    (finiteCoins hp).FiniteLaw B := by
  intro g
  let t := fun z : C × P × D => g z.1 z.2.1
  let q := fun b => ∑ z, if t z = b then p z else 0
  have h (f : B → ℝ) : accept p (fun z => f (t z)) = accept q f := by
    simp only [accept,tsum_fintype,q,Finset.sum_mul,ite_mul,zero_mul]
    conv_rhs => rw [Finset.sum_comm]
    simp
  have hm : ∑ b, q b = 1 := by
    have h1 := (h (fun _ => 1)).symm.trans (accept_const hp _)
    simpa only [accept,tsum_fintype,mul_one] using h1
  refine ⟨q,⟨?_,hm ▸ hasSum_fintype q⟩,fun f => h (fun b => (f b).val)⟩
  intro b
  exact Finset.sum_nonneg fun z _ => ite_nonneg (hp.1 _) le_rfl

variable {n h m t k : ℕ} {ε : ℝ}

/-- Existence of a dialogue, with any number of questions. Even the
boundedness relaxation of coin integration gives exactly the same
existence predicate. An actual one-question implementation for *all*
finite answer laws is supplied by 'realize'. -/
def Possible (n h m t : ℕ) (ε : ℝ) (N : LawVec n → Prop)
    (G : LawVec n → LawVec n → Prop) :=
  ∃ (C P D A B : Type) (c : Coins C P D) (j : Judge (Str n h) (Str n t) C D A B)
      (a : Str n h → Str n m → Plan C P A B), Works N G ε c j a

theorem iff_normal (hn : 2 ≤ n) (h m t : ℕ) (ε : ℝ) (N : LawVec n → Prop)
    (G : LawVec n → LawVec n → Prop) :
    Possible n h m t ε N G ↔ Can n h m t ε N G := by
  constructor
  · rintro ⟨C,P,D,A,B,c,j,a,hw⟩
    exact to_normal hw
  · intro hg
    obtain ⟨f,hf,hs⟩ := realize hn hg
    exact ⟨_,_,_,_,_,fixedTape,ask hf,tell,hs _ _ _ fixedTape (fixed_law _)⟩

theorem iff_unrestricted (hn : 2 ≤ n) (h m t : ℕ) (ε : ℝ) :
    Possible n h m t ε (fun _ => True) (fun _ _ => True) ↔
      Feasible n h m t ε :=
  (iff_normal hn h m t ε _ _).trans (unrestricted hn h m t ε)

theorem unrestricted_boundary (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/4) :
    (score n h m t ε ≤ 1/10^14 →
      ¬ Possible n h m t ε (fun _ => True) (fun _ _ => True)) ∧
    (10^8 ≤ score n h m t ε →
      Possible n h m t ε (fun _ => True) (fun _ _ => True)) := by
  rw [iff_unrestricted hn]
  exact joint_boundary hn he he'

theorem level_boundary (hn : 2 ≤ n) (hk : 1 ≤ k) (he : 0 < ε) (he' : ε ≤ 1/4) :
    (profileScore k n h m t ε ≤ 1/10^60 →
      ¬ Possible n h m t ε (fun p => Levels k p p) (Levels k)) ∧
    (10^18 ≤ profileScore k n h m t ε →
      Possible n h m t ε (fun _ => True) (Levels k)) := by
  simp only [iff_normal hn]
  exact all_profiles hn hk he he'

end Joint.Dialogue
#print axioms Joint.Dialogue.finite_coins_law
#print axioms Joint.Dialogue.iff_unrestricted
#print axioms Joint.Dialogue.unrestricted_boundary
#print axioms Joint.Dialogue.level_boundary
