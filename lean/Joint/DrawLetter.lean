module

public import Joint.DrawOdds
public import Joint.Profiles

@[expose] public section

/-!
# Laws of the signed letters

The two sources are the embedded singleton label and its sign reversal.
Pooled probabilities are normalized odds. Zero odds and unused letters
make no contribution to the support budget or to total variation.
-/

noncomputable section
namespace Joint.Stage.Draw
open Model Model.PairEmbedding
open scoped Classical

variable {N s n : ℕ} {u b : Fin N → ℝ}

theorem Good.letter_law (hu : Good s u) (hb : ∀ i, |b i| ≤ 1) : Law (letterLaw u b) := by
  have ht := hu.total_pos
  refine ⟨fun y => ?_, ?_⟩
  · have h₀ := hu.1 y.1
    obtain ⟨hl,hh⟩ := abs_le.mp (hb y.1)
    have hx : 0 ≤ (if y.2 then 1+b y.1 else 1-b y.1) := by split <;> linarith
    unfold letterLaw weight
    positivity
  · convert hasSum_fintype (letterLaw u b) using 1
    rw [Fintype.sum_prod_type]
    have h (i : Fin N) : ∑ c : Bool, letterLaw u b (i,c) = u i / (∑ j, u j) := by
      simp only [Fintype.sum_bool,letterLaw,weight,ite_true,Bool.false_eq_true,ite_false]
      ring
    simp_rw [h]
    simp only [div_eq_mul_inv,← Finset.sum_mul,mul_inv_cancel₀ ht.ne']

theorem pooled (u b : Fin N → ℝ) (y : Letter N) :
    letterLaw u b y + letterLaw u b (Model.flip y) = u y.1 / (∑ i, u i) := by
  cases hc : y.2 <;> simp [letterLaw,weight,Model.flip,hc] <;> ring

theorem zero_symmetric (u : Fin N → ℝ) :
    (fun y => letterLaw u (fun _ => 0) (Model.flip y)) = letterLaw u (fun _ => 0) := by
  funext y
  simp [letterLaw,weight,Model.flip]

theorem Good.levels (hu : Good s u) (b : Fin N → ℝ) :
    Levels s (letterLaw u b) (fun y => letterLaw u b (Model.flip y)) := by
  obtain ⟨A,hA,hmem⟩ := hu.2.2.2
  refine ⟨A.image (fun a => a / (∑ i, u i)), Finset.card_image_le.trans hA, ?_⟩
  intro y h
  rw [pooled] at h ⊢
  have hne : u y.1 ≠ 0 := by
    intro he
    simp only [he,zero_div,ne_eq,not_true_eq_false] at h
  exact Finset.mem_image.mpr ⟨u y.1,hmem _ hne,rfl⟩

/-- The factor one half in total variation cancels the two opposite
endpoints in each pair. -/
theorem Good.distance (hu : Good s u) (b : Fin N → ℝ) :
    Model.dist (letterLaw u b) (fun y => letterLaw u b (Model.flip y)) =
      (∑ i, u i * |b i|) / (∑ i, u i) := by
  have h (i : Fin N) :
      (∑ c : Bool, |letterLaw u b (i,c) - letterLaw u b (Model.flip (i,c))|) =
        u i * |b i| * (2 / (∑ j, u j)) := by
    rw [Fintype.sum_bool]
    have hd : letterLaw u b (i,true) - letterLaw u b (i,false) = u i*b i/(∑ j, u j) := by
      simp only [letterLaw,weight,ite_true,Bool.false_eq_true,ite_false]
      ring
    change |letterLaw u b (i,true) - letterLaw u b (i,false)| +
      |letterLaw u b (i,false) - letterLaw u b (i,true)| = _
    rw [abs_sub_comm (letterLaw u b (i,false)),hd,abs_div,abs_mul,
      abs_of_nonneg (hu.1 _),abs_of_pos hu.total_pos]
    ring
  rw [Model.dist,Fintype.sum_prod_type]
  simp_rw [h]
  rw [← Finset.sum_mul]
  ring

theorem sends_pad (e : Letter N ↪ Fin n) (r : Letter N → ℝ) : Sends e r (pad e r) := by
  intro f
  simp only [accept,tsum_fintype]
  apply Fintype.sum_of_injective e e.injective
  · intro i hi
    rw [pad_zero e r hi,zero_mul]
  · intro y
    rw [pad_apply]

theorem sends_other (e : Letter N ↪ Fin n) (r : Letter N → ℝ) :
    Sends (fun y => e (Model.flip y)) r (pad e (fun y => r (Model.flip y))) := by
  intro f
  rw [← sends_pad e (fun y => r (Model.flip y)) f]
  let d : Equiv.Perm (Letter N) := ⟨Model.flip,Model.flip,Model.flip_flip,Model.flip_flip⟩
  simp only [accept,tsum_fintype]
  apply Fintype.sum_equiv d
  intro y
  change r y * f (e (Model.flip y)) = r (Model.flip (Model.flip y)) * f (e (Model.flip y))
  rw [Model.flip_flip]

end Joint.Stage.Draw

#print axioms Joint.Stage.Draw.Good.letter_law
#print axioms Joint.Stage.Draw.Good.levels
#print axioms Joint.Stage.Draw.Good.distance
#print axioms Joint.Stage.Draw.sends_other
