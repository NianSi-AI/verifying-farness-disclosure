module

public import Joint.DrawRead

@[expose] public section

/-!
# Forward and backward selection of columns

Order the usable columns inside the prefix ending at each private
deadline. Its k-th member has the same rank among *all* usable columns,
so the locally chosen positions for distinct requests cannot collide.
Reversing both requests and columns turns the same fact into the
reconstruction deadline for the trusted tape.
-/
noncomputable section
namespace Joint.Stage.Draw

variable {t : ℕ} {b : Tape Bool t}

/-- True denotes the first source of a pair. -/
abbrev Request (t : ℕ) := Fin t × Bool

def ordinal (z : Request t) : ℕ := 2*z.1.val + if z.2 then 0 else 1

theorem ordinal_injective : Function.Injective (ordinal (t := t)) := by
  rintro ⟨i,c⟩ ⟨j,d⟩ h
  cases c <;> cases d <;> simp [ordinal] at h ⊢ <;> omega

/-- Column indices in the first q blocks. -/
def front (t q : ℕ) : Finset (Fin (64*t)) := Finset.univ.filter fun j => j.val < 64*q

theorem card_front {q : ℕ} (hq : q ≤ t) : (front t q).card = 64*q := by
  let e : Fin (64*q) ↪ Fin (64*t) := Fin.castLEEmb (Nat.mul_le_mul_left 64 hq)
  have h : front t q = Finset.univ.map e := by
    ext j
    simp only [front, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hj => ⟨⟨j,hj⟩,rfl⟩, fun ⟨i,hi⟩ => hi ▸ i.isLt⟩
  rw [h,Finset.card_map,Finset.card_fin]

def hits (b : Tape Bool t) (q : ℕ) := (front t q).filter fun j => b j = true

def Enough (b : Tape Bool t) := ∀ i : Fin t, 2*(i.val+1) ≤ (hits b (i.val+1)).card

theorem mem_hits {q : ℕ} {j : Fin (64*t)} :
    j ∈ hits b q ↔ j.val < 64*q ∧ b j = true := by
  simp only [hits,front,Finset.mem_filter,Finset.mem_univ,true_and]

/-- The rank is measured in the full tape and counts strict predecessors. -/
def before (b : Tape Bool t) (j : Fin (64*t)) :=
  (Finset.univ.filter fun k => k < j ∧ b k = true).card

theorem before_position (b : Tape Bool t) (q : ℕ) (i : Fin (hits b q).card) :
    before b ((hits b q).orderEmbOfFin rfl i) = i.val := by
  let e := (hits b q).orderEmbOfFin rfl
  have hm (j) : (e j).val < 64*q ∧ b (e j) = true :=
    mem_hits.mp ((hits b q).orderEmbOfFin_mem rfl j)
  have h : (Finset.univ.filter fun k => k < e i ∧ b k = true) =
      (Finset.Iio i).image e := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,Finset.mem_Iio]
    constructor
    · rintro ⟨hk,hb⟩
      have hm' : k ∈ hits b q := mem_hits.mpr ⟨(Fin.lt_def.mp hk).trans (hm i).1,hb⟩
      have hs : Finset.univ.image e = hits b q := (hits b q).image_orderEmbOfFin_univ rfl
      rw [← hs,Finset.mem_image] at hm'
      obtain ⟨j,_,rfl⟩ := hm'
      exact ⟨j,e.lt_iff_lt.mp hk,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨e.lt_iff_lt.mpr hj,(hm j).2⟩
  change (Finset.univ.filter fun k => k < e i ∧ b k = true).card = i.val
  rw [h,Finset.card_image_of_injective _ e.injective,Fin.card_Iio]

theorem Enough.available (hb : Enough b) (z : Request t) :
    ordinal z < (hits b (z.1.val+1)).card := by
  apply lt_of_lt_of_le _ (hb z.1)
  unfold ordinal
  split <;> omega

def early (hb : Enough b) (z : Request t) : Fin (64*t) :=
  (hits b (z.1.val+1)).orderEmbOfFin rfl ⟨ordinal z,hb.available z⟩

theorem early_valid (hb : Enough b) (z : Request t) :
    (early hb z).val < 64*(z.1.val+1) ∧ b (early hb z) = true :=
  mem_hits.mp ((hits b (z.1.val+1)).orderEmbOfFin_mem rfl _)

theorem early_injective (hb : Enough b) : Function.Injective (early hb) := by
  have hr (z : Request t) : before b (early hb z) = ordinal z :=
    before_position b (z.1.val+1) ⟨ordinal z,hb.available z⟩
  intro x y h
  apply ordinal_injective
  rw [← hr x,← hr y,h]

def backwards (b : Tape Bool t) : Tape Bool t := fun j => b j.rev

def opposite (z : Request t) : Request t := (z.1.rev,!z.2)

/-- A selected trusted position for pair i can never precede block i.
The suffix condition on the last t-i blocks gives exactly this bound. -/
def late (hb : Enough (backwards b)) (z : Request t) : Fin (64*t) :=
  (early hb (opposite z)).rev

theorem late_valid (hb : Enough (backwards b)) (z : Request t) :
    64*z.1.val ≤ (late hb z).val ∧ b (late hb z) = true := by
  obtain ⟨hs,he⟩ := early_valid hb (opposite z)
  refine ⟨?_,he⟩
  change (early hb (opposite z)).val < 64*(z.1.rev.val+1) at hs
  rw [late,Fin.val_rev]
  rw [Fin.val_rev] at hs
  omega

theorem late_injective (hb : Enough (backwards b)) : Function.Injective (late hb) := by
  intro x y h
  have h' := early_injective hb (Fin.rev_injective h)
  have he (z : Request t) : opposite (opposite z) = z := by simp [opposite]
  rw [← he x,← he y,h']

end Joint.Stage.Draw

#print axioms Joint.Stage.Draw.early_injective
#print axioms Joint.Stage.Draw.late_valid
#print axioms Joint.Stage.Draw.late_injective
