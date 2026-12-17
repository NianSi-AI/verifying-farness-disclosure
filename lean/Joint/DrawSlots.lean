module

public import Joint.RowRoute

@[expose] public section

/-!
# Trusted slots on the chronological line

A trusted block begins after all earlier trusted blocks and the private
columns so far committed. Blocks are disjoint even for equal cumulative
lengths. Positions after the last commitment remain part of the line.
-/

noncomputable section
namespace Joint.Stage.Draw
open Online Rows
open scoped Classical

variable {R M : ℕ}

abbrev size (R M : ℕ) := 64*R+64*M

def slot (S : Plan R M) (i : Fin R) (z : Fin 64) : Fin (size R M) :=
  ⟨64*(i.val + S.H i)+z.val, by have := S.limit i; unfold size; omega⟩

def certified (S : Plan R M) (j : Fin (size R M)) : Bool :=
  decide (∃ i z, slot S i z = j)

theorem certified_iff (S : Plan R M) (j : Fin (size R M)) :
    certified S j = true ↔ ∃ i z, slot S i z = j := by
  simp only [certified,decide_eq_true_eq]

theorem certified_slot (S : Plan R M) (i : Fin R) (z : Fin 64) :
    certified S (slot S i z) = true :=
  (certified_iff S _).mpr ⟨i,z,rfl⟩

theorem slot_strict (S : Plan R M) {i j : Fin R} (h : i < j) (z w : Fin 64) :
    slot S i z < slot S j w := by
  have hh := S.order h.le
  simp only [slot,Fin.lt_def]
  omega

theorem slot_injective (S : Plan R M) :
    Function.Injective (fun p : Fin R × Fin 64 => slot S p.1 p.2) := by
  rintro ⟨i,z⟩ ⟨j,w⟩ h
  change slot S i z = slot S j w at h
  rcases lt_trichotomy i j with hl|rfl|hr
  · exact ((slot_strict S hl z w).ne h).elim
  · have he := congrArg Fin.val h
    simp only [slot] at he
    have hzw : z = w := Fin.ext (by omega)
    exact Prod.ext rfl hzw
  · exact ((slot_strict S hr w z).ne h.symm).elim

theorem sum_auth (S : Plan R M) (f : Fin (size R M) → ℝ) :
    (∑ j, if certified S j then f j else 0) = ∑ i : Fin R, ∑ z : Fin 64, f (slot S i z) := by
  symm
  rw [← Fintype.sum_prod_type (fun p : Fin R × Fin 64 => f (slot S p.1 p.2))]
  apply Fintype.sum_of_injective _ (slot_injective S)
  · intro j hj
    have h : certified S j ≠ true := by
      intro he
      obtain ⟨i,z,hz⟩ := (certified_iff S j).mp he
      exact hj ⟨(i,z),hz⟩
    rw [ite_eq_right h]
  · intro p
    rw [ite_eq_left (certified_slot _ _ _)]

end Joint.Stage.Draw

#print axioms Joint.Stage.Draw.certified_slot
#print axioms Joint.Stage.Draw.sum_auth
