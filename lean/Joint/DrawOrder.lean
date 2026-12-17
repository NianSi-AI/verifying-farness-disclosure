module

public import Joint.DrawSlots

@[expose] public section

/-!
# Reindexing the line by private and trusted columns

A private coordinate is shifted by exactly the number of trusted blocks
already passed. Monotonicity makes these blocks an initial interval.
The two injections have disjoint images and exhaust the line, including
unreleased tails and both empty-tape cases.
-/

noncomputable section
namespace Joint.Stage.Draw
variable {R M : ℕ}

def block (j : Fin (64*R)) : Fin R := ⟨j.val/64, by omega⟩

def offset (j : Fin (64*R)) : Fin 64 := ⟨j.val%64, by omega⟩

def trustedAt (S : Plan R M) (j : Fin (64*R)) : Fin (size R M) :=
  slot S (block j) (offset j)

theorem trusted_certified (S : Plan R M) (j : Fin (64*R)) :
    certified S (trustedAt S j) = true :=
  certified_slot S _ _

theorem trustedAt_injective (S : Plan R M) : Function.Injective (trustedAt S) := by
  intro j k he
  have h : (block j,offset j) = (block k,offset k) := slot_injective S he
  have h₁ : j.val / 64 = k.val / 64 := congrArg (fun p => p.1.val) h
  have h₂ : j.val % 64 = k.val % 64 := congrArg (fun p => p.2.val) h
  omega

theorem trusted_before (S : Plan R M) (i : Fin R) (j : Fin (64*R))
    (hj : trustedAt S j < slot S i 0) : j.val < 64*i.val := by
  have h : block j < i := by
    by_contra! hi
    have hm := S.order hi
    simp only [trustedAt,slot,Fin.lt_def,Fin.val_zero] at hj
    omega
  simp only [block,Fin.lt_def] at h
  omega

def passed (S : Plan R M) (j : Fin (64*M)) :=
  Finset.univ.filter fun i : Fin R => 64*S.H i ≤ j.val

theorem passed_early (S : Plan R M) (j : Fin (64*M)) (i : Fin R)
    (hj : j.val < 64*S.H i) : (passed S j).card ≤ i.val := by
  rw [← Fin.card_Iio i]
  apply Finset.card_le_card
  intro k hk
  rw [Finset.mem_Iio]
  by_contra! hi
  have hm := S.order hi
  have hk' := (Finset.mem_filter.mp hk).2
  omega

theorem passed_late (S : Plan R M) (j : Fin (64*M)) (i : Fin R)
    (hj : 64*S.H i ≤ j.val) : i.val+1 ≤ (passed S j).card := by
  rw [← Fin.card_Iic i]
  apply Finset.card_le_card
  intro k hk
  have hm := S.order (Finset.mem_Iic.mp hk)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩

theorem passed_mono (S : Plan R M) {j k : Fin (64*M)} (hj : j ≤ k) :
    (passed S j).card ≤ (passed S k).card := by
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi).2).trans hj⟩

def privateAt (S : Plan R M) (j : Fin (64*M)) : Fin (size R M) :=
  ⟨j.val + 64*(passed S j).card, by
    have h : (passed S j).card ≤ R :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_fin R)
    unfold size
    omega⟩

theorem privateAt_injective (S : Plan R M) : Function.Injective (privateAt S) := by
  have h : StrictMono (privateAt S) := by
    intro j k hj
    have h' := passed_mono S hj.le
    simp only [privateAt,Fin.lt_def]
    omega
  exact h.injective

/-- Reports committed before i all lie strictly before its first trusted column. -/
theorem private_before (S : Plan R M) (i : Fin R) (j : Fin (64*M))
    (hj : j.val < 64*S.H i) (z : Fin 64) : privateAt S j < slot S i z := by
  have h := passed_early S j i hj
  simp only [privateAt,slot,Fin.lt_def]
  omega

theorem private_after (S : Plan R M) (i : Fin R) (j : Fin (64*M))
    (hj : 64*S.H i ≤ j.val) (z : Fin 64) : slot S i z < privateAt S j := by
  have h := passed_late S j i hj
  simp only [privateAt,slot,Fin.lt_def]
  omega

theorem private_ne_trusted (S : Plan R M) (j : Fin (64*M)) (k : Fin (64*R)) :
    privateAt S j ≠ trustedAt S k := by
  rcases lt_or_ge j.val (64*S.H (block k)) with hj|hj
  · exact (private_before S _ _ hj (offset k)).ne
  · exact (private_after S _ _ hj (offset k)).ne'

/-- Merge the two lists of indices without gaps or collisions. -/
def chronology (S : Plan R M) : Fin (64*M) ⊕ Fin (64*R) ≃ Fin (size R M) :=
  Equiv.ofBijective (Sum.elim (privateAt S) (trustedAt S))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(privateAt_injective S).sumElim (trustedAt_injective S) (private_ne_trusted S), by
        rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,
          size,Nat.add_comm]⟩)

theorem chronology_left (S : Plan R M) (j : Fin (64*M)) :
    chronology S (Sum.inl j) = privateAt S j := rfl

theorem chronology_right (S : Plan R M) (j : Fin (64*R)) :
    chronology S (Sum.inr j) = trustedAt S j := rfl

end Joint.Stage.Draw

#print axioms Joint.Stage.Draw.trusted_before
#print axioms Joint.Stage.Draw.private_before
#print axioms Joint.Stage.Draw.chronology
