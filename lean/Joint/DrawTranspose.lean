module

public import Joint.DrawOrder
public import Joint.DrawColumn

@[expose] public section

/-!
# Exact transposition of the honest experiment

Rows on the chronological line and columns on two tapes are simply two
indexings of the same array. No exchangeability across different rows
is required.
-/

noncomputable section
namespace Joint.Stage.Draw
open Online Rows
open scoped Classical

variable {N R M : ℕ}

abbrev Grid (N T : ℕ) := Fin N → Trace T

def privateView (S : Plan R M) (y : Grid N (size R M)) : Tape (Column N) M :=
  fun j i => y i (privateAt S j)

def trustedView (S : Plan R M) (y : Grid N (size R M)) : Tape (Column N) R :=
  fun j i => y i (trustedAt S j)

def merge (S : Plan R M) (u : Tape (Column N) M) (x : Tape (Column N) R) : Grid N (size R M) :=
  fun i t => Sum.elim (fun j => u j i) (fun k => x k i) ((chronology S).symm t)

theorem merge_private (S : Plan R M) (u : Tape (Column N) M) (x : Tape (Column N) R)
    (i : Fin N) (j : Fin (64*M)) : merge S u x i (privateAt S j) = u j i := by
  rw [merge,← chronology_left,(chronology S).symm_apply_apply]
  rfl

theorem merge_trusted (S : Plan R M) (u : Tape (Column N) M) (x : Tape (Column N) R)
    (i : Fin N) (j : Fin (64*R)) : merge S u x i (trustedAt S j) = x j i := by
  rw [merge,← chronology_right,(chronology S).symm_apply_apply]
  rfl

theorem merge_views (S : Plan R M) (y : Grid N (size R M)) :
    merge S (privateView S y) (trustedView S y) = y := by
  funext i t
  obtain ⟨j,rfl⟩ := (chronology S).surjective t
  cases j with
  | inl j => rw [chronology_left,merge_private]; rfl
  | inr j => rw [chronology_right,merge_trusted]; rfl

theorem view_private (S : Plan R M) (u : Tape (Column N) M) (x : Tape (Column N) R) :
    privateView S (merge S u x) = u := by
  funext j i
  exact merge_private S u x i j

theorem view_trusted (S : Plan R M) (u : Tape (Column N) M) (x : Tape (Column N) R) :
    trustedView S (merge S u x) = x := by
  funext j i
  exact merge_trusted S u x i j

def views (S : Plan R M) :
    Grid N (size R M) ≃ Tape (Column N) M × Tape (Column N) R where
  toFun y := (privateView S y,trustedView S y)
  invFun v := merge S v.1 v.2
  left_inv := merge_views S
  right_inv v := Prod.ext (view_private S v.1 v.2) (view_trusted S v.1 v.2)

/-- A fixed private filler and a trusted prefix suffice to recover the
merged array strictly before the indicated trusted block. -/
theorem merge_prefix (S : Plan R M) (u : Tape (Column N) M) {x y : Tape (Column N) R}
    (i : Fin R) (he : ∀ j, j.val < 64*i.val → x j = y j)
    (d : Fin N) (t : Fin (size R M)) (ht : t < slot S i 0) :
    merge S u x d t = merge S u y d t := by
  obtain ⟨j,rfl⟩ := (chronology S).surjective t
  cases j with
  | inl j => rw [chronology_left,merge_private,merge_private]
  | inr j =>
    rw [chronology_right,merge_trusted,merge_trusted,he _ (trusted_before S i j ht)]

theorem grid_mass (S : Plan R M) (p : Fin N → Entry → ℝ) (y : Grid N (size R M)) :
    independent (fun i => tensor (p i) (size R M)) y =
      outer (tensor (independent p) (64*M)) (tensor (independent p) (64*R)) (views S y) := by
  change (∏ i, ∏ j, p i (y i j)) = _
  rw [Finset.prod_comm,← (chronology S).prod_comp (fun j => ∏ i, p i (y i j)),
    Fintype.prod_sum_type]
  rfl

/-- Exact reindexing for arbitrary test functions and arbitrary real weights. -/
theorem grid_expect (S : Plan R M) (p : Fin N → Entry → ℝ)
    (G : Grid N (size R M) → ℝ) :
    accept (independent fun i => tensor (p i) (size R M)) G =
      accept (tensor (independent p) (64*M)) (fun u =>
        accept (tensor (independent p) (64*R)) (fun x => G (merge S u x))) := by
  rw [← avg_prod _ _ (fun v => G (merge S v.1 v.2))]
  simp only [accept,tsum_fintype]
  apply Fintype.sum_equiv (views S)
  intro y
  rw [grid_mass S p y]
  exact congrArg (_ * ·) (congrArg G ((views S).symm_apply_apply y).symm)

end Joint.Stage.Draw

#print axioms Joint.Stage.Draw.merge_prefix
#print axioms Joint.Stage.Draw.grid_expect
