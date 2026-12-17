module

public import Joint.ReleaseUpper

@[expose] public section

/-!
# A finite filtered experiment on a whole string

A predictable probability vector at every index defines a law by
multiplication. For any reward depending only on the past and the
present entry, we can integrate the current entry with its conditional
law while keeping the same full path as an index of the outer average.
-/
noncomputable section
namespace Joint.Stage.Rows
open Online
variable {Y Z : Type} {n : ℕ}
abbrev Path (Y : Type) (n : ℕ) := Fin n → Y
abbrev Kernel (Y : Type) (n : ℕ) := Rule Y (Y → ℝ) n

def Before (r : ℕ) (f : Path Y n → Z) :=
  ∀ x y, (∀ j, j.val < r → x j = y j) → f x = f y

def Valid (a : Kernel Y n) := Predictable a ∧ ∀ i x, Law (a i x)

variable {a : Kernel Y n} {r : ℕ}

theorem Before.relax {t : ℕ} {f : Path Y n → Z} (hf : Before r f)
    (h : r ≤ t) : Before t f :=
  fun x y e => hf x y fun _ hj => e _ (hj.trans_le h)

theorem Valid.tail {a : Kernel Y (n+1)} (ha : Valid a) (y : Y) :
    Valid (advance a y) :=
  ⟨ha.1.advance_rule y, fun i x => ha.2 i.succ (Fin.cons y x)⟩

theorem Valid.nonneg (ha : Valid a) (x : Path Y n) : 0 ≤ product a x :=
  Finset.prod_nonneg fun i _ => (ha.2 i x).1 _

variable [Fintype Y] [Nonempty Y]

omit [Nonempty Y] in
theorem head_value {a : Kernel Y (n+1)} (ha : Predictable a) (z : Path Y (n+1))
    (f : Path Y (n+1) → ℝ) :
    accept (product a) f = accept (a 0 z)
      (fun u => accept (product (advance a u)) (fun x => f (Fin.cons u x))) := by
  simp only [accept, tsum_fintype]
  rw [← (Fin.consEquiv (n := n) fun _ => Y).sum_comp,Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, product_cons ha z, Finset.mul_sum, mul_assoc]

theorem Valid.law (ha : Valid a) : Law (product a) := by
  refine ⟨ha.nonneg, ?_⟩
  suffices h : accept (product a) (fun _ => 1) = 1 by
    simp only [accept,tsum_fintype,mul_one] at h
    exact h ▸ hasSum_fintype (product a)
  induction n with
  | zero => simp [accept,product]
  | succ n ih =>
    let z : Path Y (n+1) := fun _ => Classical.arbitrary Y
    rw [head_value ha.1 z]
    simp_rw [fun u => ih (ha.tail u)]
    exact Decision.accept_const (ha.2 0 z) 1

theorem Valid.step (ha : Valid a) (i : Fin n)
    (f : Path Y n → Y → ℝ) (hf : Before i.val f) :
    accept (product a) (fun x => f x (x i)) =
      accept (product a) (fun x => accept (a i x) (f x)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let z : Path Y (n+1) := fun _ => Classical.arbitrary Y
    revert hf
    refine Fin.cases ?_ (fun j => ?_) i
    · intro he
      have e (x : Path Y (n+1)) : f x = f z := he x z (by simp)
      simp_rw [e,fun x => ha.1.at_head x z]
      rw [Decision.accept_const ha.law,head_value ha.1 z]
      simp only [Fin.cons_zero,Decision.accept_const (ha.tail _).law]
    · intro he
      rw [head_value ha.1 z,head_value ha.1 z]
      congr 1
      funext u
      have ht : Before j.val (fun x => f (Fin.cons u x)) := by
        intro x y h
        apply he
        intro k
        refine Fin.cases ?_ (fun k => ?_) k
        · simp
        · intro hk
          simpa using h k (Nat.lt_of_succ_lt_succ hk)
      simpa only [Fin.cons_succ,advance] using ih (ha.tail u) j _ ht

end Joint.Stage.Rows
