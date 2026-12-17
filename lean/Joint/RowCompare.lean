module

public import Joint.RowDrift

@[expose] public section

/-!
# The reference row for the causal comparison

Private observations always use the honest predictive kernel.
An early trusted observation also uses it until two previous hits.
Only a deterministic subset of early observations will be used for
the null correction. That choice plays no role in this comparison.
-/
noncomputable section
namespace Joint.Stage.Rows
open Online

structure Line (T : ℕ) where
  auth : Fin T → Bool
  early : Fin T → Bool
  active : Fin T → Bool
  initial : ∀ i j, i < j → early j = true → early i = true

namespace Line
variable {T : ℕ} {c b : ℝ} (D : Line T)

def reference (c b : ℝ) : Kernel Entry T :=
  fun i x => if D.auth i then
    if D.early i then
      if 2 ≤ seen i.val x then fair c else honest T c b i x
    else fair c
  else honest T c b i x

theorem reference_rate (c b : ℝ) : AtRate (D.reference c b) c := by
  intro i x
  unfold reference
  split_ifs <;> exact ⟨_,rfl⟩

theorem reference_valid (hc : 0 ≤ c) (hc' : c ≤ 1) (hb : |b| < 1) :
    Valid (D.reference c b) := by
  have hh : Valid (honest T c b) := honest_valid hc hc' hb
  constructor
  · intro i x y e
    unfold reference
    rw [hh.1 i x y e,seen_before _ x y e]
  · intro i x
    unfold reference
    split_ifs <;> first | exact hh.2 _ _ | exact fair_law hc hc'

theorem reference_pos (hc : 0 < c) (hc' : c < 1) (hb : |b| < 1) :
    ∀ i x z, 0 < D.reference c b i x z := by
  intro i x z
  unfold reference
  split_ifs <;> first | exact honest_pos hc hc' hb _ _ _ | exact fair_pos hc hc' _

def localCost (c b : ℝ) (i : Fin T) (x : Trace T) : ℝ :=
  if D.auth i then
    if D.early i then c*b^2*residual b i.val x
    else c*b^2*(posterior b i.val x)^2
  else 0

theorem local_charge (hc : 0 ≤ c) (b : ℝ) (i : Fin T) (x : Trace T) :
    Charge (fun z => honest T c b i x z - D.reference c b i x z)
      (D.reference c b i x) (D.localCost c b i x) := by
  unfold reference localCost residual
  split_ifs
  · rw [mul_assoc c,←mul_pow]
    exact sign_charge hc _
  · rw [mul_zero]
    exact no_charge _
  · rw [mul_assoc c,←mul_pow]
    exact sign_charge hc _
  · exact no_charge _

def cost (c b : ℝ) (i : Fin T) : ℝ :=
  if D.auth i then
    if D.early i then c*b^4*((i.val:ℝ)*c)^2
    else c*b^2*min 1 (b^2*((i.val:ℝ)*c))
  else 0

theorem local_average (hc : 0 ≤ c) (hc' : c ≤ 1) (hb : |b| < 1)
    (i : Fin T) :
    accept (product (honest T c b)) (fun x => D.localCost c b i x) ≤ D.cost c b i := by
  have ha : Valid (honest T c b) := honest_valid hc hc' hb
  by_cases ht : D.auth i = true
  · by_cases he : D.early i = true
    · simp only [localCost,cost,ite_eq_left ht,ite_eq_left he]
      rw [avg_scale]
      apply (mul_le_mul_of_nonneg_left (residual_second hc hc' hb i.isLt.le)
        (show 0 ≤ c*b^2 by positivity)).trans_eq
      ring
    · simp only [localCost,cost,ite_eq_left ht,ite_eq_right he]
      rw [avg_scale]
      refine mul_le_mul_of_nonneg_left (le_min ?_ (posterior_second hc hc' hb i.isLt.le))
        (by positivity)
      refine (Decision.accept_mono ha.law (g := fun _ => 1) (fun x => ?_)).trans_eq
        (Decision.accept_const ha.law 1)
      nlinarith only [sq_abs (posterior b i.val x),posterior_bound hb i.val x,
        abs_nonneg (posterior b i.val x)]
  · simp only [cost,localCost,ite_eq_right ht,Decision.accept_const ha.law,le_refl]

theorem reference_error (hc : 0 < c) (hc' : c < 1) (hb : |b| < 1) :
    roots (actual T c b) (product (D.reference c b)) ≤ ∑ i, D.cost c b i := by
  rw [← genuine_product T c hb]
  refine (path_roots (honest_valid hc.le hc'.le hb)
    (D.reference_valid hc.le hc'.le hb) (honest_pos hc hc' hb)
    (D.reference_pos hc hc' hb) _ (D.local_charge hc.le b)).trans ?_
  exact Finset.sum_le_sum fun i _ => D.local_average hc.le hc'.le hb i

end Line

end Joint.Stage.Rows
#print axioms Joint.Stage.Rows.Line.reference_error
