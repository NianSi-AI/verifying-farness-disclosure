module

public import Joint.RowPath
public import Joint.Charge

@[expose] public section

/-!
# Comparing laws on a finite path space

The true light path is absolutely continuous with positive density
everywhere. A mean of one-step chi-square costs bounds its squared
Hellinger distance to another positive path law. The estimate uses
the relative entropy chain rule. The comparison can subsequently be
mixed with any common nonnegative component, even one with zeros.
-/
noncomputable section
namespace Joint.Stage.Rows
open Online
variable {Y : Type} [Fintype Y] {n : ℕ}
variable {p q : Y → ℝ}

def roots (p q : Y → ℝ) := ∑ i, (Real.sqrt (p i) - Real.sqrt (q i))^2
def entropy (p q : Y → ℝ) := accept p (fun i => Real.log (p i / q i))

theorem test_roots (hp : Law p) (hq : Law q) (t : ℕ)
    {f : (Fin t → Y) → ℝ} (hf : Test f) :
    (accept (tensor p t) f - accept (tensor q t) f)^2 ≤ t * roots p q := by
  let a := ∑' i, Real.sqrt (p i) * Real.sqrt (q i)
  have ha : HasSum (fun i => Real.sqrt (p i) * Real.sqrt (q i)) a :=
    (TensorTools.affinity_summable hp hq).hasSum
  have ha0 : 0 ≤ a := tsum_nonneg fun i => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hpow := one_add_mul_le_pow (show -2 ≤ a - 1 by linarith) t
  rw [show 1 + (a - 1) = a by ring] at hpow
  have h : roots p q = 2 - 2*a := by
    simpa only [roots,tsum_fintype] using (TensorTools.gap_hasSum hp hq ha).tsum_eq
  rw [h]
  exact (TensorTools.test_gap_sq_le (tensor_law hp t) (tensor_law hq t)
    (TensorTools.affinity_tensor hp hq ha t) hf).trans (by linear_combination 2*hpow)

theorem roots_charge (hp : Law p) (hq : Law q) {c : ℝ}
    (hc : Charge (fun i => p i - q i) q c) : roots p q ≤ c := by
  obtain ⟨w,hn,_,hw,he⟩ := hc
  rw [tsum_fintype] at hw
  exact (Finset.sum_le_sum fun i _ =>
    TensorTools.gap_le_envelope (hp.1 i) (hq.1 i) (hn i) (he i)).trans hw

theorem roots_mix (hp : Law p) (hq : Law q) {w : Y → ℝ}
    (hw : ∀ i, 0 ≤ w i) {a : ℝ} (ha : 0 ≤ a) :
    roots (fun i => a*p i + w i) (fun i => a*q i + w i) ≤ a * roots p q := by
  unfold roots
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hx := hp.1 i
  have hy := hq.1 i
  have hz := hw i
  have h : a*Real.sqrt (p i)*Real.sqrt (q i)+w i ≤
      Real.sqrt (a*p i+w i)*Real.sqrt (a*q i+w i) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    have ha' := mul_nonneg (mul_nonneg ha hz)
      (sq_nonneg (Real.sqrt (p i) - Real.sqrt (q i)))
    rw [sub_sq,Real.sq_sqrt hx,Real.sq_sqrt hy] at ha'
    rw [add_sq, mul_pow,mul_pow,Real.sq_sqrt hx,Real.sq_sqrt hy]
    linarith only [ha']
  rw [sub_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    sub_sq,Real.sq_sqrt hx,Real.sq_sqrt hy]
  linarith only [h]

theorem entropy_roots (hp : Law p) (hq : Law q) (h : ∀ i, 0 < p i)
    (g : ∀ i, 0 < q i) : roots p q ≤ entropy p q := by
  have hpt (i : Y) : (Real.sqrt (p i) - Real.sqrt (q i))^2 ≤
      p i * Real.log (p i / q i) + q i - p i := by
    have hu := h i
    have hv := g i
    have het := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (q i / p i) by positivity)) hu.le
    rw [Real.log_sqrt (by positivity),Real.log_div hv.ne' hu.ne',Real.sqrt_div hv.le] at het
    have he : p i * (Real.sqrt (q i) / Real.sqrt (p i)) =
        Real.sqrt (p i) * Real.sqrt (q i) := by
      field_simp
      rw [Real.sq_sqrt hu.le]
    rw [mul_sub,he] at het
    rw [sub_sq, Real.sq_sqrt hu.le, Real.sq_sqrt hv.le, Real.log_div hu.ne' hv.ne']
    linarith only [het]
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => hpt i).trans
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Decision.mass hp,Decision.mass hq]
  simp [entropy,accept,tsum_fintype]

theorem entropy_charge (hp : Law p) (hq : Law q) (h : ∀ i, 0 < p i)
    (g : ∀ i, 0 < q i) {c : ℝ} (hc : Charge (fun i => p i - q i) q c) :
    entropy p q ≤ c := by
  obtain ⟨w,_,_,hcost,hw⟩ := hc
  have hpt (i : Y) : p i * Real.log (p i / q i) ≤ w i + p i - q i := by
    refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (div_pos (h i) (g i))) (hp.1 i)).trans ?_
    apply le_of_mul_le_mul_left _ (g i)
    have hq' := g i
    rw [mul_left_comm, mul_sub (q i), mul_div_cancel₀ _ hq'.ne']
    linarith only [hw i]
  rw [tsum_fintype] at hcost
  unfold entropy accept
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun i _ => hpt i).trans ?_
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Decision.mass hp,Decision.mass hq]
  linarith only [hcost]

variable [Nonempty Y] {a b : Kernel Y n}

theorem path_roots (ha : Valid a) (hb : Valid b)
    (pa : ∀ i x z, 0 < a i x z) (pb : ∀ i x z, 0 < b i x z)
    (c : Fin n → Path Y n → ℝ)
    (hc : ∀ i x, Charge (fun z => a i x z - b i x z) (b i x) (c i x)) :
    roots (product a) (product b) ≤ ∑ i, accept (product a) (c i) := by
  refine (entropy_roots ha.law hb.law (fun _ => Finset.prod_pos fun _ _ => pa _ _ _)
    (fun _ => Finset.prod_pos fun _ _ => pb _ _ _)).trans ?_
  have elog (x : Path Y n) : Real.log (product a x / product b x) =
      ∑ i, Real.log (a i x (x i) / b i x (x i)) := by
    unfold product
    rw [← Finset.prod_div_distrib,Real.log_prod]
    exact fun _ _ => (div_pos (pa _ _ _) (pb _ _ _)).ne'
  unfold entropy
  simp_rw [elog]
  simp only [accept,tsum_fintype,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : Before i.val (fun x => fun z => Real.log (a i x z / b i x z)) := by
    intro x y e
    dsimp only
    rw [ha.1 i x y e,hb.1 i x y e]
  have hs := ha.step i _ he
  have hle := hs.le.trans (Decision.accept_mono ha.law (fun x =>
    entropy_charge (ha.2 i x) (hb.2 i x) (pa i x) (pb i x) (hc i x)))
  simpa only [accept,tsum_fintype] using hle

end Joint.Stage.Rows
#print axioms Joint.Stage.Rows.path_roots
