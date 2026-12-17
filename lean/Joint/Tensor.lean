module

public import Joint.Base

@[expose] public section

/-!
# Independent products and binary tests

All sums below are unconditional. The mass functions need no finiteness,
countability, or strict positivity assumption on their index type or support.
We use the unscaled squared Hellinger distance, so the affinity identity
has the form `2 - 2 * a`.
-/

noncomputable section
namespace Joint
variable {α : Type*} {p q : α → ℝ}

namespace TensorTools

theorem tensor_nonneg (hp : ∀ i, 0 ≤ p i) (n : ℕ) (x : Fin n → α) :
    0 ≤ tensor p n x :=
  Finset.prod_nonneg fun j _ => hp (x j)

/-- Factoring a nonnegative sum over tuples, including the unique empty tuple. -/
theorem tensor_hasSum {s : ℝ} (hp : ∀ i, 0 ≤ p i) (hs : HasSum p s) (n : ℕ) :
    HasSum (tensor p n) (s ^ n) := by
  induction n with
  | zero => simpa [tensor] using hasSum_unique (tensor p 0)
  | succ n ih =>
    rw [pow_succ']
    apply (Fin.consEquiv (n := n) fun _ => α).hasSum_iff.mp
    have h := hs.mul ih (hs.summable.mul_of_nonneg ih.summable hp (tensor_nonneg hp n))
    refine h.congr_fun fun x => ?_
    simp only [Function.comp_apply, Fin.consEquiv_apply, tensor, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ]

end TensorTools
open TensorTools

/-- The law of an arbitrary finite number of independent copies. -/
theorem tensor_law (hp : Law p) (n : ℕ) : Law (tensor p n) :=
  ⟨tensor_nonneg hp.1 n, by simpa only [one_pow] using tensor_hasSum hp.1 hp.2 n⟩

namespace TensorTools

/-- A summable arithmetic-mean majorant guarantees existence of the affinity. -/
theorem affinity_summable (hp : Law p) (hq : Law q) :
    Summable fun i => Real.sqrt (p i) * Real.sqrt (q i) := by
  apply Summable.of_nonneg_of_le (fun i => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ ((hp.2.add hq.2).mul_left (1 / 2)).summable
  intro i
  nlinarith only [Real.sq_sqrt (hp.1 i), Real.sq_sqrt (hq.1 i),
    sq_nonneg (Real.sqrt (p i) - Real.sqrt (q i))]

/-- The affinity of independent copies is the corresponding power. -/
theorem affinity_tensor (hp : Law p) (hq : Law q) {a : ℝ}
    (ha : HasSum (fun i => Real.sqrt (p i) * Real.sqrt (q i)) a) (n : ℕ) :
    HasSum (fun x => Real.sqrt (tensor p n x) * Real.sqrt (tensor q n x)) (a ^ n) := by
  refine (tensor_hasSum (fun i => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    ha n).congr_fun fun x => ?_
  unfold tensor
  rw [Finset.prod_mul_distrib, Real.sqrt_prod _ (fun j _ => hp.1 (x j)),
    Real.sqrt_prod _ (fun j _ => hq.1 (x j))]

theorem gap_hasSum (hp : Law p) (hq : Law q) {a : ℝ}
    (ha : HasSum (fun i => Real.sqrt (p i) * Real.sqrt (q i)) a) :
    HasSum (fun i => (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2) (2 - 2 * a) := by
  rw [show (2 : ℝ) - 2 * a = 1 + 1 - 2 * a by ring]
  refine ((hp.2.add hq.2).sub (ha.mul_left 2)).congr_fun fun i => ?_
  rw [sub_sq, Real.sq_sqrt (hp.1 i), Real.sq_sqrt (hq.1 i)]
  ring

/-- The squared root difference is dominated by the charge, including at zero mass. -/
theorem gap_le_envelope {x y w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (h : (x - y) ^ 2 ≤ y * w) : (Real.sqrt x - Real.sqrt y) ^ 2 ≤ w := by
  rcases hy.eq_or_lt with rfl | hypos
  · have hx0 : x = 0 := by nlinarith
    simpa [hx0] using hw
  apply le_of_mul_le_mul_left _ hypos
  calc
    y * (Real.sqrt x - Real.sqrt y) ^ 2
        ≤ (Real.sqrt x + Real.sqrt y) ^ 2 * (Real.sqrt x - Real.sqrt y) ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            nlinarith only [Real.sq_sqrt hy, Real.sq_sqrt hx, hx,
              mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]
    _ = (x - y) ^ 2 := by rw [← mul_pow, ← sq_sub_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
    _ ≤ y * w := h

/-- A scalar square-completion inequality for the two possible test outcomes. -/
theorem signed_gap (r s d : ℝ) :
    d * (r ^ 2 - s ^ 2) ≤ (r - s) ^ 2 + d ^ 2 / 2 * (r ^ 2 + s ^ 2) := by
  linear_combination (sq_nonneg (2 * (r - s) - d * (r + s))) / 4 +
    (sq_nonneg (d * (r - s))) / 4

/-- Interpolate the two signs with weights `t` and `1 - t`. -/
theorem centered_test_le {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 ≤ t ∧ t ≤ 1) (d : ℝ) :
    d * (2 * (x * t - y * t) - (x - y)) ≤
      (Real.sqrt x - Real.sqrt y) ^ 2 + d ^ 2 / 2 * (x + y) := by
  have h₁ := mul_le_mul_of_nonneg_left (signed_gap (Real.sqrt x) (Real.sqrt y) d) ht.1
  have h₀ := mul_le_mul_of_nonneg_left (signed_gap (Real.sqrt x) (Real.sqrt y) (-d))
    (sub_nonneg.mpr ht.2)
  rw [Real.sq_sqrt hx, Real.sq_sqrt hy] at h₁ h₀
  linear_combination h₁ + h₀

theorem accept_hasSum {f : α → ℝ} (hp : Law p) (hf : Test f) :
    HasSum (fun i => p i * f i) (accept p f) := by
  have hs : Summable fun i => p i * f i :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (hp.1 i) (hf i).1)
      (fun i => mul_le_of_le_one_right (hp.1 i) (hf i).2) hp.2.summable
  exact hs.hasSum

/-- Center the test at one half and complete squares at its expectation gap. -/
theorem test_gap_sq_le (hp : Law p) (hq : Law q) {a : ℝ}
    (ha : HasSum (fun i => Real.sqrt (p i) * Real.sqrt (q i)) a)
    {f : α → ℝ} (hf : Test f) :
    (accept p f - accept q f) ^ 2 ≤ 2 - 2 * a := by
  let d := accept p f - accept q f
  have hl := (((accept_hasSum hp hf).sub (accept_hasSum hq hf)).mul_left 2).sub (hp.2.sub hq.2)
  have hr := (gap_hasSum hp hq ha).add ((hp.2.add hq.2).mul_left (d ^ 2 / 2))
  have h := hasSum_le (fun i => centered_test_le (hp.1 i) (hq.1 i) (hf i) d)
    (hl.mul_left d) hr
  dsimp [d] at h
  linear_combination h

end TensorTools

/-- From a one-copy charge to a test bound for `n` independent copies. -/
theorem tensor_test_bound {c : ℝ} (hp : Law p) (hq : Law q)
    (hc : Charge (fun i => p i - q i) q c) (n : ℕ) {f : (Fin n → α) → ℝ} (hf : Test f) :
    |accept (tensor p n) f - accept (tensor q n) f| ≤ Real.sqrt ((n : ℝ) * c) := by
  let a := ∑' i, Real.sqrt (p i) * Real.sqrt (q i)
  have ha : HasSum (fun i => Real.sqrt (p i) * Real.sqrt (q i)) a :=
    (affinity_summable hp hq).hasSum
  have ha0 : 0 ≤ a := tsum_nonneg fun i => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsingle : 2 - 2 * a ≤ c := by
    obtain ⟨w, hw, hs, hsum, henv⟩ := hc
    exact (hasSum_le (fun i => gap_le_envelope (hp.1 i) (hq.1 i) (hw i) (henv i))
      (gap_hasSum hp hq ha) hs.hasSum).trans hsum
  have hpow := one_add_mul_le_pow (show -2 ≤ a - 1 by linarith) n
  rw [show 1 + (a - 1) = a by ring] at hpow
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  calc
    _ ≤ 2 - 2 * a ^ n := test_gap_sq_le (tensor_law hp n) (tensor_law hq n)
      (affinity_tensor hp hq ha n) hf
    _ ≤ n * (2 - 2 * a) := by linear_combination 2 * hpow
    _ ≤ n * c := mul_le_mul_of_nonneg_left hsingle (Nat.cast_nonneg n)

end Joint

#print axioms Joint.tensor_law
#print axioms Joint.tensor_test_bound
