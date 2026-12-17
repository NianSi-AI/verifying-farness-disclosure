module

public import Joint.Poisson
public import Joint.Charge
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section

/-!
# Poisson totals and undersampling

The tail bound uses the probability generating function of the count law.
Convolution and the finite-product statements include zero intensities.
-/

noncomputable section
namespace Joint

/-- Probability generating function, with convergence of the actual count series. -/
theorem poi_pgf {l z : ℝ} (hl : 0 ≤ l) (hz : 0 ≤ z) :
    HasSum (fun i => poi l i * z ^ i) (Real.exp (l * (z - 1))) := by
  have h := (poi_law (mul_nonneg hl hz)).2.mul_left (Real.exp (l * (z - 1)))
  rw [mul_one] at h
  refine h.congr_fun fun i => ?_
  unfold poi
  rw [← mul_div_assoc, ← mul_assoc, ← Real.exp_add,
    show l * (z - 1) + -(l * z) = -l by ring, mul_pow]
  ring

/-- Exponential Markov inequality at tilt -1, obtained by bounding each term
of the lower tail by its contribution to the full generating function. -/
theorem poi_lower_tail_exp {l : ℝ} (hl : 0 ≤ l) (k : ℕ) :
    (∑ i ∈ Finset.range k, poi l i) ≤
      Real.exp ((k : ℝ) + l * (Real.exp (-1) - 1)) := by
  have h := (poi_pgf hl (Real.exp_pos (-1)).le).mul_left (Real.exp k)
  rw [← Real.exp_add] at h
  refine le_trans (Finset.sum_le_sum ?_) ((h.summable.sum_le_tsum (Finset.range k)
    (fun i _ => mul_nonneg (Real.exp_pos _).le (mul_nonneg ((poi_law hl).1 i)
      (pow_nonneg (Real.exp_pos _).le i)))).trans h.tsum_eq.le)
  intro i hi
  have hik : (i : ℝ) ≤ k := Nat.cast_le.mpr (Finset.mem_range.mp hi).le
  rw [mul_left_comm, ← Real.exp_nat_mul, ← Real.exp_add]
  exact le_mul_of_one_le_right ((poi_law hl).1 i)
    (Real.one_le_exp_iff.mpr (by linarith))

/-- With mean at least sixteen times the required sample size, undersampling
has probability at most one in a thousand. The requested size can be zero. -/
theorem poi_lower_tail {l : ℝ} {k : ℕ} (hl : 16 * (k : ℝ) ≤ l) :
    (∑ i ∈ Finset.range k, poi l i) ≤ 1 / 1000 := by
  by_cases hk : k = 0
  · simp [hk]
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have hl₀ : 0 ≤ l := by linarith
  have he : Real.exp (-1) ≤ 2 / 5 := by linarith [Real.exp_neg_one_lt_d9]
  calc
    _ ≤ _ := poi_lower_tail_exp hl₀ k
    _ ≤ Real.exp ((8 : ℕ) * (-1 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      norm_num
      linarith [mul_le_mul_of_nonneg_left he hl₀]
    _ = Real.exp (-1) ^ 8 := Real.exp_nat_mul _ _
    _ ≤ (2 / 5 : ℝ) ^ 8 := pow_le_pow_left₀ (Real.exp_pos _).le he _
    _ ≤ 1 / 1000 := by norm_num

/-- The convolution identity is algebraic and holds even for signed rates. -/
theorem poi_convolution (a b : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), poi a i * poi b (n - i)) = poi (a + b) n := by
  symm
  unfold poi
  rw [neg_add, Real.exp_add, add_pow, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.cast_choose ℝ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  have hf : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  field_simp

variable {α β : Type*} {p : α → ℝ} {q : β → ℝ} {X : α → ℕ} {Y : β → ℕ} {a b : ℝ}

/-- Each count fiber has its stated Poisson mass, including convergence of
the sum over the original sample space. -/
def PoissonCount (p : α → ℝ) (X : α → ℕ) (l : ℝ) : Prop :=
  ∀ n, HasSum (fun x => if X x = n then p x else 0) (poi l n)

theorem poi_count (l : ℝ) : PoissonCount (poi l) id l := by
  intro n
  refine (hasSum_ite_eq n (poi l n)).congr_fun fun i => ?_
  by_cases hi : i = n <;> simp [hi]

/-- Normalization follows by summing the disjoint fibers in the opposite order. -/
theorem PoissonCount.law (h : PoissonCount p X a) (hp : ∀ x, 0 ≤ p x) (ha : 0 ≤ a) :
    Law p := by
  have hs : HasSum (fun z : ℕ × α => if X z.2 = z.1 then p z.2 else 0) 1 :=
    nonneg_hasSum_prod (fun z => ite_nonneg (hp z.2) le_rfl) h (poi_law ha).2
  exact ⟨hp, ((Equiv.prodComm α ℕ).hasSum_iff.mpr hs).prod_fiberwise
    (fun x => hasSum_ite_eq' (X x) (p x))⟩

/-- Summing disjoint count fibers gives the probability on the original space. -/
theorem PoissonCount.lower_tail_hasSum (h : PoissonCount p X a) (k : ℕ) :
    HasSum (fun x => if X x < k then p x else 0) (∑ i ∈ Finset.range k, poi a i) := by
  have hs := hasSum_sum (s := Finset.range k) (f := fun i x => if X x = i then p x else 0)
    (a := poi a) (fun i _ => h i)
  refine hs.congr_fun fun x => ?_
  simp only [Finset.sum_ite_eq, Finset.mem_range]

theorem PoissonCount.lower_tail (h : PoissonCount p X a) {k : ℕ} (ha : 16 * (k : ℝ) ≤ a) :
    (∑' x, if X x < k then p x else 0) ≤ 1 / 1000 :=
  (h.lower_tail_hasSum k).tsum_eq.le.trans (poi_lower_tail ha)

/-- The sum of independent Poisson counts has the sum of their rates.
The underlying sample spaces may contain additional observed variables. -/
theorem PoissonCount.add (hX : PoissonCount p X a) (hY : PoissonCount q Y b)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y) :
    PoissonCount (outer p q) (fun z => X z.1 + Y z.2) (a + b) := by
  intro n
  rw [← poi_convolution]
  let f (i : ℕ) (z : α × β) :=
    (if X z.1 = i then p z.1 else 0) * (if Y z.2 = n - i then q z.2 else 0)
  have hs : ∀ i ∈ Finset.range (n + 1), HasSum (f i) (poi a i * poi b (n - i)) := by
    intro i _
    apply (hX i).mul (hY (n - i))
    exact (hX i).summable.mul_of_nonneg (hY (n - i)).summable
      (fun x => ite_nonneg (hp x) le_rfl) (fun y => ite_nonneg (hq y) le_rfl)
  refine (hasSum_sum hs).congr_fun fun z => ?_
  simp only [f, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_range]
  simp only [mul_ite, mul_zero, outer]
  split_ifs <;> first | rfl | omega

/-- Binary convolution written as a probability over all pairs of counts. -/
theorem poi_add_total (ha : 0 ≤ a) (hb : 0 ≤ b) :
    PoissonCount (outer (poi a) (poi b)) (fun z => z.1 + z.2) (a + b) :=
  (poi_count a).add (poi_count b) (poi_law ha).1 (poi_law hb).1

/-- The total count of the biased split has a rate independent of the bias. -/
theorem pair_total {t u b : ℝ} (ht : 0 ≤ t) (hu : 0 < u) (hb : |b| < 1) :
    PoissonCount (pair t u b) (fun z => z.1 + z.2) (t * u) := by
  obtain ⟨hl, hr⟩ := abs_lt.mp hb
  have hp : 0 < 1 + b := by linarith
  have hm : 0 < 1 - b := sub_pos.mpr hr
  have h := poi_add_total (show 0 ≤ t * u * (1 + b) / 2 by positivity)
    (show 0 ≤ t * u * (1 - b) / 2 by positivity)
  rwa [show t * u * (1 + b) / 2 + t * u * (1 - b) / 2 = t * u by ring] at h

private theorem poissonCount_fin {m : ℕ} {r : Fin m → α → ℝ}
    {T : Fin m → α → ℕ} {l : Fin m → ℝ}
    (hr : ∀ i x, 0 ≤ r i x) (h : ∀ i, PoissonCount (r i) (T i) (l i)) :
    PoissonCount (fun x : Fin m → α => ∏ i, r i (x i))
      (fun x => ∑ i, T i (x i)) (∑ i, l i) := by
  induction m with
  | zero =>
    intro n
    simp only [Fin.sum_univ_zero, Fin.prod_univ_zero]
    cases n <;> simp [poi]
  | succ m ih =>
    have tail := ih (r := fun i => r i.succ) (T := fun i => T i.succ)
      (l := fun i => l i.succ) (fun i => hr i.succ) (fun i => h i.succ)
    have hs := (h 0).add tail (hr 0) (fun x => Finset.prod_nonneg fun i _ => hr i.succ (x i))
    intro n
    rw [Fin.sum_univ_succ l]
    apply (Fin.consEquiv (n := m) fun _ => α).hasSum_iff.mp
    refine (hs n).congr_fun fun z => ?_
    simp only [Function.comp_apply, Fin.consEquiv_apply, Fin.prod_univ_succ,
      Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, outer]

/-- Pooling independent count statistics over any finite index type, including
the empty product, adds their rates. -/
theorem PoissonCount.prod {ι : Type*} [Fintype ι] {r : ι → α → ℝ}
    {T : ι → α → ℕ} {l : ι → ℝ}
    (h : ∀ i, PoissonCount (r i) (T i) (l i)) (hr : ∀ i x, 0 ≤ r i x) :
    PoissonCount (fun x : ι → α => ∏ i, r i (x i))
      (fun x => ∑ i, T i (x i)) (∑ i, l i) := by
  let e := (Fintype.equivFin ι).symm
  have hs := poissonCount_fin (r := fun i => r (e i)) (T := fun i => T (e i))
    (l := fun i => l (e i)) (fun i => hr (e i)) (fun i => h (e i))
  rw [e.sum_comp l] at hs
  intro n
  apply (e.arrowCongr (Equiv.refl α)).hasSum_iff.mp
  refine (hs n).congr_fun fun x => ?_
  simp only [Function.comp_apply, Equiv.arrowCongr_apply, Equiv.refl_apply]
  simp only [← e.sum_comp (fun i => T i (x (e.symm i))),
    ← e.prod_comp (fun i => r i (x (e.symm i))), e.symm_apply_apply]

/-- Total of a finite product of independent Poisson coordinates. -/
theorem poi_product_total {ι : Type*} [Fintype ι] {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) :
    PoissonCount (fun x : ι → ℕ => ∏ i, poi (l i) (x i)) (fun x => ∑ i, x i) (∑ i, l i) :=
  PoissonCount.prod (r := fun i => poi (l i)) (T := fun _ => id) (l := l)
    (fun i => poi_count (l i)) (fun i => (poi_law (hl i)).1)

/-- Normalization of the heterogeneous product on the full vector of counts. -/
theorem poi_product_law {ι : Type*} [Fintype ι] {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) :
    Law (fun x : ι → ℕ => ∏ i, poi (l i) (x i)) :=
  (poi_product_total hl).law (fun x => Finset.prod_nonneg fun i _ => (poi_law (hl i)).1 (x i))
    (Finset.sum_nonneg fun i _ => hl i)

/-- Undersampling probability on the full product space, not just the count law. -/
theorem poi_product_lower_tail {ι : Type*} [Fintype ι] {l : ι → ℝ} {k : ℕ}
    (hl : ∀ i, 0 ≤ l i) (hk : 16 * (k : ℝ) ≤ ∑ i, l i) :
    (∑' x : ι → ℕ, if (∑ i, x i) < k then ∏ i, poi (l i) (x i) else 0) ≤ 1 / 1000 :=
  (poi_product_total hl).lower_tail hk

end Joint

#print axioms Joint.poi_pgf
#print axioms Joint.poi_lower_tail_exp
#print axioms Joint.poi_lower_tail
#print axioms Joint.poi_convolution
#print axioms Joint.poi_count
#print axioms Joint.PoissonCount.law
#print axioms Joint.PoissonCount.lower_tail_hasSum
#print axioms Joint.PoissonCount.lower_tail
#print axioms Joint.PoissonCount.add
#print axioms Joint.poi_add_total
#print axioms Joint.pair_total
#print axioms Joint.PoissonCount.prod
#print axioms Joint.poi_product_total
#print axioms Joint.poi_product_law
#print axioms Joint.poi_product_lower_tail
