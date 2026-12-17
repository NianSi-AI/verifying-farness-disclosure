module

public import Joint.Base

@[expose] public section

/-!
# Poisson count kernels

The two independent counts split total intensity `t*u` according to a bias `b`.
The reference mass is `j` and the reference bias is zero. At zero exposure all
three laws coincide, so the cross moment still equals one on the common support.
-/

noncomputable section
namespace Joint

abbrev Counts := ℕ × ℕ

/-- Poisson mass at count `k`. -/
def poi (l : ℝ) (k : ℕ) : ℝ := Real.exp (-l) * l ^ k / (k.factorial : ℝ)

/-- Two independent counts, in the order positive and negative. -/
def pair (t u b : ℝ) : Counts → ℝ :=
  outer (poi (t * u * (1 + b) / 2)) (poi (t * u * (1 - b) / 2))

private theorem exp_series (x : ℝ) :
    HasSum (fun k : ℕ => x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (NormedSpace.expSeries_div_summable x).hasSum

theorem poi_law {l : ℝ} (hl : 0 ≤ l) : Law (poi l) := by
  refine ⟨fun k => div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hl k))
    (Nat.cast_nonneg _), ?_⟩
  have hs := (exp_series l).mul_left (Real.exp (-l))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hs
  exact hs.congr_fun fun k => mul_div_assoc _ _ _

theorem poi_pos {l : ℝ} (hl : 0 < l) (k : ℕ) : 0 < poi l k :=
  div_pos (mul_pos (Real.exp_pos _) (pow_pos hl k)) (Nat.cast_pos.mpr (Nat.factorial_pos k))

/-- The one-count cross moment about any strictly positive reference mean. -/
theorem poi_cross (x y : ℝ) {z : ℝ} (hz : 0 < z) :
    HasSum (fun k => poi x k * poi y k / poi z k)
      (Real.exp ((x - z) * (y - z) / z)) := by
  rw [show (x - z) * (y - z) / z = (-x + -y - -z) + x * y / z by
        field_simp
        ring,
      Real.exp_add, Real.exp_sub, Real.exp_add]
  refine ((exp_series (x * y / z)).mul_left _).congr_fun fun k => ?_
  unfold poi
  rw [div_pow, mul_pow]
  have hf : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  field_simp

private theorem split_pos {b : ℝ} (hb : |b| < 1) : 0 < 1 + b ∧ 0 < 1 - b := by
  obtain ⟨hl, hr⟩ := abs_lt.mp hb
  exact ⟨by linarith, sub_pos.mpr hr⟩

theorem pair_law {t u b : ℝ} (ht : 0 ≤ t) (hu : 0 < u) (hb : |b| < 1) :
    Law (pair t u b) := by
  obtain ⟨h₁, h₂⟩ := split_pos hb
  have hp := poi_law (show 0 ≤ t * u * (1 + b) / 2 by positivity)
  have hm := poi_law (show 0 ≤ t * u * (1 - b) / 2 by positivity)
  refine ⟨fun i => mul_nonneg (hp.1 _) (hm.1 _), ?_⟩
  have hs := hp.2.mul hm.2 (hp.2.summable.mul_of_nonneg hm.2.summable hp.1 hm.1)
  rw [one_mul] at hs
  exact hs

theorem pair_pos {t u b : ℝ} (ht : 0 < t) (hu : 0 < u) (hb : |b| < 1) (i : Counts) :
    0 < pair t u b i := by
  obtain ⟨h₁, h₂⟩ := split_pos hb
  exact mul_pos (poi_pos (by positivity) _) (poi_pos (by positivity) _)

/-- At fixed exposure, strictly interior parameters give identical support. -/
theorem pair_zero_iff {t u v b c : ℝ} (ht : 0 ≤ t) (hu : 0 < u) (hv : 0 < v)
    (hb : |b| < 1) (hc : |c| < 1) (i : Counts) : pair t u b i = 0 ↔ pair t v c i = 0 := by
  rcases ht.eq_or_lt with h | ht
  · subst t
    simp only [pair, zero_mul]
  · simp only [(pair_pos ht hu hb i).ne', (pair_pos ht hv hc i).ne']

/-- Every alternative is supported on the reference law, even at zero exposure. -/
theorem pair_abs_continuous {t u b j : ℝ} (ht : 0 ≤ t) (hu : 0 < u) (hj : 0 < j)
    (hb : |b| < 1) (i : Counts) : pair t j 0 i = 0 → pair t u b i = 0 :=
  (pair_zero_iff ht hj hu (by norm_num) hb i).mp

private theorem poi_cross_nonneg {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ (fun k => poi x k * poi y k / poi z k) :=
  fun k => div_nonneg (mul_nonneg ((poi_law hx).1 k) ((poi_law hy).1 k)) ((poi_law hz).1 k)

private theorem outer_hasSum {p q : ℕ → ℝ} {s t : ℝ}
    (hp : HasSum p s) (hq : HasSum q t) (hn : 0 ≤ p) (hm : 0 ≤ q) :
    HasSum (outer p q) (s * t) :=
  hp.mul hq (hp.summable.mul_of_nonneg hq.summable hn hm)

private theorem outer_cross_split (a b p c d q : ℕ → ℝ) :
    (fun i => outer a c i * outer b d i / outer p q i) =
    outer (fun k => a k * b k / p k) (fun k => c k * d k / q k) := by
  funext i
  unfold outer
  rw [mul_mul_mul_comm, mul_div_mul_comm]

private theorem pair_exponent {t j : ℝ} (ht : 0 < t) (hj : 0 < j) (u v b c : ℝ) :
    (t*u*(1+b)/2 - t*j/2) * (t*v*(1+c)/2 - t*j/2) / (t*j/2) +
    (t*u*(1-b)/2 - t*j/2) * (t*v*(1-c)/2 - t*j/2) / (t*j/2) =
    t * ((u-j)*(v-j) + u*v*b*c) / j := by
  field_simp
  ring

/-- Exact two-count cross moment of the likelihood ratios about the unbiased law. -/
theorem pair_cross {t u v b c j : ℝ} (ht : 0 ≤ t) (hu : 0 < u) (hv : 0 < v)
    (hj : 0 < j) (hb : |b| < 1) (hc : |c| < 1) :
    HasSum (fun i => pair t u b i * pair t v c i / pair t j 0 i)
      (Real.exp (t * ((u - j) * (v - j) + u * v * b * c) / j)) := by
  rcases ht.eq_or_lt with h | ht
  · subst t
    simpa only [pair, zero_mul, zero_div, Real.exp_zero, mul_self_div_self]
      using (pair_law (le_refl 0) hu hb).2
  obtain ⟨hb₁, hb₂⟩ := split_pos hb
  obtain ⟨hc₁, hc₂⟩ := split_pos hc
  have hz : 0 < t * j / 2 := by positivity
  have hp := poi_cross (t * u * (1 + b) / 2) (t * v * (1 + c) / 2) hz
  have hm := poi_cross (t * u * (1 - b) / 2) (t * v * (1 - c) / 2) hz
  rw [← pair_exponent ht hj, Real.exp_add]
  simp only [pair, add_zero, sub_zero, mul_one, outer_cross_split]
  exact outer_hasSum hp hm
    (poi_cross_nonneg (by positivity) (by positivity) hz.le)
    (poi_cross_nonneg (by positivity) (by positivity) hz.le)

end Joint

#print axioms Joint.poi_law
#print axioms Joint.poi_cross
#print axioms Joint.pair_law
#print axioms Joint.pair_pos
#print axioms Joint.pair_abs_continuous
#print axioms Joint.pair_cross
