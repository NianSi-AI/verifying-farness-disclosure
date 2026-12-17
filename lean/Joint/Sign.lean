module

public import Joint.Charge

@[expose] public section

/-!
A uniform hidden sign has likelihoods `p` and `q`. The first observation
controls the squared posterior mean. For a second observation with matching
likelihood-ratio moments we compute the conditional squared error exactly.
All statements allow vanishing masses.
-/
noncomputable section
namespace Joint

variable {α β : Type*} {p q r : α → ℝ} {c d : ℝ}

/-- Marginal law of an observation after integrating out a fair sign. -/
def avg (p q : α → ℝ) : α → ℝ := fun i => (p i + q i) / 2

/-- Posterior mean of the sign, set to zero on null observations. -/
def postMean (p q : α → ℝ) : α → ℝ := fun i => (p i - q i) / (p i + q i)

theorem law_avg (hp : Law p) (hq : Law q) : Law (avg p q) := by
  refine ⟨fun i => div_nonneg (add_nonneg (hp.1 i) (hq.1 i)) (by norm_num), ?_⟩
  have h := (hp.2.add hq.2).div_const 2
  norm_num at h
  exact h

theorem avg_mul_postMean (hp : Law p) (hq : Law q) (i : α) :
    avg p q i * postMean p q i = (p i - q i) / 2 := by
  unfold avg postMean
  by_cases h : p i + q i = 0
  · have hp₀ : p i = 0 := by linarith [hp.1 i, hq.1 i]
    have hq₀ : q i = 0 := by linarith
    simp [hp₀, hq₀]
  · field_simp

private theorem sign_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a - b) / 2) ^ 2 ≤ (a + b) / 2 * ((a + b) / 2) := by
  nlinarith only [mul_nonneg ha hb]

private theorem sign_envelope {a b t u w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht₀ : 0 ≤ t) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (h₁ : (a - t) ^ 2 ≤ t * u) (h₂ : (b - t) ^ 2 ≤ t * w) :
    ((a - b) / 2) ^ 2 ≤ (a + b) / 2 * (u + w) := by
  rcases le_or_gt t (a + b) with h | h
  · have hs := mul_le_mul_of_nonneg_right h (add_nonneg hu hw)
    nlinarith only [h₁, h₂, hs, sq_nonneg (a + b - 2 * t)]
  · have ht := lt_of_le_of_lt (add_nonneg ha hb) h
    have hm : (a + b) / 2 ≤ u + w := by
      apply le_of_mul_le_mul_left _ ht
      have hs := mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 4 * t - (a + b) by linarith only [h, ht₀])
      nlinarith only [h₁, h₂, hs, sq_nonneg (a - b)]
    exact (sign_sq_le ha hb).trans
      (mul_le_mul_of_nonneg_left hm (div_nonneg (add_nonneg ha hb) (by norm_num)))

theorem posterior_charge_one (hp : Law p) (hq : Law q) :
    Charge (fun i => (p i - q i) / 2) (avg p q) 1 := by
  have ha := law_avg hp hq
  exact ⟨_, ha.1, ha.2.summable, ha.2.tsum_eq.le, fun i => sign_sq_le (hp.1 i) (hq.1 i)⟩

/-- The posterior sign has second moment at most one, and at most twice
the common squared-distance bound to a reference law. -/
theorem posterior_charge (hp : Law p) (hq : Law q) (hr : Law r)
    (hc₁ : Charge (fun i => p i - r i) r d)
    (hc₂ : Charge (fun i => q i - r i) r d) :
    Charge (fun i => (p i - q i) / 2) (avg p q) (min 1 (2 * d)) := by
  rcases le_total 1 (2 * d) with h | h
  · rw [min_eq_left h]
    exact posterior_charge_one hp hq
  · rw [min_eq_right h]
    obtain ⟨u, hu, su, mu, pu⟩ := hc₁
    obtain ⟨w, hw, sw, mw, pw⟩ := hc₂
    have hs := su.hasSum.add sw.hasSum
    refine ⟨_, fun i => add_nonneg (hu i) (hw i), hs.summable, hs.tsum_eq.le.trans ?_,
      fun i => sign_envelope (hp.1 i) (hq.1 i) (hr.1 i) (hu i) (hw i) (pu i) (pw i)⟩
    linarith only [mu, mw]

/-- Read the certificate as an expectation under the marginal law. -/
theorem posterior_moment (hp : Law p) (hq : Law q)
    (hc : Charge (fun i => (p i - q i) / 2) (avg p q) c) :
    Summable (fun i => avg p q i * postMean p q i ^ 2) ∧
      (∑' i, avg p q i * postMean p q i ^ 2) ≤ c := by
  obtain ⟨w, hw, sw, mw, pw⟩ := hc
  have ha := law_avg hp hq
  have hb : ∀ i, avg p q i * postMean p q i ^ 2 ≤ w i := by
    intro i
    rcases (ha.1 i).eq_or_lt with hi | hi
    · rw [← hi, zero_mul]
      exact hw i
    · apply le_of_mul_le_mul_left _ hi
      have h := pw i
      dsimp only at h
      rw [← avg_mul_postMean hp hq i, mul_pow] at h
      rw [← mul_assoc, ← sq]
      exact h
  have hs := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (ha.1 i) (sq_nonneg (postMean p q i))) hb sw
  exact ⟨hs, (hs.tsum_le_tsum hb sw).trans mw⟩

variable {v vp vm : β → ℝ} {x : ℝ}

/-- At posterior mean `t`, the second observation has this excess over its
reference law. -/
def signShift (vp vm v : β → ℝ) (t : ℝ) (j : β) : ℝ :=
  (1 + t) / 2 * vp j + (1 - t) / 2 * vm j - v j

/-- Exact second moment for a fixed posterior mean. The coefficient of
`t ^ 2` is the odd part of the exponential cross-moment kernel. -/
theorem signShift_hasSum (hv : Law v) (hpv : Law vp) (hmv : Law vm)
    (hAC : ∀ j, v j = 0 → vp j = 0 ∧ vm j = 0)
    (hplus : HasSum (fun j => vp j ^ 2 / v j) (Real.exp x))
    (hminus : HasSum (fun j => vm j ^ 2 / v j) (Real.exp x))
    (hcross : HasSum (fun j => vp j * vm j / v j) (Real.exp (-x))) (t : ℝ) :
    HasSum (fun j => signShift vp vm v t j ^ 2 / v j)
      (Real.cosh x - 1 + t ^ 2 * Real.sinh x) := by
  let a := (1 + t) / 2
  let b := (1 - t) / 2
  have hs := ((hplus.mul_left (a ^ 2)).add (hminus.mul_left (b ^ 2))).add
    (hcross.mul_left (2 * a * b))
  have ht := ((hs.sub (hpv.2.mul_left (2 * a))).sub (hmv.2.mul_left (2 * b))).add hv.2
  have e : Real.cosh x - 1 + t ^ 2 * Real.sinh x =
      a ^ 2 * Real.exp x + b ^ 2 * Real.exp x + 2 * a * b * Real.exp (-x)
        - 2 * a * 1 - 2 * b * 1 + 1 := by
    rw [Real.cosh_eq, Real.sinh_eq]
    dsimp [a, b]
    ring
  rw [e]
  refine ht.congr_fun fun j => ?_
  change (a * vp j + b * vm j - v j) ^ 2 / v j = _
  by_cases hj : v j = 0
  · obtain ⟨hp, hm⟩ := hAC j hj
    simp [hj, hp, hm]
  · field_simp
    ring

/-- Pull the marginal law out of the difference of joint laws, including
at observations where the marginal vanishes. -/
theorem blind_factor (hp : Law p) (hq : Law q) (vp vm v : β → ℝ) (z : α × β) :
    avg (outer p vp) (outer q vm) z - outer (avg p q) v z =
      avg p q z.1 * signShift vp vm v (postMean p q z.1) z.2 := by
  have h := avg_mul_postMean hp hq z.1
  unfold avg at h
  unfold avg outer signShift
  linear_combination (vm z.2 - vp z.2) / 2 * h

/-- The joint squared distance equals the even part of the moment kernel
minus one, plus its odd part weighted by the posterior second moment. -/
theorem blind_hasSum (hp : Law p) (hq : Law q) (hv : Law v) (hpv : Law vp) (hmv : Law vm)
    (hAC : ∀ j, v j = 0 → vp j = 0 ∧ vm j = 0)
    (hplus : HasSum (fun j => vp j ^ 2 / v j) (Real.exp x))
    (hminus : HasSum (fun j => vm j ^ 2 / v j) (Real.exp x))
    (hcross : HasSum (fun j => vp j * vm j / v j) (Real.exp (-x))) :
    HasSum (fun z => (avg (outer p vp) (outer q vm) z - outer (avg p q) v z) ^ 2 /
        outer (avg p q) v z)
      (Real.cosh x - 1 + (∑' i, avg p q i * postMean p q i ^ 2) * Real.sinh x) := by
  have ha := law_avg hp hq
  have hs := (posterior_moment hp hq (posterior_charge_one hp hq)).1
  have hsum := (ha.2.mul_right (Real.cosh x - 1)).add (hs.hasSum.mul_right (Real.sinh x))
  rw [one_mul] at hsum
  refine nonneg_hasSum_prod (fun z => div_nonneg (sq_nonneg _) ((ha.outer hv).1 z))
    (fun i => ?_) hsum
  have hrow := (signShift_hasSum hv hpv hmv hAC hplus hminus hcross
    (postMean p q i)).mul_left (avg p q i)
  rw [mul_add, ← mul_assoc (avg p q i) (postMean p q i ^ 2)] at hrow
  refine hrow.congr_fun fun j => ?_
  rw [blind_factor hp hq, mul_pow]
  change (avg p q i ^ 2 * signShift vp vm v (postMean p q i) j ^ 2) /
    (avg p q i * v j) = _
  rw [mul_div_mul_comm, sq (avg p q i), mul_self_div_self]

/-- A charge certificate for the correlated mixture against its null.
Absolute continuity, including zero masses, is checked separately from
the squared-ratio summation. -/
theorem blind_charge (hp : Law p) (hq : Law q) (hv : Law v) (hpv : Law vp) (hmv : Law vm)
    (hAC : ∀ j, v j = 0 → vp j = 0 ∧ vm j = 0) (hx : 0 ≤ x)
    (hplus : HasSum (fun j => vp j ^ 2 / v j) (Real.exp x))
    (hminus : HasSum (fun j => vm j ^ 2 / v j) (Real.exp x))
    (hcross : HasSum (fun j => vp j * vm j / v j) (Real.exp (-x)))
    (hc : Charge (fun i => (p i - q i) / 2) (avg p q) c) :
    Charge (fun z => avg (outer p vp) (outer q vm) z - outer (avg p q) v z)
      (outer (avg p q) v) (Real.cosh x - 1 + c * Real.sinh x) := by
  have hs := blind_hasSum hp hq hv hpv hmv hAC hplus hminus hcross
  refine (Charge.of_ratio ((law_avg hp hq).outer hv).1 ?_ hs).mono ?_
  · intro z hz
    rw [blind_factor hp hq]
    rcases mul_eq_zero.mp hz with ha | hv₀
    · rw [ha, zero_mul]
    · obtain ⟨h₁, h₂⟩ := hAC z.2 hv₀
      simp [signShift, hv₀, h₁, h₂]
  · have hn : 0 ≤ Real.sinh x := by
      rw [Real.sinh_eq]
      exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)
    exact add_le_add_right (mul_le_mul_of_nonneg_right (posterior_moment hp hq hc).2 hn) _

end Joint

#print axioms Joint.posterior_charge
#print axioms Joint.posterior_moment
#print axioms Joint.signShift_hasSum
#print axioms Joint.blind_hasSum
#print axioms Joint.blind_charge
