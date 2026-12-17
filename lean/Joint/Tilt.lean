module

public import Joint.Estimates

@[expose] public section

/-!
# One-way transfer by exponential tilting

The alternative varies the bias of a pair with fixed mass `v`. The null
varies the common mass of an unbiased pair. Its prior exactly cancels the
change of the archive Poisson exponential. All density identities are
multiplicative and therefore include zero exposure and null atoms.
-/
noncomputable section
namespace Joint.Tilt

variable {a z v b p π : ℝ}

/-- Archive density of the unbiased, random-mass light sublaw after tilting. -/
def cap (b : ℝ) (k : ℕ) : ℝ := ((1+b)^k + (1-b)^k)/2

/-- Archive density of the fair mixture of the two opposite biases. -/
def g (b : ℝ) (u : Counts) : ℝ :=
  ((1+b)^u.1 * (1-b)^u.2 + (1-b)^u.1 * (1+b)^u.2)/2

/-- Posterior mean of the sign of the common mass perturbation. -/
def mean (b : ℝ) (k : ℕ) : ℝ := ((1+b)^k - (1-b)^k)/(2*cap b k)

/-- Probability of a light report from either light null subtype. -/
def prob (b : ℝ) (u : Counts) : ℝ := g b u / cap b (u.1+u.2)

theorem cap_sub_g (b : ℝ) (u : Counts) :
    2*(cap b (u.1+u.2) - g b u) =
      ((1+b)^u.1 - (1-b)^u.1)*((1+b)^u.2 - (1-b)^u.2) := by
  unfold cap g
  rw [pow_add,pow_add]
  ring

theorem cap_pos (hb : 0 ≤ b) (hb' : b ≤ 1/2) (k : ℕ) : 0 < cap b k := by
  have hm : 0 < 1-b := by linarith
  unfold cap
  positivity

theorem g_nonneg (hb : 0 ≤ b) (hb' : b ≤ 1/2) (u : Counts) : 0 ≤ g b u := by
  have hm : 0 < 1-b := by linarith
  unfold g
  positivity

theorem pow_diff_nonneg (hb : 0 ≤ b) (hb' : b ≤ 1/2) (k : ℕ) :
    0 ≤ (1+b)^k - (1-b)^k :=
  sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by linarith) k)

theorem g_le_cap (hb : 0 ≤ b) (hb' : b ≤ 1/2) (u : Counts) :
    g b u ≤ cap b (u.1+u.2) := by
  have h := mul_nonneg (pow_diff_nonneg hb hb' u.1) (pow_diff_nonneg hb hb' u.2)
  rw [← cap_sub_g b u] at h
  linarith only [h]

theorem cap_eq_g_of_small (b : ℝ) {u : Counts} (hu : u.1 + u.2 ≤ 1) :
    cap b (u.1+u.2) = g b u := by
  have h := cap_sub_g b u
  rcases (show u.1 = 0 ∨ u.2 = 0 by omega) with he|he <;>
    simp only [he,pow_zero,sub_self,zero_mul,mul_zero] at h ⊢ <;> linarith only [h]

theorem prob_bounds (hb : 0 ≤ b) (hb' : b ≤ 1/2) (u : Counts) :
    0 ≤ prob b u ∧ prob b u ≤ 1 :=
  ⟨div_nonneg (g_nonneg hb hb' u) (cap_pos hb hb' _).le,
    (div_le_one (cap_pos hb hb' _)).mpr (g_le_cap hb hb' u)⟩

theorem two_mul_cap (b : ℝ) (k : ℕ) : 2 * cap b k = (1+b)^k + (1-b)^k := by
  unfold cap
  ring

/-- At each additional count the numerator increases by `b` times the
previous denominator, and the denominator is nondecreasing. -/
theorem pow_diff_le (hb : 0 ≤ b) (hb' : b ≤ 1/2) (k : ℕ) :
    (1+b)^k - (1-b)^k ≤ k*b*((1+b)^k + (1-b)^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,pow_succ,pow_succ]
    have h : (1+b)^k + (1-b)^k ≤ (1+b)^k*(1+b)+(1-b)^k*(1-b) := by
      nlinarith only [mul_nonneg hb (pow_diff_nonneg hb hb' k)]
    calc
      _ = ((1+b)^k - (1-b)^k) + b*((1+b)^k+(1-b)^k) := by ring
      _ ≤ k*b*((1+b)^k+(1-b)^k) + b*((1+b)^k+(1-b)^k) := add_le_add_left ih _
      _ = (k+1:ℝ)*b*((1+b)^k+(1-b)^k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

theorem mean_bounds (hb : 0 ≤ b) (hb' : b ≤ 1/2) (k : ℕ) :
    0 ≤ mean b k ∧ mean b k ≤ k*b := by
  have hc : 0 < 2*cap b k := mul_pos (by norm_num) (cap_pos hb hb' k)
  refine ⟨div_nonneg (pow_diff_nonneg hb hb' k) hc.le, (div_le_iff₀ hc).mpr ?_⟩
  rw [two_mul_cap]
  exact pow_diff_le hb hb' k

theorem mean_le_one (hb : 0 ≤ b) (hb' : b ≤ 1/2) (k : ℕ) : mean b k ≤ 1 := by
  apply (div_le_one (mul_pos (by norm_num) (cap_pos hb hb' k))).mpr
  rw [two_mul_cap]
  linarith only [pow_nonneg (show 0 ≤ 1-b by linarith) k]

theorem mean_weights (hb : 0 ≤ b) (hb' : b ≤ 1/2) (k : ℕ) :
    (1+mean b k)/2 = (1+b)^k/(2*cap b k) ∧
    (1-mean b k)/2 = (1-b)^k/(2*cap b k) := by
  have hc := cap_pos hb hb' k
  unfold mean
  constructor <;> field_simp <;> linarith only [two_mul_cap b k]

/-- A geometric bound useful for summing the excess over rare archives. -/
theorem pow_diff_geometric (hb : 0 ≤ b) (hb' : b ≤ 1/2) (k : ℕ) :
    (1+b)^k - (1-b)^k ≤ 2*((2:ℝ)^k-1)*b := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hm : (1-b)^k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [pow_succ,pow_succ,pow_succ]
    calc
      _ = (1+b)*((1+b)^k-(1-b)^k) + 2*b*(1-b)^k := by ring
      _ ≤ 2*(2*((2:ℝ)^k-1)*b) + 2*b*1 :=
        add_le_add (mul_le_mul (by linarith) ih (pow_diff_nonneg hb hb' k) (by norm_num))
          (mul_le_mul_of_nonneg_left hm (by positivity))
      _ = _ := by ring

theorem cap_sub_g_le (hb : 0 ≤ b) (hb' : b ≤ 1/2) (u : Counts) :
    cap b (u.1+u.2) - g b u ≤ (2:ℝ)^(u.1+u.2+1)*b^2 := by
  have h (k : ℕ) : (1+b)^k - (1-b)^k ≤ 2*(2:ℝ)^k*b := by
    linarith only [pow_diff_geometric hb hb' k,hb]
  have h₁ := mul_le_mul (h u.1) (h u.2) (pow_diff_nonneg hb hb' u.2) (by positivity)
  rw [← cap_sub_g b u] at h₁
  rw [pow_succ,pow_add]
  linarith only [h₁]

/-- Denominators in counting coordinates do not depend on either parameter. -/
theorem pair_form (a v b : ℝ) (u : Counts) :
    pair a v b u = Real.exp (-(a*v)) *
      ((a*v*(1+b)/2)^u.1 * (a*v*(1-b)/2)^u.2) /
      ((u.1.factorial : ℝ)*u.2.factorial) := by
  unfold pair outer poi
  rw [div_mul_div_comm,mul_mul_mul_comm,← Real.exp_add,
    show -(a*v*(1+b)/2) + -(a*v*(1-b)/2) = -(a*v) by ring]

theorem pair_density (a v b : ℝ) (u : Counts) :
    pair a v b u = pair a v 0 u * ((1+b)^u.1 * (1-b)^u.2) := by
  rw [pair_form,pair_form]
  simp only [add_zero,sub_zero,mul_one]
  rw [show a*v*(1+b)/2 = a*v/2*(1+b) by ring,
    show a*v*(1-b)/2 = a*v/2*(1-b) by ring,mul_pow,mul_pow (a*v/2) (1-b)]
  ring

theorem avg_density (a v b : ℝ) (u : Counts) :
    avg (pair a v b) (pair a v (-b)) u = pair a v 0 u * g b u := by
  unfold avg g
  rw [pair_density a v b,pair_density a v (-b),sub_neg_eq_add,← sub_eq_add_neg]
  ring

theorem pair_density_flat (a N b : ℝ) (u : Counts) :
    pair a (1/N) b u = Estimate.flat a N u * ((1+b)^u.1 * (1-b)^u.2) ∧
    pair a (1/N) (-b) u = Estimate.flat a N u * ((1-b)^u.1 * (1+b)^u.2) := by
  refine ⟨pair_density a (1/N) b u,?_⟩
  simpa only [Estimate.flat,← sub_eq_add_neg,sub_neg_eq_add] using pair_density a (1/N) (-b) u

theorem lit_density {N : ℝ} (ha : 0 ≤ a) (hN : 0 < N) (hb : |b| < 1) (u : Counts) :
    (Estimate.lit ha hN hb).mix u = Estimate.flat a N u * g b u :=
  avg_density a (1/N) b u

/-- Exact cancellation of the change in total Poisson intensity. -/
theorem prior_cancel (a v b : ℝ) (u : Counts) :
    Real.exp (a*v*b) * pair a (v*(1+b)) 0 u =
      pair a v 0 u * (1+b)^(u.1+u.2) := by
  rw [pair_form,pair_form]
  simp only [add_zero,sub_zero,mul_one]
  rw [← mul_div_assoc,← mul_assoc,← Real.exp_add,
    show a*v*b + -(a*(v*(1+b))) = -(a*v) by ring,
    show a*(v*(1+b))/2 = a*v/2*(1+b) by ring,pow_add,
    mul_pow (a*v/2) (1+b),mul_pow (a*v/2) (1+b)]
  ring

theorem prior_cancel_flat (a N b : ℝ) (u : Counts) :
    Real.exp (a*b/N) * pair a ((1+b)/N) 0 u =
      Estimate.flat a N u * (1+b)^(u.1+u.2) := by
  rw [show a*b/N = a*(1/N)*b by ring,show (1+b)/N = 1/N*(1+b) by ring]
  exact prior_cancel a (1/N) b u

/-- Each light null subtype gets this weight, evaluated at `b` and `-b`. -/
def weight (a v b p : ℝ) : ℝ := p * Real.exp (a*v*b) / 2

/-- Mass taken from the heavy null prior to finance the two tilted subtypes. -/
def delta (a v b p : ℝ) : ℝ := p * (Real.cosh (a*v*b) - 1)

theorem weight_nonneg (hp : 0 ≤ p) (a v b : ℝ) : 0 ≤ weight a v b p := by
  unfold weight
  positivity

theorem delta_nonneg (hp : 0 ≤ p) (a v b : ℝ) : 0 ≤ delta a v b p := by
  apply mul_nonneg hp
  rw [Real.cosh_eq]
  linarith only [Real.add_one_le_exp (a*v*b),Real.add_one_le_exp (-(a*v*b))]

theorem delta_le (hp : 0 ≤ p) (h : 0 ≤ a*v*b) (h' : a*v*b ≤ 1) :
    delta a v b p ≤ p*(a*v*b)^2 :=
  mul_le_mul_of_nonneg_left (cosh_small h h') hp

theorem weight_sum (a v b p : ℝ) :
    weight a v b p + weight a v (-b) p = p + delta a v b p := by
  unfold weight delta
  rw [Real.cosh_eq,mul_neg]
  ring

theorem prior_total (h : π+p=1) (a v b : ℝ) :
    (π-delta a v b p) + weight a v b p + weight a v (-b) p = 1 := by
  rw [add_assoc,weight_sum]
  linarith only [h]

theorem weight_cancel (a v b p : ℝ) (u : Counts) :
    weight a v b p * pair a (v*(1+b)) 0 u =
      p * pair a v 0 u * ((1+b)^(u.1+u.2)/2) := by
  unfold weight
  linear_combination p / 2 * prior_cancel a v b u

theorem light_archive (a v b p : ℝ) (u : Counts) :
    weight a v b p * pair a (v*(1+b)) 0 u +
      weight a v (-b) p * pair a (v*(1-b)) 0 u =
      p * pair a v 0 u * cap b (u.1+u.2) := by
  have hm := weight_cancel a v (-b) p u
  rw [← sub_eq_add_neg] at hm
  rw [weight_cancel,hm]
  unfold cap
  ring

theorem light_archive_flat (a N b p : ℝ) (u : Counts) :
    p * Real.exp (a*b/N) / 2 * pair a ((1+b)/N) 0 u +
      p * Real.exp (-(a*b/N)) / 2 * pair a ((1-b)/N) 0 u =
      p * Estimate.flat a N u * cap b (u.1+u.2) := by
  have hm := prior_cancel_flat a N (-b) u
  rw [← sub_eq_add_neg,mul_neg,neg_div] at hm
  unfold cap
  linear_combination p / 2 * prior_cancel_flat a N b u + p / 2 * hm

/-- Null types in order: heavy, light with larger mass, light with smaller mass. -/
def prior (a v b π p : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then π-delta a v b p else if i = 1 then weight a v b p else weight a v (-b) p

theorem prior_law (hp : 0 ≤ p) (htot : π+p=1) (hδ : delta a v b p ≤ π) :
    Law (prior a v b π p) := by
  refine ⟨fun i => ?_, ?_⟩
  · unfold prior
    split
    · exact sub_nonneg.mpr hδ
    · split <;> exact weight_nonneg hp _ _ _
  · convert hasSum_fintype (prior a v b π p) using 1
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    change 1 = (π-delta a v b p) + (weight a v b p + weight a v (-b) p)
    rw [← add_assoc]
    exact (prior_total htot a v b).symm

/-- A sufficient sparse-regime condition for the heavy prior to remain
nonnegative. Here `d` is the inverse heavy mass and `N` the inverse light mass. -/
theorem delta_le_heavy {N d : ℝ} (ha : 0 ≤ a) (hN : 0 < N)
    (had : a ≤ d) (hdN : 100*d ≤ N) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    delta a (1/N) b p ≤ d/(100*N) := by
  have hτ : 0 ≤ a*(1/N)*b := by positivity
  have h₁ : a*(1/N)*b ≤ d/N := by
    rw [← mul_div_assoc, mul_one]
    exact (mul_le_of_le_one_right (by positivity) (show b ≤ 1 by linarith)).trans
      (div_le_div_of_nonneg_right had hN.le)
  have h₂ : d/N ≤ 1/100 := (div_le_iff₀ hN).mpr (by linarith)
  have h₃ := h₁.trans h₂
  calc
    _ ≤ p*(a*(1/N)*b)^2 := delta_le hp hτ (by linarith)
    _ ≤ (a*(1/N)*b)^2 := mul_le_of_le_one_left (sq_nonneg _) hp'
    _ ≤ d/N * (1/100) := by
      rw [sq]
      exact mul_le_mul h₁ h₃ hτ (hτ.trans h₁)
    _ = _ := by ring

theorem prior_law_flat {N d : ℝ} (ha : 0 ≤ a) (hN : 0 < N)
    (had : a ≤ d) (hdN : 100*d ≤ N) (hb : 0 ≤ b) (hb' : b ≤ 1/2) :
    Law (prior a (1/N) b (d/(100*N)) (1-d/(100*N))) := by
  have hd := ha.trans had
  have hπ : d/(100*N) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hp := sub_nonneg.mpr hπ
  exact prior_law hp (by ring)
    (delta_le_heavy ha hN had hdN hb hb' hp (sub_le_self _ (by positivity)))

/-- Here `d` denotes the heavy mass itself. -/
def mass (d v b : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then d else if i = 1 then v*(1+b) else v*(1-b)

theorem mass_ge_half {d : ℝ} (hv : 0 ≤ v) (hd : v/2 ≤ d)
    (hb : 0 ≤ b) (hb' : b ≤ 1/2) (i : Fin 3) :
    v/2 ≤ mass d v b i := by
  unfold mass
  split
  · exact hd
  · split <;> rw [div_eq_mul_one_div] <;>
      exact mul_le_mul_of_nonneg_left (by linarith) hv

/-- A pointwise lower bound on the total null mass for every prior draw. -/
theorem total_mass_ge_half {N : ℕ} {d : ℝ} (hN : 0 < (N:ℝ)) (hd : 0 < d)
    (hdN : d ≤ N) (hb : 0 ≤ b) (hb' : b ≤ 1/2) (θ : Fin N → Fin 3) :
    1/2 ≤ ∑ i, mass (1/d) (1/(N:ℝ)) b (θ i) := by
  have hv := one_div_pos.mpr hN
  have hh : 1/(N:ℝ)/2 ≤ 1/d :=
    (show 1/(N:ℝ)/2 ≤ 1/N by linarith).trans (one_div_le_one_div_of_le hd hdN)
  calc
    _ = ∑ _i : Fin N, 1/(N:ℝ)/2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => mass_ge_half hv.le hh hb hb' (θ i)

/-- Null blind law conditional on a light archive count. The genuine blind
observation on each subtype still uses its original, fixed pair mass. -/
def predict (z v b : ℝ) (k : ℕ) (w : Counts) : ℝ :=
  (1+mean b k)/2 * pair z (v*(1+b)) 0 w +
  (1-mean b k)/2 * pair z (v*(1-b)) 0 w

theorem predict_signShift (z v b : ℝ) (k : ℕ) (w : Counts) :
    predict z v b k w - pair z v 0 w =
      signShift (pair z (v*(1+b)) 0) (pair z (v*(1-b)) 0) (pair z v 0) (mean b k) w :=
  rfl

theorem predict_law (hz : 0 ≤ z) (hv : 0 < v) (hb : 0 ≤ b) (hb' : b ≤ 1/2) (k : ℕ) :
    Law (predict z v b k) := by
  have hm : 0 < 1-b := by linarith
  have h₁ : 0 ≤ (1+mean b k)/2 := by linarith only [(mean_bounds hb hb' k).1]
  have h₂ : 0 ≤ (1-mean b k)/2 := by linarith only [mean_le_one hb hb' k]
  exact (pair_law hz (show 0 < v*(1+b) by positivity) (by norm_num)).mix
    (pair_law hz (show 0 < v*(1-b) by positivity) (by norm_num)) h₁ h₂ (by ring)

theorem cap_predict (hb : 0 ≤ b) (hb' : b ≤ 1/2) (z v : ℝ) (k : ℕ) (w : Counts) :
    cap b k * predict z v b k w =
      (1+b)^k/2 * pair z (v*(1+b)) 0 w + (1-b)^k/2 * pair z (v*(1-b)) 0 w := by
  have hc := cap_pos hb hb' k
  unfold predict
  rw [(mean_weights hb hb' k).1,(mean_weights hb hb' k).2]
  field_simp

/-- Disintegrate the actual two light null components, using a common
archive-dependent posterior and each component's true blind law. -/
theorem light_archive_blind (hb : 0 ≤ b) (hb' : b ≤ 1/2) (a z v p : ℝ)
    (u w : Counts) :
    weight a v b p * pair a (v*(1+b)) 0 u * pair z (v*(1+b)) 0 w +
      weight a v (-b) p * pair a (v*(1-b)) 0 u * pair z (v*(1-b)) 0 w =
      p * pair a v 0 u * (cap b (u.1+u.2) * predict z v b (u.1+u.2) w) := by
  have hm := weight_cancel a v (-b) p u
  rw [← sub_eq_add_neg] at hm
  rw [weight_cancel,hm,cap_predict hb hb']
  ring

variable {S : Type*} {ha hv : Counts → ℝ} {hs : S → ℝ} {ls : Counts → S → ℝ}

/-- Both light null subtypes use the same report based only on the archive.
A heavy donor always reports according to `hs`. -/
def report (b : ℝ) (hs : S → ℝ) (ls : Counts → S → ℝ) (u : Counts) (s : S) : ℝ :=
  (1-prob b u)*hs s + prob b u*ls u s

theorem report_law (hb : 0 ≤ b) (hb' : b ≤ 1/2) (hhs : Law hs) (hls : ∀ u, Law (ls u))
    (u : Counts) : Law (report b hs ls u) :=
  hhs.mix (hls u) (sub_nonneg.mpr (prob_bounds hb hb' u).2)
    (prob_bounds hb hb' u).1 (sub_add_cancel _ _)

theorem cap_report (hb : 0 ≤ b) (hb' : b ≤ 1/2) (hs : S → ℝ) (ls : Counts → S → ℝ)
    (u : Counts) (s : S) :
    cap b (u.1+u.2) * report b hs ls u s =
      (cap b (u.1+u.2)-g b u)*hs s + g b u*ls u s := by
  have hc := cap_pos hb hb' (u.1+u.2)
  unfold report prob
  field_simp

/-- A light null component before integration over its mass. -/
def component (a z v : ℝ) (r : Counts → S → ℝ) (x : Counts × S × Counts) : ℝ :=
  pair a v 0 x.1 * outer (r x.1) (pair z v 0) x.2

theorem component_law {r : Counts → S → ℝ} (ha₀ : 0 ≤ a) (hz : 0 ≤ z) (hv₀ : 0 < v)
    (hr : ∀ u, Law (r u)) : Law (component a z v r) :=
  (pair_law ha₀ hv₀ (by norm_num)).cond (s := fun u => outer (r u) (pair z v 0))
    fun u => (hr u).outer (pair_law hz hv₀ (by norm_num))

/-- Conditional on a subtype, summing out the simulated report recovers
the original, independent archive and blind experiments. -/
theorem component_marginal {r : Counts → S → ℝ} (hr : ∀ u, Law (r u))
    (a z v : ℝ) (u w : Counts) :
    HasSum (fun s => component a z v r (u,s,w)) (pair a v 0 u * pair z v 0 w) := by
  simpa only [component,outer,one_mul] using! ((hr u).2.mul_right (pair z v 0 w)).mul_left
    (pair a v 0 u)

/-- Actual fake law with a genuine blind observation on each null subtype. -/
def fake (a z v b π p : ℝ) (ha : Counts → ℝ) (hs : S → ℝ) (hv : Counts → ℝ)
    (ls : Counts → S → ℝ) (x : Counts × S × Counts) : ℝ :=
  (π-delta a v b p) * outer ha (outer hs hv) x +
  weight a v b p * component a z (v*(1+b)) (report b hs ls) x +
  weight a v (-b) p * component a z (v*(1-b)) (report b hs ls) x

/-- The hybrid keeps the sign-mixture archive and the light history kernel.
Only the light blind observation is replaced by an unbiased draw. -/
def hybrid (a z v b π p : ℝ) (ha : Counts → ℝ) (hs : S → ℝ) (hv : Counts → ℝ)
    (ls : Counts → S → ℝ) (x : Counts × S × Counts) : ℝ :=
  π * outer ha (outer hs hv) x +
  p * (avg (pair a v b) (pair a v (-b)) x.1 * outer (ls x.1) (pair z v 0) x.2)

theorem fake_law (ha₀ : 0 ≤ a) (hz : 0 ≤ z) (hv₀ : 0 < v)
    (hb : 0 ≤ b) (hb' : b ≤ 1/2) (hp : 0 ≤ p) (htot : π+p=1) (hδ : delta a v b p ≤ π)
    (hha : Law ha) (hhs : Law hs) (hhv : Law hv) (hls : ∀ u, Law (ls u)) :
    Law (fake a z v b π p ha hs hv ls) := by
  have h₁ := hha.outer (hhs.outer hhv)
  have hr := report_law hb hb' hhs hls
  have hm : 0 < 1-b := by linarith
  have h₂ := component_law ha₀ hz (show 0 < v*(1+b) by positivity) hr
  have h₃ := component_law ha₀ hz (show 0 < v*(1-b) by positivity) hr
  refine ⟨fun x => add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hδ) (h₁.1 x))
    (mul_nonneg (weight_nonneg hp a v b) (h₂.1 x)))
    (mul_nonneg (weight_nonneg hp a v (-b)) (h₃.1 x)),?_⟩
  have h := ((h₁.2.mul_left (π-delta a v b p)).add (h₂.2.mul_left (weight a v b p))).add
    (h₃.2.mul_left (weight a v (-b) p))
  simpa only [fake,mul_one,prior_total htot] using! h

theorem hybrid_law (ha₀ : 0 ≤ a) (hz : 0 ≤ z) (hv₀ : 0 < v)
    (hb : 0 ≤ b) (hb' : b ≤ 1/2) (hπ : 0 ≤ π) (hp : 0 ≤ p) (htot : π+p=1)
    (hha : Law ha) (hhs : Law hs) (hhv : Law hv) (hls : ∀ u, Law (ls u)) :
    Law (hybrid a z v b π p ha hs hv ls) := by
  have hb₀ : |b| < 1 := by rw [abs_of_nonneg hb]; linarith
  have h := law_avg (pair_law ha₀ hv₀ hb₀) (pair_law ha₀ hv₀ (by rwa [abs_neg]))
  exact (hha.outer (hhs.outer hhv)).mix
    (h.cond (s := fun u => outer (ls u) (pair z v 0))
      fun u => (hls u).outer (pair_law hz hv₀ (by norm_num))) hπ hp htot

/-- The exact marginal over real archive and blind observations, with no
averaging of blind draws across null subtypes before those draws are made. -/
theorem fake_marginal (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (hhs : Law hs) (hls : ∀ u, Law (ls u)) (a z v π p : ℝ) (ha hv : Counts → ℝ)
    (u w : Counts) :
    HasSum (fun s => fake a z v b π p ha hs hv ls (u,s,w))
      ((π-delta a v b p) * (ha u * hv w) +
      weight a v b p * (pair a (v*(1+b)) 0 u * pair z (v*(1+b)) 0 w) +
      weight a v (-b) p * (pair a (v*(1-b)) 0 u * pair z (v*(1-b)) 0 w)) := by
  have hH : HasSum (fun s => outer ha (outer hs hv) (u,s,w)) (ha u * hv w) := by
    simpa only [outer,one_mul] using! (hhs.2.mul_right (hv w)).mul_left (ha u)
  have hr := report_law hb hb' hhs hls
  exact ((hH.mul_left (π-delta a v b p)).add
    ((component_marginal hr a z (v*(1+b)) u w).mul_left (weight a v b p))).add
    ((component_marginal hr a z (v*(1-b)) u w).mul_left (weight a v (-b) p))

/-- The finite table uses the donor type and the archive, with no blind
input. Its two light rows coincide. -/
def table (b : ℝ) (hs : S → ℝ) (ls : Counts → S → ℝ)
    (i : Fin 3) (u : Counts) : S → ℝ :=
  if i = 0 then hs else report b hs ls u

theorem table_law (hb : 0 ≤ b) (hb' : b ≤ 1/2) (hhs : Law hs) (hls : ∀ u, Law (ls u))
    (i : Fin 3) (u : Counts) : Law (table b hs ls i u) := by
  unfold table
  split
  · exact hhs
  · exact report_law hb hb' hhs hls u

theorem fake_eq_sum (a z d v b π p : ℝ) (hs : S → ℝ) (ls : Counts → S → ℝ)
    (x : Counts × S × Counts) :
    fake a z v b π p (pair a d 0) hs (pair z d 0) ls x =
      ∑ i, prior a v b π p i * component a z (mass d v b i) (table b hs ls i) x := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one,← add_assoc]
  rfl

/-- Realization by an ordinary three-type null prior. A heavy donor always
keeps its heavy history. The archive and blind experiments on every type
use that type's true common mass. -/
theorem implementable (hb : 0 ≤ b) (hb' : b ≤ 1/2) (hp : 0 ≤ p)
    (htot : π+p=1) (hδ : delta a v b p ≤ π) (hhs : Law hs) (hls : ∀ u, Law (ls u))
    (z d : ℝ) :
    Law (prior a v b π p) ∧
    ∃ r : Fin 3 → Counts → S → ℝ, (∀ i u, Law (r i u)) ∧ (∀ u, r 0 u = hs) ∧
      r 1 = r 2 ∧ ∀ x, fake a z v b π p (pair a d 0) hs (pair z d 0) ls x =
        ∑ i, prior a v b π p i * component a z (mass d v b i) (r i) x :=
  ⟨prior_law hp htot hδ, table b hs ls, table_law hb hb' hhs hls, fun _ => rfl, rfl,
    fake_eq_sum a z d v b π p hs ls⟩

/-- The mixture of the two light null components, disintegrated by archive
and report. This form makes the direction of the transfer explicit. -/
theorem light_split (hb : 0 ≤ b) (hb' : b ≤ 1/2) (a z v p : ℝ)
    (hs : S → ℝ) (ls : Counts → S → ℝ) (x : Counts × S × Counts) :
    weight a v b p * component a z (v*(1+b)) (report b hs ls) x +
      weight a v (-b) p * component a z (v*(1-b)) (report b hs ls) x =
    p * pair a v 0 x.1 *
      (((cap b (x.1.1+x.1.2)-g b x.1)*hs x.2.1 + g b x.1*ls x.1 x.2.1) *
        predict z v b (x.1.1+x.1.2) x.2.2) := by
  rw [← cap_report hb hb']
  unfold component outer
  linear_combination report b hs ls x.1 x.2.1 *
    light_archive_blind hb hb' a z v p x.1 x.2.2

/-- Equation (8). The first two terms can be compared to the heavy
component, the last term to the genuine light component. -/
theorem split (hb : 0 ≤ b) (hb' : b ≤ 1/2) (a z v π p : ℝ)
    (ha : Counts → ℝ) (hs : S → ℝ) (hv : Counts → ℝ) (ls : Counts → S → ℝ)
    (x : Counts × S × Counts) :
    fake a z v b π p ha hs hv ls x - hybrid a z v b π p ha hs hv ls x =
      -delta a v b p * outer ha (outer hs hv) x +
      p * ((pair a v 0 x.1 * (cap b (x.1.1+x.1.2) - g b x.1)) *
        outer hs (predict z v b (x.1.1+x.1.2)) x.2) +
      p * ((pair a v 0 x.1 * g b x.1) *
        outer (ls x.1) (fun w => predict z v b (x.1.1+x.1.2) w - pair z v 0 w) x.2) := by
  unfold fake hybrid
  rw [add_assoc,light_split hb hb',avg_density]
  unfold outer
  ring

/-- A form adapted to charging the last term against the light hybrid. -/
theorem split_avg (hb : 0 ≤ b) (hb' : b ≤ 1/2) (a z v π p : ℝ)
    (ha : Counts → ℝ) (hs : S → ℝ) (hv : Counts → ℝ) (ls : Counts → S → ℝ)
    (x : Counts × S × Counts) :
    fake a z v b π p ha hs hv ls x - hybrid a z v b π p ha hs hv ls x =
      -delta a v b p * outer ha (outer hs hv) x +
      p * ((pair a v 0 x.1 * (cap b (x.1.1+x.1.2) - g b x.1)) *
        outer hs (predict z v b (x.1.1+x.1.2)) x.2) +
      p * (avg (pair a v b) (pair a v (-b)) x.1 *
        outer (ls x.1) (fun w => predict z v b (x.1.1+x.1.2) w - pair z v 0 w) x.2) := by
  rw [split hb hb',avg_density]

/-- The report used in the ordinary signal comparison yields exactly this
hybrid, even if the history exposure is large. -/
theorem hybrid_signal (ha₀ : 0 ≤ a) (hz : 0 ≤ z) (hv₀ : 0 < v) (hb : |b| < 1)
    (π p : ℝ) (ha : Counts → ℝ) (hs : S → ℝ) (hv : Counts → ℝ) (B : Signal S)
    (x : Counts × S × Counts) :
    hybrid a z v b π p ha hs hv ((coins ha₀ hv₀ hb).report B) x =
      π * outer ha (outer hs hv) x + p * (coins ha₀ hv₀ hb).hybrid B (coins hz hv₀ hb) x :=
  rfl

end Joint.Tilt

#print axioms Joint.Tilt.cap_sub_g
#print axioms Joint.Tilt.g_le_cap
#print axioms Joint.Tilt.cap_sub_g_le
#print axioms Joint.Tilt.mean_bounds
#print axioms Joint.Tilt.mean_weights
#print axioms Joint.Tilt.lit_density
#print axioms Joint.Tilt.prior_cancel_flat
#print axioms Joint.Tilt.pair_density_flat
#print axioms Joint.Tilt.light_archive_flat
#print axioms Joint.Tilt.prior_law_flat
#print axioms Joint.Tilt.total_mass_ge_half
#print axioms Joint.Tilt.prior_law
#print axioms Joint.Tilt.light_archive
#print axioms Joint.Tilt.predict_law
#print axioms Joint.Tilt.light_archive_blind
#print axioms Joint.Tilt.fake_law
#print axioms Joint.Tilt.hybrid_law
#print axioms Joint.Tilt.fake_marginal
#print axioms Joint.Tilt.implementable
#print axioms Joint.Tilt.split
#print axioms Joint.Tilt.split_avg
#print axioms Joint.Tilt.hybrid_signal
