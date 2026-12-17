module

public import Joint.Online

@[expose] public section

/-!
# A fixed-length blind check

The score may be arbitrary once training has been fixed. Under the null,
every mask of within-pair swaps preserves the law. Averaging over masks
gives a second moment equal to the observed sum of squared differences.
For power, an independent-copy calculation keeps the error of the trained
signal separate from the variability of the blind check.
-/
noncomputable section
namespace Joint.Online

variable {X : Type}

/-- Confirm when the sum of the score differences exceeds four times
their Euclidean norm. In particular a zero vector is never accepted. -/
def checkScore (Z : X → ℝ) {v : ℕ} (x : Fin v → X × X) : ℝ :=
  if 4 * Real.sqrt (∑ j, (Z (x j).1 - Z (x j).2)^2) <
      ∑ j, (Z (x j).1 - Z (x j).2) then 1 else 0

theorem test_checkScore (Z : X → ℝ) (v : ℕ) : Test (checkScore Z (v := v)) := by
  intro x
  unfold checkScore
  split <;> norm_num

/-! ### Iterated finite expectations -/

section Averages
variable {A B : Type}

theorem avg_scale (w f : A → ℝ) (c : ℝ) :
    accept w (fun a => c * f a) = c * accept w f := by
  unfold accept
  rw [← tsum_mul_left]
  exact tsum_congr fun a => mul_left_comm _ _ _

variable [Fintype A] [Fintype B]

theorem avg_add (w f g : A → ℝ) :
    accept w (fun a => f a + g a) = accept w f + accept w g := by
  simp only [accept, tsum_fintype, mul_add, Finset.sum_add_distrib]

theorem avg_sub (w f g : A → ℝ) :
    accept w (fun a => f a - g a) = accept w f - accept w g := by
  simp only [accept, tsum_fintype, mul_sub, Finset.sum_sub_distrib]

theorem avg_prod (w : A → ℝ) (u : B → ℝ) (f : A × B → ℝ) :
    accept (outer w u) f = accept w (fun a => accept u (fun b => f (a, b))) := by
  simp only [accept, tsum_fintype, Fintype.sum_prod_type, outer, Finset.mul_sum, mul_assoc]

theorem avg_comm (w : A → ℝ) (u : B → ℝ) (f : A → B → ℝ) :
    accept w (fun a => accept u (f a)) =
      accept u (fun b => accept w (fun a => f a b)) := by
  simp only [accept, tsum_fintype, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_cons (w : A → ℝ) {v : ℕ} (f : (Fin (v+1) → A) → ℝ) :
    accept (tensor w (v+1)) f =
      accept (tensor w v) (fun x => accept w (fun a => f (Fin.cons a x))) := by
  unfold accept
  rw [← (Fin.consEquiv (n := v) fun _ => A).tsum_eq]
  simp only [tsum_fintype, Fintype.sum_prod_type_right, Fin.consEquiv_apply,
    tensor, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.mul_sum, mul_assoc]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Averages

/-! ### Independent within-pair swaps under the null -/

private def fairSign (_ : Bool) : ℝ := 1/2

private theorem law_fairSign : Law fairSign := by
  refine ⟨fun _ => by norm_num [fairSign], ?_⟩
  convert hasSum_fintype fairSign using 1
  norm_num [fairSign, Fintype.sum_bool]

private theorem sign_second {v : ℕ} (a : Fin v → ℝ) :
    accept (tensor fairSign v) (fun b => (∑ j, tag (b j) * a j)^2) = ∑ j, (a j)^2 := by
  induction v with
  | zero => simp [accept]
  | succ v ih =>
    have head (t : ℝ) :
        accept fairSign (fun z => (tag z * a 0 + t)^2) = (a 0)^2 + t^2 := by
      simp only [accept, tsum_fintype, Fintype.sum_bool, fairSign, tag, ite_true,
        Bool.false_eq_true, ite_false]
      ring
    rw [avg_cons]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, head]
    rw [avg_add, Decision.accept_const (tensor_law law_fairSign v)]
    exact congrArg ((a 0)^2 + ·) (ih fun i => a i.succ)

private theorem sign_bound {v : ℕ} (a : Fin v → ℝ) :
    accept (tensor fairSign v) (fun b =>
      if 4 * Real.sqrt (∑ j, (a j)^2) < ∑ j, tag (b j) * a j then 1 else 0) ≤ 1/16 := by
  let c := ∑ j, (a j)^2
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb := tensor_law law_fairSign v
  rcases hc.eq_or_lt with hz | hpos
  · have ha (j : Fin v) : a j = 0 := by
      have hs := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => sq_nonneg (a i))).mp hz.symm j (Finset.mem_univ _)
      nlinarith only [hs]
    norm_num [ha, accept]
  apply le_of_mul_le_mul_left _ (show 0 < 16 * c by positivity)
  rw [← avg_scale]
  calc
    _ ≤ accept (tensor fairSign v) (fun b => (∑ j, tag (b j) * a j)^2) := by
      apply Decision.accept_mono hb
      intro b
      split
      · next ht =>
          have hn : 0 ≤ 4 * Real.sqrt c := by positivity
          have hs := (sq_le_sq₀ hn (hn.trans ht.le)).mpr ht.le
          rw [mul_pow, Real.sq_sqrt hpos.le] at hs
          norm_num at hs ⊢
          exact hs
      · rw [mul_zero]
        exact sq_nonneg _
    _ = c := sign_second a
    _ = 16 * c * (1/16) := by ring

private def masked {v : ℕ} (b : Fin v → Bool) (x : Fin v → X × X) (j : Fin v) : X × X :=
  if b j then x j else (x j).swap

private theorem mask_bound {v : ℕ} (Z : X → ℝ) (x : Fin v → X × X) :
    accept (tensor fairSign v) (fun b => checkScore Z (masked b x)) ≤ 1/16 := by
  let a := fun i => Z (x i).1 - Z (x i).2
  have hd (b : Fin v → Bool) (j : Fin v) :
      Z (masked b x j).1 - Z (masked b x j).2 = tag (b j) * a j := by
    cases h : b j <;> simp [masked, tag, h, a]
  have ht (z : Bool) : tag z ^ 2 = 1 := by cases z <;> norm_num [tag]
  simp only [checkScore, hd, mul_pow, ht, one_mul]
  exact sign_bound a

private theorem mask_invariant {v : ℕ} (p : X → ℝ) (b : Fin v → Bool)
    (f : (Fin v → X × X) → ℝ) :
    accept (tensor (outer p p) v) (fun x => f (masked b x)) =
      accept (tensor (outer p p) v) f := by
  have h (x : Fin v → X × X) : masked b (masked b x) = x := by
    funext i
    cases hi : b i <;> simp [masked, hi]
  let e : (Fin v → X × X) ≃ (Fin v → X × X) := ⟨masked b, masked b, h, h⟩
  have hm (x : Fin v → X × X) : tensor (outer p p) v (e x) = tensor (outer p p) v x := by
    apply Finset.prod_congr rfl
    intro i _
    change outer p p (masked b x i) = outer p p (x i)
    cases hi : b i <;> simp [masked, hi, outer, mul_comm]
  change accept (tensor (outer p p) v) (fun x => f (e x)) = _
  simpa only [hm, accept] using e.tsum_eq (fun x => tensor (outer p p) v x * f x)

variable [Fintype X] {p q : X → ℝ}

/-- The size guarantee is uniform in the trained score, even if the
score was chosen adversarially before observing the blind block. -/
theorem null_checkScore (hp : Law p) (Z : X → ℝ) (v : ℕ) :
    accept (tensor (outer p p) v) (checkScore Z) ≤ 1/16 := by
  have hx := tensor_law (Decision.law_outer hp hp) v
  have hb := tensor_law law_fairSign v
  have h := Decision.accept_mono hx (mask_bound (v := v) Z)
  rw [Decision.accept_const hx,
    avg_comm _ _ (fun x b => checkScore Z (masked b x))] at h
  simpa only [mask_invariant, Decision.accept_const hb] using h

/-! ### Second moments of independent observations -/

section Moments
variable {A : Type} [Fintype A] {w : A → ℝ}

theorem iid_total (hw : Law w) (f : A → ℝ) (v : ℕ) :
    accept (tensor w v) (fun x => ∑ j, f (x j)) = v * accept w f := by
  induction v with
  | zero => simp [accept]
  | succ v ih =>
    rw [avg_cons]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, avg_add,
      Decision.accept_const hw, Decision.accept_const (tensor_law hw v), ih, Nat.cast_succ]
    ring

private theorem shifted_square (hw : Law w) (f : A → ℝ) (t : ℝ) :
    accept w (fun a => (f a + t)^2) =
      (accept w (fun a => (f a)^2) - (accept w f)^2) + (accept w f + t)^2 := by
  calc
    _ = accept w (fun a => (f a)^2 + 2*t*f a + t^2) := by
      congr 1
      funext a
      ring
    _ = _ := by
      rw [avg_add, avg_add, avg_scale, Decision.accept_const hw]
      ring

/-- Allow any deterministic shift, so after integrating out the first draw
the induction hypothesis applies with the shift increased by its mean. -/
theorem iid_square (hw : Law w) (f : A → ℝ) (v : ℕ) (t : ℝ) :
    accept (tensor w v) (fun x => ((∑ j, f (x j)) + t)^2) =
      v * (accept w (fun a => (f a)^2) - (accept w f)^2) +
        (v * accept w f + t)^2 := by
  induction v generalizing t with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add,
      Decision.accept_const (tensor_law hw 0), Nat.cast_zero, zero_mul]
  | succ v ih =>
    have shift (s : ℝ) : accept w f + (s + t) = s + (accept w f + t) := add_left_comm _ _ _
    rw [avg_cons]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_assoc,
      shifted_square hw, shift]
    rw [avg_add, Decision.accept_const (tensor_law hw v), ih, Nat.cast_succ]
    ring

end Moments

/-! ### Signal and error of the fixed-score check -/

theorem pair_mean (hp : Law p) (hq : Law q) (Z : X → ℝ) :
    accept (outer p q) (fun y => Z y.1 - Z y.2) = signal p q Z := by
  rw [avg_prod]
  simp only [avg_sub, Decision.accept_const hq, Decision.accept_const hp]
  simp only [accept, tsum_fintype, signal, sub_mul, Finset.sum_sub_distrib]

theorem pair_square (hp : Law p) (hq : Law q) (Z : X → ℝ) :
    accept (outer p q) (fun y => (Z y.1 - Z y.2)^2) ≤ 2 * noise p q Z := by
  calc
    _ ≤ accept (outer p q) (fun y => 2 * ((Z y.1)^2 + (Z y.2)^2)) := by
      apply Decision.accept_mono (Decision.law_outer hp hq)
      intro y
      linear_combination sq_nonneg (Z y.1 + Z y.2)
    _ = _ := by
      rw [avg_scale, avg_prod]
      simp only [avg_add, Decision.accept_const hq, Decision.accept_const hp]
      simp only [accept, tsum_fintype, noise, add_mul, Finset.sum_add_distrib]

private theorem miss_cost (t : ℝ) {m c : ℝ} (hm : 0 ≤ m) (hc : 0 ≤ c) :
    m^2 * (1 - (if 4 * Real.sqrt c < t then 1 else 0)) ≤ 4 * (t - m)^2 + 64 * c := by
  split
  · rw [sub_self, mul_zero]
    positivity
  · next ht =>
      rw [sub_zero, mul_one]
      have h : m ≤ m - t + 4 * Real.sqrt c := by linarith only [not_lt.mp ht]
      have hs := (sq_le_sq₀ hm (hm.trans h)).mpr h
      linear_combination hs + sq_nonneg (m - t - 4 * Real.sqrt c) +
        2 * sq_nonneg (m - t) + 32 * Real.sq_sqrt hc + 32 * hc

/-- An unnormalized miss bound at any nonnegative target mean.
This form can be averaged over training without dividing by the signal. -/
theorem risk_checkScore (hp : Law p) (hq : Law q) (Z : X → ℝ) (v : ℕ) {μ : ℝ}
    (hμ : 0 ≤ μ) :
    ((v : ℝ)*μ)^2 * (1 - accept (tensor (outer p q) v) (checkScore Z)) ≤
      136*v*noise p q Z + 4*(v : ℝ)^2*(signal p q Z - μ)^2 := by
  let f := fun y : X × X => Z y.1 - Z y.2
  have hw := Decision.law_outer hp hq
  have hx := tensor_law hw v
  have hb (x : Fin v → X × X) :
      ((v : ℝ)*μ)^2 * (1 - checkScore Z x) ≤
        4 * ((∑ j, f (x j)) - v*μ)^2 + 64 * (∑ j, (f (x j))^2) :=
    miss_cost (∑ j, f (x j)) (mul_nonneg (Nat.cast_nonneg v) hμ)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h := Decision.accept_mono hx hb
  rw [avg_scale, avg_sub, Decision.accept_const hx, avg_add, avg_scale, avg_scale] at h
  have ht := iid_square hw f v (-(v * μ))
  have hs : accept (outer p q) f = signal p q Z := pair_mean hp hq Z
  simp only [hs, ← sub_eq_add_neg] at ht
  rw [ht, iid_total hw (fun y => (f y)^2)] at h
  have h₂ : accept (outer p q) (fun y => (f y)^2) ≤ 2 * noise p q Z := pair_square hp hq Z
  have hv := Nat.cast_nonneg (α := ℝ) v
  linear_combination h + 68 * mul_le_mul_of_nonneg_left h₂ hv +
    4 * mul_nonneg hv (sq_nonneg (signal p q Z))

end Joint.Online

#print axioms Joint.Online.test_checkScore
#print axioms Joint.Online.null_checkScore
#print axioms Joint.Online.risk_checkScore
