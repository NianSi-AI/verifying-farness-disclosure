module

public import Joint.Opportunity
public import Joint.FilterLight

@[expose] public section

/-!
# Loss at a deterministic evaluation

An elementary square identity replaces all upper-tail estimates on
the noise. The small fractional loss in the target is affordable at
deterministic times, even with arbitrarily many distinct trainings.
-/

noncomputable section
namespace Joint.Stage
open Online

theorem det_shortfall {U L M W t : ℝ} (hU : 0 ≤ U) (hW : U ≤ 2*W)
    (hM : 0 < M) (ht : 0 ≤ t) (hc : 4*t ≤ M) :
    M^2 * max (t - oracle L U) 0 ≤ t * (L-M)^2 + 4*t^2 * W := by
  have h : legal (2*t/M) :=
    ⟨le_trans (b := 0) (by norm_num) (by positivity), (div_le_iff₀ hM).mpr (by linarith only [hc])⟩
  have h1 : M^2 * gain L U (2*t/M) ≤ M^2 * oracle L U :=
    mul_le_mul_of_nonneg_left (oracle_max _ hU h) (sq_nonneg _)
  have he : M^2 * gain L U (2*t/M) = 2*M*t*L - 2*t^2*U := by
    unfold gain
    field_simp
  rw [he] at h1
  rcases le_total (t-oracle L U) 0 with h0|h0
  · rw [max_eq_right h0, mul_zero]
    exact add_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith only [hU,hW]))
  rw [max_eq_left h0]
  linarith only [h1, mul_le_mul_of_nonneg_left hW (sq_nonneg t),mul_nonneg ht (sq_nonneg L)]

variable {X Ω : Type} [Fintype X] [Fintype Ω]
  {p q : X → ℝ} {w : Ω → ℝ} {t : ℝ} {k : ℕ}

def meanGap (p q : X → ℝ) (w : Ω → ℝ) (f : Ω → X → ℝ) :=
  accept w (fun x => signal p q (f x))

structure Cert (p q : X → ℝ) (w : Ω → ℝ) (f : Ω → X → ℝ)
    (k : ℕ) (t : ℝ) : Prop where
  pos : 0 < meanGap p q w f
  fit : 4*t ≤ meanGap p q w f
  noise_le : 4000*t * accept w (fun x => noise p q (f x)) ≤ (meanGap p q w f)^2
  var_le : k*t * variance w (fun x => signal p q (f x)) ≤ (meanGap p q w f)^2

theorem Cert.price (hp : Law p) (hq : Law q) (hw : Law w) (hk : 0 < k)
    {f : Ω → X → ℝ} (ht : 0 ≤ t) (h : Cert p q w f k t) :
    accept w (fun x => Arm.miss p q t (f x)) ≤ 1/(k:ℝ) + t/1000 := by
  let M := meanGap p q w f
  have hpoint (x : Ω) :
      M^2 * Arm.miss p q t (f x) ≤
        t * (signal p q (f x)-M)^2 + (4*t^2) * noise p q (f x) := by
    unfold Arm.miss Arm.diff
    rw [pair_mean hp hq]
    exact det_shortfall (raw_nonneg (Decision.law_outer hp hq) _) (pair_square hp hq _)
      h.pos ht h.fit
  have hm := Decision.accept_mono hw hpoint
  rw [avg_scale,avg_add,avg_scale,avg_scale] at hm
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h.pos)
  rw [mul_add]
  refine hm.trans (add_le_add ?_ ?_)
  · rw [←mul_div_assoc,mul_one,le_div_iff₀ (by exact_mod_cast hk : 0 < (k:ℝ))]
    change t * variance w (fun x => signal p q (f x)) * k ≤ _
    linarith only [h.var_le]
  · linarith only [mul_le_mul_of_nonneg_left h.noise_le ht]

omit [Fintype X] in
theorem zero_price (hp : Law p) (hq : Law q) (Z : X → ℝ) :
    Arm.miss p q 0 Z = 0 := by
  unfold Arm.miss
  exact max_eq_right (sub_nonpos.mpr (oracle_pos _ (raw_nonneg (Decision.law_outer hp hq) _)))

theorem prepared_loss (hp : Law p) (hq : Law q) (hw : Law w) (hk : 0 < k)
    {f : Ω → X → ℝ} (hf : ∀ x i, |f x i| ≤ 1) (ht : 0 ≤ t)
    (h : t = 0 ∨ Cert p q w f k t) :
    accept w (fun x => accept (tensor (outer p q) k)
      (fun y => Arm.loss p q t (Arm.learn (hf x) y))) ≤ 10/(k:ℝ) + t/1000 := by
  have hmis : accept w (fun x => Arm.miss p q t (f x)) ≤ 1/(k:ℝ) + t/1000 := by
    rcases h with hz|hc
    · simp_rw [hz,zero_price hp hq,Decision.accept_const hw]
      positivity
    · exact hc.price hp hq hw hk ht
  refine (Decision.accept_mono hw fun x => Arm.after_fit hp hq hk (hf x) t).trans ?_
  rw [avg_add,Decision.accept_const hw]
  refine (add_le_add hmis le_rfl).trans_eq ?_
  ring

end Joint.Stage
#print axioms Joint.Stage.prepared_loss
