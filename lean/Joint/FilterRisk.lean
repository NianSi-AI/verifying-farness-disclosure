module

public import Joint.FilterScalar

@[expose] public section

/-!
# A missed filtered check forces an expensive letter

We never divide by a random trained alignment. The signal in the
contrapositive guarantee is its deterministic population mean.
-/
noncomputable section
namespace Joint.Online.Training

variable {X : Type} [Fintype X] {p q : X → ℝ} {K : ℝ} {k l v : ℕ}

def power (p q : X → ℝ) {u : ℕ} (v : ℕ) (f : Draws X u → X → ℝ) :=
  accept (row p q u) (fun x => accept (tensor (outer p q) v) (checkScore (f x)))

theorem noise_window (hp : Law p) (hq : Law q) (hK : K = (k:ℝ)+l)
    (hl : (k:ℝ) ≤ l) :
    accept (row p q (k+l)) (fun x => noise p q (filtered k l x)) ≤ nuisance p q K := by
  rw [filtered_noise hp hq]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (pick_window hK hl (add_nonneg (hp.1 i) (hq.1 i)) (hit_le hp hq i)).1
    (add_nonneg (hp.1 i) (hq.1 i))

theorem var_window (hp : Law p) (hq : Law q) (hK : K = (k:ℝ)+l)
    (hl : (k:ℝ) ≤ l) :
    K * variance (row p q (k+l)) (fun x => signal p q (filtered k l x))
      ≤ nuisance p q K := by
  have hK' : 0 ≤ K := by rw [hK]; positivity
  apply le_trans (mul_le_mul_of_nonneg_left (filtered_variance hp hq k l) hK')
  rw [Finset.mul_sum,nuisance]
  apply Finset.sum_le_sum
  intro i _
  have hr := add_nonneg (hp.1 i) (hq.1 i)
  have hs : (p i-q i)^2 ≤ (p i+q i)^2 := by
    linarith only [mul_nonneg (hp.1 i) (hq.1 i)]
  have hc := pick_nonneg (hit_nonneg hp hq i) (hit_le hp hq i) k l
  calc
    _ ≤ K * ((p i+q i)^2 * pick k l (hit p q i)) := by gcongr
    _ = (p i+q i) * (K * (p i+q i) * pick k l (hit p q i)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pick_window hK hl hr (hit_le hp hq i)).2 hr

theorem alignment_nonneg (hp : Law p) (hq : Law q) (k l : ℕ) :
    0 ≤ alignment p q k l :=
  Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (gain_nonneg (hit_le hp hq i) _ _)

theorem avg_risk {u : ℕ} (hp : Law p) (hq : Law q)
    (f : Draws X u → X → ℝ) (v : ℕ)
    {μ : ℝ} (hμ : 0 ≤ μ) (hm : μ = accept (row p q u) (fun x => signal p q (f x))) :
    ((v:ℝ)*μ)^2 * (1 - power p q v f) ≤
      136*v*accept (row p q u) (fun x => noise p q (f x)) +
      4*(v:ℝ)^2*variance (row p q u) (fun x => signal p q (f x)) := by
  have hw := row_law hp hq u
  have h := Decision.accept_mono hw (fun x => risk_checkScore hp hq (f x) v hμ)
  rw [mean_mul, mean_sub, Decision.accept_const hw, mean_add, mean_mul, mean_mul,hm] at h
  rw [hm]
  exact h

theorem miss_cost_window (hp : Law p) (hq : Law q) (hK : K = (k:ℝ)+l)
    (hl : (k:ℝ) ≤ l) (hv : 0 < (v:ℝ)) (hvK : (v:ℝ) ≤ 3*K)
    (hm : power p q v (filtered k l) < 2/3) (hμ : 0 < alignment p q k l) :
    (v:ℝ) * (alignment p q k l)^2 < 500 * nuisance p q K := by
  have h := avg_risk hp hq (filtered k l) v hμ.le (filtered_signal hp hq k l).symm
  have hu := var_window hp hq hK hl
  have ht : 0 ≤ variance (row p q (k+l)) (fun x => signal p q (filtered k l x)) :=
    tsum_nonneg fun x => mul_nonneg ((row_law hp hq _).1 x) (sq_nonneg _)
  have h₁ := mul_le_mul_of_nonneg_left (noise_window hp hq hK hl) (show 0 ≤ 136*(v:ℝ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hvK ht).trans
    (show 3*K*variance (row p q (k+l)) (fun x => signal p q (filtered k l x)) ≤
      3*nuisance p q K by linarith only [hu])) (show 0 ≤ 4*(v:ℝ) by positivity)
  have h₃ := mul_lt_mul_of_pos_left hm (show 0 < ((v:ℝ)*alignment p q k l)^2 by positivity)
  apply lt_of_mul_lt_mul_left _ hv.le
  linarith only [h,h₁,h₂,h₃,sq_pos_of_pos (mul_pos hv hμ)]

theorem expensive (hp : Law p) (hq : Law q) (hK : K = (k:ℝ)+l)
    (hl : (k:ℝ) ≤ l) (hv : 0 < (v:ℝ)) (hvK : (v:ℝ) ≤ 3*K)
    (hm : power p q v (filtered k l) < 2/3) (hμ : 0 < alignment p q k l) :
    ∃ i, (v:ℝ) * (alignment p q k l)^2 < 1000 * window K (p i+q i) := by
  by_contra! h
  have hx := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (add_nonneg (hp.1 i) (hq.1 i)))
  have hleft (i : X) : (p i+q i)*(1000*window K (p i+q i)) =
      1000*((p i+q i)*window K (p i+q i)) := by ring
  simp_rw [hleft] at hx
  rw [← Finset.mul_sum,← Finset.sum_mul,Finset.sum_add_distrib,Decision.mass hp,Decision.mass hq] at hx
  have ht := miss_cost_window hp hq hK hl hv hvK hm hμ
  unfold nuisance at ht
  linarith only [ht,hx]

end Joint.Online.Training
#print axioms Joint.Online.Training.expensive

