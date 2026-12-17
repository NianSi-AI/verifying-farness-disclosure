module

public import Joint.Absent

@[expose] public section

/-!
# Last sign on one slice, absence on another
The evaluation test is unchanged. Here we compute the exact signal,
diagonal costs and off-diagonal signs before any profile restrictions.
-/

noncomputable section
namespace Joint.Online.Training
open scoped Classical
variable {X : Type} {k l : ℕ} {i j : X} {p q : X → ℝ}

def filtered (k l : ℕ) (x : Draws X (k+l)) (i : X) :=
  let z := (Fin.appendEquiv k l).symm x
  last i z.1 * absent i z.2

theorem filtered_append (u : Draws X k) (v : Draws X l) (i : X) :
    filtered k l (Fin.appendEquiv k l (u,v)) i = last i u * absent i v := by
  simp [filtered]

variable [Fintype X]

theorem on_slices (p q : X → ℝ) {h : Draws X (k+l) → ℝ}
    {f : Draws X k → ℝ} {g : Draws X l → ℝ}
    (he : ∀ u v, h (Fin.appendEquiv k l (u,v)) = f u * g v) :
    accept (row p q (k+l)) h = accept (row p q k) f * accept (row p q l) g := by
  have hw (u : Draws X k) (v : Draws X l) :
      row p q (k+l) (Fin.appendEquiv k l (u,v)) = row p q k u * row p q l v := by
    unfold row tensor
    rw [Fin.prod_univ_add]
    simp only [Fin.appendEquiv_apply,Fin.append_left,Fin.append_right]
  simp only [accept,tsum_fintype]
  rw [← (Fin.appendEquiv k l).sum_comp,Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [hw,he,mul_mul_mul_comm]

theorem filtered_mean (p q : X → ℝ) (k l : ℕ) (i : X) :
    accept (row p q (k+l)) (fun x => filtered k l x i) =
      accept (row p q k) (last i) * accept (row p q l) (absent i) :=
  on_slices p q (fun u v => filtered_append u v i)

theorem filtered_square (hp : Law p) (hq : Law q) (k l : ℕ) (i : X) :
    accept (row p q (k+l)) (fun x => filtered k l x i ^ 2) =
      (1-(1-hit p q i)^k)*(1-hit p q i)^l := by
  rw [← mean_last_square hp hq i k,← mean_absent hp hq i l]
  exact on_slices _ _ (fun u v => by rw [filtered_append,mul_pow,absent_sq])

theorem filtered_joint (p q : X → ℝ) (k l : ℕ) (i j : X) :
    accept (row p q (k+l)) (fun x => filtered k l x i * filtered k l x j) =
      accept (row p q k) (fun u => last i u * last j u) *
      accept (row p q l) (fun v => absent i v * absent j v) :=
  on_slices _ _ fun u v => by rw [filtered_append,filtered_append,mul_mul_mul_comm]

theorem weighted_mean_nonneg (hp : Law p) (hq : Law q) (i : X) (k : ℕ) :
    0 ≤ (p i-q i) * accept (row p q k) (last i) := by
  rw [mean_last hp hq,drift,← mul_assoc,mul_div_assoc',← sq]
  exact mul_nonneg (by positivity) (geom_nonneg (hit_le hp hq _) k)

theorem filtered_off (hp : Law p) (hq : Law q) (hij : i ≠ j) (k l : ℕ) :
    cov (row p q (k+l)) (fun x => (p i-q i)*filtered k l x i)
      (fun x => (p j-q j)*filtered k l x j) ≤ 0 := by
  have h₁ := cov_last_nonpos hp hq hij k
  have h₂ := mul_nonneg (weighted_mean_nonneg hp hq i k) (weighted_mean_nonneg hp hq j k)
  have h₃ : 0 ≤ accept (row p q l) (fun v => absent i v * absent j v) :=
    tsum_nonneg fun x => mul_nonneg ((row_law hp hq l).1 x)
      (mul_nonneg (absent_nonneg i x) (absent_nonneg j x))
  have h₄ := mul_nonpos_of_nonpos_of_nonneg h₁ h₃
  have h₅ := mul_le_mul_of_nonneg_left (pair_absent hp hq hij l) h₂
  rw [cov_mul,cov,filtered_mean,filtered_mean,filtered_joint]
  unfold cov at h₄
  linarith only [h₄,h₅]

def pick (k l : ℕ) (u : ℝ) := (1-(1-u)^k)*(1-u)^l
def gain (k l : ℕ) (u : ℝ) := geom u k * (1-u)^l / 2

theorem filtered_signal (hp : Law p) (hq : Law q) (k l : ℕ) :
    accept (row p q (k+l)) (fun x => signal p q (filtered k l x)) =
      ∑ i, (p i-q i)^2 * gain k l (hit p q i) := by
  unfold signal
  rw [mean_sum (f := fun i x => (p i-q i)*filtered k l x i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [mean_mul,filtered_mean,mean_last hp hq,mean_absent hp hq]
  unfold gain drift
  ring

theorem filtered_noise (hp : Law p) (hq : Law q) (k l : ℕ) :
    accept (row p q (k+l)) (fun x => noise p q (filtered k l x)) =
      ∑ i, (p i+q i) * pick k l (hit p q i) := by
  unfold noise
  rw [mean_sum (f := fun i x => (p i+q i)*filtered k l x i ^ 2)]
  exact Finset.sum_congr rfl fun _ _ => by rw [mean_mul,filtered_square hp hq]; rfl

theorem filtered_variance (hp : Law p) (hq : Law q) (k l : ℕ) :
    variance (row p q (k+l)) (fun x => signal p q (filtered k l x)) ≤
      ∑ i, (p i-q i)^2 * pick k l (hit p q i) := by
  refine (variance_sum_le (row_law hp hq _)
    (fun i x => (p i - q i)*filtered k l x i)
    (fun _ _ hij => filtered_off hp hq hij k l)).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [cov_mul,cov,← sq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (sub_le_self _ (mul_self_nonneg _)).trans_eq ?_
  simp_rw [← sq]
  exact filtered_square hp hq k l i

end Joint.Online.Training
#print axioms Joint.Online.Training.filtered_signal
#print axioms Joint.Online.Training.filtered_noise
#print axioms Joint.Online.Training.filtered_variance

