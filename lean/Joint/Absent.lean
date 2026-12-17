module

public import Joint.Risk
public import Joint.Protocol

@[expose] public section

/-!
# An occupancy filter on an independent training slice

The event of absence is the complement of the square of the last sign.
The joint probability for two letters has the exact product-over-time
formula, including simultaneous zero probabilities.
-/

noncomputable section
namespace Joint.Online.Training
open scoped Classical

variable {X : Type} {i j : X} {k : ℕ} {p q : X → ℝ}

def absent (i : X) (x : Draws X k) := 1 - last i x ^ 2
def keep (i : X) (z : Obs X) : ℝ := if z.1 = i then 0 else 1

theorem absent_cons (i : X) (z : Obs X) (x : Draws X k) :
    absent i (Fin.cons z x) = keep i z * absent i x := by
  simp only [absent,last, Fin.cons_zero, Fin.tail_cons,keep]
  by_cases h : z.1 = i
  · simp only [ite_eq_left h,tag]
    split <;> ring
  · simp [h]

theorem absent_sq (i : X) (x : Draws X k) : absent i x ^ 2 = absent i x := by
  induction k with
  | zero => simp [absent,last]
  | succ k ih =>
    rw [← Fin.cons_self_tail x,absent_cons,mul_pow,ih,keep]
    split <;> ring

theorem absent_nonneg (i : X) (x : Draws X k) : 0 ≤ absent i x :=
  (sq_nonneg _).trans_eq (absent_sq i x)

variable [Fintype X]

theorem mean_keep (hp : Law p) (hq : Law q) (i : X) :
    accept (signed p q) (keep i) = 1-hit p q i := by
  have h : keep i = fun z => 1 - if z.1 = i then 1 else 0 := by
    funext z
    unfold keep
    split <;> norm_num
  rw [h,mean_sub,Decision.accept_const (signed_law hp hq)]
  simp only [accept,tsum_fintype,Fintype.sum_prod_type,Fintype.sum_bool,
    Finset.sum_add_distrib,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,signed,Bool.false_eq_true,ite_false,hit]
  ring

theorem mean_keep_pair (hp : Law p) (hq : Law q) (hij : i ≠ j) :
    accept (signed p q) (fun z => keep i z*keep j z) = 1-hit p q i-hit p q j := by
  have he : (fun z => keep i z*keep j z) = fun z => keep i z + keep j z - 1 := by
    funext z
    unfold keep
    by_cases hz : z.1 = i
    · simp [hz,hij]
    · simp [hz]
  rw [he,mean_sub,mean_add,mean_keep hp hq,mean_keep hp hq,Decision.accept_const (signed_law hp hq)]
  ring

theorem mean_absent (hp : Law p) (hq : Law q) (i : X) (k : ℕ) :
    accept (row p q k) (absent i) = (1-hit p q i)^k := by
  induction k with
  | zero => simp [absent,last,accept,row,tensor]
  | succ k ih =>
    rw [step]
    simp only [absent_cons,mean_mul',mean_keep hp hq,mean_mul,ih,pow_succ']
    
theorem mean_absent_pair (hp : Law p) (hq : Law q) (hij : i ≠ j) (k : ℕ) :
    accept (row p q k) (fun x => absent i x * absent j x) =
      (1-hit p q i-hit p q j)^k := by
  induction k with
  | zero => simp [absent,last,accept,row,tensor]
  | succ k ih =>
    rw [step]
    have he (z : Obs X) (x : Draws X k) :
        keep i z * absent i x * (keep j z * absent j x) =
        keep i z * keep j z * (absent i x * absent j x) := mul_mul_mul_comm _ _ _ _
    simp only [absent_cons,he,mean_mul',mean_keep_pair hp hq hij,
      mean_mul,ih,pow_succ']

theorem pair_absent (hp : Law p) (hq : Law q) (hij : i ≠ j) (k : ℕ) :
    accept (row p q k) (fun x => absent i x * absent j x) ≤
      accept (row p q k) (absent i)*accept (row p q k) (absent j) := by
  rw [mean_absent_pair hp hq hij,mean_absent hp hq,mean_absent hp hq,← mul_pow]
  exact pow_le_pow_left₀ (by linarith only [hit_pair_le hp hq hij])
    (by linarith only [mul_nonneg (hit_nonneg hp hq i) (hit_nonneg hp hq j)]) _

theorem mean_last_square (hp : Law p) (hq : Law q) (i : X) (k : ℕ) :
    accept (row p q k) (fun x => last i x ^ 2) = 1-(1-hit p q i)^k := by
  have h := mean_absent hp hq i k
  unfold absent at h
  rw [mean_sub,Decision.accept_const (row_law hp hq _)] at h
  linarith only [h]

end Joint.Online.Training
#print axioms Joint.Online.Training.pair_absent
#print axioms Joint.Online.Training.mean_last_square
