module

public import Joint.RowColumn

@[expose] public section

/-!
# Aggregating charges in a row

At a trusted slot the masked second hit pays a multiple of the
stage's atomic price. Summation over the deterministic line uses
the disjoint groups of 64. Trailing private columns are harmless.
-/
noncomputable section
namespace Joint.Stage.Rows.Grid
open Draw Build
variable {s n N R M : ℕ} {ε b : ℝ} {S : Plan R M} {i : Fin R}

theorem Bill.paid_slot (h : Bill n N ε b (length S i)) (ν : Design s) (z : Fin 64) :
    N*(layout n N ν S).paid (baseRate N) b (odds N ν) (share N ν) (send N ν S) (slot S i z) ≤
      100000000000 * ν.price n ε (length S i) := by
  have hf := h.nonneg ν
  by_cases ha : (layout n N ν S).enabled (slot S i z) = true
  case neg =>
    rw [Line.paid,ite_eq_right ha,mul_zero]
    positivity
  obtain ⟨he,hE⟩ := enabled_slot ν ha
  obtain ⟨ht,hk⟩ := low_length h.pairs he
  have ha' := h.active ν ht hk hE
  let K := length S i
  let E := effect N ν K
  let l : ℝ := (slot S i z).val
  have hpos : 0 < E := h.positive.trans_le hE
  have hn := h.pairs.posn
  have hK : 0 < K := zero_lt_one.trans_le h.size
  have hl : 0 ≤ l := Nat.cast_nonneg _
  have hl' : l ≤ 128*K := by
    change ((slot S i z).val:ℝ) ≤ 128*length S i
    linarith only [(position_bounds S i z).1]
  have hc := h.pairs.rate.1
  apply (mul_le_mul_of_nonneg_left (total_paid ν h.pairs S i z b ha)
    (Nat.cast_nonneg N)).trans
  calc
    _ = 25600*l*b^4*((n:ℝ)^2*N^2*(baseRate N)^4)*K/((n:ℝ)^2*E) := by
        change N*(25600*l*N*b^4*(baseRate N)^4*K/E) = _
        field_simp
    _ ≤ 25600*(128*K)*(16*ε^4)*4*K/((n:ℝ)^2*E) := by
        have hb := h.powers.2
        have hn' := h.pairs.rate_sq
        gcongr
    _ = 40475033600/193 * (ε^4*(K/n)^2/E) := by ring
    _ ≤ 100000000000 * ν.price n ε (length S i) := by
        change ε^4*(K/n)^2/E ≤ _ at ha'
        linarith only [ha',hf]

def priceSum (S : Plan R M) (ν : Design s) (n : ℕ) (ε : ℝ) :=
  ∑ i, ν.price n ε (length S i)

theorem collect (S : Plan R M) (ν : Design s) (n N : ℕ) (ε C : ℝ)
    (f : Fin (Draw.size R M) → ℝ) (hzero : ∀ j, certified S j ≠ true → f j = 0)
    (h : ∀ i z, (N:ℝ)*f (slot S i z) ≤ C*ν.price n ε (length S i)) :
    (N:ℝ)*(∑ j, f j) ≤ 64*C*priceSum S ν n ε := by
  have he (j : Fin (Draw.size R M)) : (if certified S j then f j else 0) = f j := by
    split
    · rfl
    next hn => exact (hzero j hn).symm
  have hu := sum_auth S f
  simp_rw [he] at hu
  rw [hu,priceSum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun z _ => h i z).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num [mul_assoc]

structure Fees (S : Plan R M) (ν : Design s) (n N : ℕ) (ε b : ℝ) : Prop where
  direct : N * (∑ l, (layout n N ν S).cost (baseRate N) b l) ≤
    12800000000*priceSum S ν n ε
  survive : N * (∑ l, (layout n N ν S).survivalCost (baseRate N) b l) ≤
    32000000000000*priceSum S ν n ε
  masks : N * (∑ l, (layout n N ν S).paid (baseRate N) b
      (odds N ν) (share N ν) (send N ν S) l) ≤
    6400000000000*priceSum S ν n ε

theorem collect_fees (S : Plan R M) (ν : Design s) (h : Pairs n N) (he : 0 < ε)
    (he' : ε ≤ 1/4) (hb : 0 < b) (hb' : b ≤ 2*ε) :
    Fees S ν n N ε b := by
  have a (i : Fin R) : Bill n N ε b (length S i) :=
    ⟨h,he,he',hb,hb',(length_bounds S i).1⟩
  constructor
  · simpa only [show (64:ℝ)*200000000 = 12800000000 by norm_num] using
      collect S ν n N ε 200000000 _ (fun j hj => by simp [Line.cost,line,hj])
        (fun i => (a i).direct_slot ν)
  · simpa only [show (64:ℝ)*500000000000 = 32000000000000 by norm_num] using
      collect S ν n N ε 500000000000 _ (fun j hj => by simp [Line.survivalCost,line,hj])
        (fun i => (a i).survival_slot ν)
  · simpa only [show (64:ℝ)*100000000000 = 6400000000000 by norm_num] using
      collect S ν n N ε 100000000000 _ (fun j hj => by simp [Line.paid,Line.enabled,line,hj])
        (fun i => (a i).paid_slot ν)

end Joint.Stage.Rows.Grid
#print axioms Joint.Stage.Rows.Grid.collect_fees

