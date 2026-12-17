module

public import Joint.RowMask

@[expose] public section

/-!
# Charge to the mask for a specified switch and destination

Sum first over the possible locations of the unique earlier hit.
The destination law can then pay for the switched row without any
factor involving the length of later private reports.
-/
noncomputable section
namespace Joint.Stage.Rows
open scoped Classical
variable {T : ℕ} {c b : ℝ} {J : Type}

theorem past_card (l : Fin T) : (past T l.val).card = l.val := by
  have aux (r : ℕ) (hr : r ≤ T) : (past T r).card = r := by
    induction r with
    | zero => simp
    | succ r ih =>
      let i : Fin T := ⟨r,hr⟩
      change (past T (i.val+1)).card = r+1
      rw [past_succ,Finset.card_insert_of_notMem (past_free _),ih (Nat.le_of_succ_le hr)]
  exact aux _ l.isLt.le

namespace Line
variable (D : Line T)

def packetCost (c b : ℝ) (y : J → ℝ) (ρ : Fin T → J → ℝ) (l : Fin T) (j : J) :=
  256*l.val*b^4*(ρ l j)^2*Real.exp (D.span l*y j)*c^4/(y j)^2

theorem switched_zero {l : Fin T} {x : Trace T} (y : J → ℝ) (ρ : Fin T → J → ℝ) (j : J)
    (hn : ¬D.pivot b l x) : D.switched c b y ρ l j x = 0 := by
  simp [switched,packets,hn]

theorem switched_off {l : Fin T} (y : J → ℝ) (ρ : Fin T → J → ℝ) (j : J)
    (hn : D.enabled l ≠ true) (x : Trace T) : D.switched c b y ρ l j x = 0 :=
  D.switched_zero y ρ j fun h => hn (D.pivot_hits h).1

namespace Small
variable {D} (h : D.Small c b)
include h

theorem factor_bound : ((1-missing b)*switchProb b)^2 ≤ 4*b^4 := by
  have hq := missing_range h.hb' h.hb.le
  have hp := switch_range h.hb' h.hb.le
  have hl : 0 ≤ (1-missing b)*switchProb b :=
    mul_nonneg (by linarith only [hq.2]) hp.1
  have h₁ : switchProb b ≤ 2*b^2 := by
    rw [switchProb,div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg (b^2)]
  have h₂ := mul_le_of_le_one_left hp.1 (sub_le_self _ hq.1)
  exact (pow_le_pow_left₀ hl (h₂.trans h₁) 2).trans_eq (by ring)

theorem packet_ratio {y : J → ℝ} (ρ : Fin T → J → ℝ) (l : Fin T) (j : J)
    (hy : 0 < y j) (x : Trace T) :
    (D.switched c b y ρ l j x)^2 / maskPath T (y j) x ≤
      (4*b^4*(ρ l j)^2) * ∑ r ∈ past T l.val,
        (∏ i, D.cover c b (y j) r l i (x i))^2/maskPath T (y j) x := by
  have hp := (mask_path_pos hy x).le
  have hn (r : Fin T) (_ : r ∈ past T l.val) :
      0 ≤ (∏ i, D.cover c b (y j) r l i (x i))^2/maskPath T (y j) x :=
    div_nonneg (sq_nonneg _) hp
  by_cases hm : D.pivot b l x
  · obtain ⟨r,hr,hh,he⟩ := unique_earlier (D.pivot_hits hm).2.1
    have h₁ := div_le_div_of_nonneg_right (h.changed_sq hy.le hm hh he) hp
    have h₂ := h₁.trans (Finset.single_le_sum hn hr)
    have h₃ := mul_le_mul
      (mul_le_mul_of_nonneg_right h.factor_bound (sq_nonneg (ρ l j))) h₂
      (div_nonneg (sq_nonneg _) hp) (by positivity)
    rw [switched,packets,ite_eq_left hm]
    exact le_trans (le_of_eq (by ring)) h₃
  · rw [D.switched_zero _ _ _ hm]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg hn)

theorem packet_charge {y : J → ℝ} (ρ : Fin T → J → ℝ) (l : Fin T) (j : J)
    (hy : 0 < y j) (hy' : y j ≤ 1) (hc : c ≤ chance (y j)) :
    Charge (D.switched c b y ρ l j) (maskPath T (y j)) (D.packetCost c b y ρ l j) := by
  refine (Charge.of_ratio (fun x => (mask_path_pos hy x).le)
    (fun x hx => ((mask_path_pos hy x).ne' hx).elim) (hasSum_fintype _)).mono ?_
  apply (Finset.sum_le_sum (fun x _ => h.packet_ratio ρ l j hy x)).trans
  rw [←Finset.mul_sum,Finset.sum_comm]
  have h₁ := Finset.sum_le_sum (s := past T l.val) fun r hr =>
    h.cover_total hy hy' hc (show r < l from mem_past.mp hr)
  rw [Finset.sum_const,past_card,nsmul_eq_mul] at h₁
  apply (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4*b^4*(ρ l j)^2)).trans_eq
  unfold packetCost
  ring

end Small
end Line
end Joint.Stage.Rows
#print axioms Joint.Stage.Rows.Line.Small.packet_charge

