module

public import Joint.Impossibility
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
Exact floor stress test from inputs/TARGET.md. All exponents are real.
The inequalities are finite-sample bounds, with no asymptotic notation.
-/
noncomputable section
namespace Audit.Stress
open Joint Joint.Budget

def E (n : ℝ) := n ^ (-(1/5) : ℝ)
def H (n : ℝ) := n ^ (23/25 : ℝ)
def M (n : ℝ) := n ^ (11/10 : ℝ)
def T (n : ℝ) := n ^ (3/5 : ℝ)
def R (n : ℝ) := n ^ (-(1/25) : ℝ)
def S (n : ℝ) := n ^ (-(1/10) : ℝ)

def A (n : ℝ) := (E n)^4 * min
  (((⌊H n⌋₊:ℝ) + ⌊T n⌋₊)^3 / n^2) (((⌊H n⌋₊:ℝ) + ⌊T n⌋₊)^2 / n)
def B (n : ℝ) := (⌊T n⌋₊:ℝ) * min ((E n)^2)
  (min ((E n)^4 * (⌊M n⌋₊:ℝ)^2 / n^2) ((E n)^4 * (⌊M n⌋₊:ℝ) / n))
def F (n : ℝ) := score n ⌊H n⌋₊ ⌊M n⌋₊ ⌊T n⌋₊ (E n)

variable {n : ℝ}

private theorem cubic_id (hn : 0 < n) : E n ^ 4 * (H n ^ 3 / n^2) = R n := by
  unfold E H R
  rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_mul_natCast hn.le,
    ← Real.rpow_natCast n 2, ← Real.rpow_sub hn, ← Real.rpow_add hn]
  congr 1
  norm_num

private theorem linear_id (hn : 0 < n) : T n * (E n ^ 4 * M n / n) = S n := by
  unfold E T M S
  rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_add hn, ← mul_div_assoc,
    ← Real.rpow_add hn]
  conv_lhs => rhs; rw [← Real.rpow_one n]
  rw [← Real.rpow_sub hn]
  congr 1
  norm_num

private theorem half_floor {x : ℝ} (hx : 1 ≤ x) : x/2 ≤ (⌊x⌋₊:ℝ) := by
  have h1 : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff x).mpr hx
  linarith only [h1,Nat.lt_floor_add_one x]

theorem archive (hn : 1 ≤ n) : R n / 8 ≤ A n ∧ A n ≤ 8 * R n := by
  have hn0 := zero_lt_one.trans_le hn
  have hH : 1 ≤ H n := Real.one_le_rpow hn (by norm_num)
  have hT : 1 ≤ T n := Real.one_le_rpow hn (by norm_num)
  have h0 : 0 < H n := zero_lt_one.trans_le hH
  have hT' : T n ≤ H n := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have hH' : H n ≤ n := (Real.rpow_le_rpow_of_exponent_le hn
      (by norm_num : (23/25:ℝ) ≤ 1)).trans_eq (Real.rpow_one n)
  let r := (⌊H n⌋₊:ℝ) + ⌊T n⌋₊
  have hr : H n / 2 ≤ r := (half_floor hH).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hur : r ≤ 2*H n := by
    unfold r
    linarith only [Nat.floor_le h0.le,Nat.floor_le (zero_lt_one.trans_le hT).le,hT']
  have hr0 : 0 ≤ r := (by positivity : (0:ℝ) ≤ H n / 2).trans hr
  have hb : (H n / 2)^3 / n^2 ≤ (H n / 2)^2 / n := by
    rw [div_le_div_iff₀ (by positivity) hn0]
    have ht := mul_le_mul_of_nonneg_left (show H n / 2 ≤ n by linarith only [hH',hn0])
      (show 0 ≤ (H n / 2)^2 * n by positivity)
    convert ht using 1 <;> ring
  change R n / 8 ≤ E n ^ 4 * min (r^3/n^2) (r^2/n) ∧
    E n ^ 4 * min (r^3/n^2) (r^2/n) ≤ 8 * R n
  constructor
  · calc
      _ = E n ^ 4 * ((H n / 2)^3/n^2) := by rw [← cubic_id hn0]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply le_min (by gcongr)
        exact hb.trans (by gcongr)
  · calc
      _ ≤ E n ^ 4 * (r^3/n^2) := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ ≤ E n ^ 4 * ((2*H n)^3/n^2) := by gcongr
      _ = _ := by rw [← cubic_id hn0]; ring

theorem history {n : ℕ} (hn : 1 ≤ (n:ℝ)) :
    S n / 4 ≤ B n ∧ B n ≤ S n := by
  have hn0 := zero_lt_one.trans_le hn
  have hM : 1 ≤ M n := Real.one_le_rpow hn (by norm_num)
  have hT : 1 ≤ T n := Real.one_le_rpow hn (by norm_num)
  have hm : (n:ℝ) ≤ M n :=
    (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
  have hM' : n ≤ ⌊M n⌋₊ := Nat.le_floor hm
  have hM'' : (n:ℝ) ≤ (⌊M n⌋₊:ℝ) := by exact_mod_cast hM'
  have hu := Nat.floor_le (zero_lt_one.trans_le hM).le
  have ht := Nat.floor_le (zero_lt_one.trans_le hT).le
  have hcap : E n ^ 2 * M n ≤ n := by
    unfold E M
    rw [← Real.rpow_mul_natCast hn0.le, ← Real.rpow_add hn0]
    exact (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : _ ≤ (1:ℝ))).trans_eq
      (Real.rpow_one n)
  have hl : E n ^ 4 * (⌊M n⌋₊:ℝ) / n ≤ E n ^ 2 := by
    rw [div_le_iff₀ hn0]
    calc
      _ ≤ E n ^ 4 * M n := by gcongr
      _ = E n ^ 2 * (E n ^ 2 * M n) := by ring
      _ ≤ E n ^ 2 * n := by gcongr
  have hq : E n ^ 4 * (⌊M n⌋₊:ℝ) / n ≤ E n ^ 4 * (⌊M n⌋₊:ℝ)^2 / (n:ℝ)^2 := by
    rw [div_le_div_iff₀ hn0 (by positivity)]
    convert mul_le_mul_of_nonneg_left hM''
      (show 0 ≤ E n ^ 4 * (⌊M n⌋₊:ℝ) * n by positivity) using 1 <;> ring
  rw [B,min_eq_right hq,min_eq_right hl,← linear_id hn0]
  constructor
  · calc
      _ = (T n / 2) * (E n ^ 4 * (M n / 2) / n) := by ring
      _ ≤ _ := by
        have hb := half_floor hM
        have hd := half_floor hT
        have h0 := zero_lt_one.trans_le hM
        have h1 := zero_lt_one.trans_le hT
        gcongr
  · gcongr

theorem envelope {n : ℕ} (hn : 1 ≤ n) : R n / 8 ≤ F n ∧ F n ≤ 8 * R n := by
  have hN : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hSR : S n ≤ R n := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hR : 0 ≤ R n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact ⟨(archive hN).1.trans (le_max_left _ _),max_le (archive hN).2
    ((history hN).2.trans (hSR.trans (by linarith only [hR])))⟩

theorem cutoff {n : ℕ} (hn : 10^375 ≤ n) :
    ¬ Joint.Model.Feasible n ⌊H n⌋₊ ⌊M n⌋₊ ⌊T n⌋₊ (E n) := by
  have h10 : (10:ℕ)^4 ≤ 10^375 :=
    pow_le_pow_right₀ (by norm_num : (1:ℕ) ≤ 10) (by norm_num : (4:ℕ) ≤ 375)
  have hn2 : 2 ≤ n := (by norm_num : 2 ≤ (10:ℕ)^4).trans (h10.trans hn)
  have hN : (10:ℝ)^375 ≤ n := by exact_mod_cast hn
  have hN0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he : 0 < E n := Real.rpow_pos_of_pos hN0 _
  have he' : E n ≤ 1/4 := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (5:ℕ) ≠ 0) (by norm_num)
    unfold E
    rw [← Real.rpow_mul_natCast hN0.le, show (-(1/5):ℝ) * ((5:ℕ):ℝ) = -1 by norm_num,
      Real.rpow_neg_one, one_div_pow, one_div, inv_le_inv₀ hN0 (by norm_num)]
    exact (by norm_num : (4:ℝ)^5 ≤ 10^4).trans
      ((by exact_mod_cast h10 : (10:ℝ)^4 ≤ 10^375).trans hN)
  have hr : R n ≤ 1 / 10^15 := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (25:ℕ) ≠ 0) (by norm_num)
    unfold R
    rw [← Real.rpow_mul_natCast hN0.le, show (-(1/25):ℝ) * ((25:ℕ):ℝ) = -1 by norm_num,
      Real.rpow_neg_one, one_div_pow, one_div, inv_le_inv₀ hN0 (by norm_num), ← pow_mul]
    exact hN
  apply joint_lower hn2 he he'
  exact (envelope (by omega : 1 ≤ n)).2.trans
    ((mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 8)).trans (by norm_num))

end Audit.Stress
#print axioms Audit.Stress.archive
#print axioms Audit.Stress.history
#print axioms Audit.Stress.envelope
#print axioms Audit.Stress.cutoff
