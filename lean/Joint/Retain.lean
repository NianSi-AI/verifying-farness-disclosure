module

public import Joint.Preparation

@[expose] public section

/-!
# Prices are monotone and the final half retains half of the sum
-/

noncomputable section
namespace Joint.Stage
open Online

variable {s n R : ℕ} {ε : ℝ}

theorem Design.mono (ν : Design s) (hn : 0 < (n:ℝ)) (ε : ℝ)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    ν.price n ε x ≤ ν.price n ε y := by
  have hy := hx.trans_le hxy
  have hD : x * ν.denom n y ≤ y * ν.denom n x := by
    unfold Design.denom
    rw [mul_add,mul_add,show x*(y/n) = y*(x/n) by ring]
    apply add_le_add le_rfl
    rw [Design.response,Design.response,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases (ν.nonneg i).eq_or_lt with hw|hw
    · simp [← hw]
    · have hu := ν.positive i hw
      have he : Real.exp (-(y*ν.u i)) ≤ Real.exp (-(x*ν.u i)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hxy hu.le))
      unfold phi
      linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ x*y*ν.w i*ν.u i by positivity)]
  have h₁ := (div_pos hx hn).trans_le (ν.floor_le n hx.le)
  have h₂ := (div_pos hy hn).trans_le (ν.floor_le n hy.le)
  refine min_le_min le_rfl ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
  have h₃ := mul_le_mul hxy hD (mul_pos hx h₂).le hy.le
  linarith only [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ ε^4*(n:ℝ)^2 by positivity)]

def tail (a : Fin R → ℝ) (j : Fin R) :=
  if R/2 ≤ j.val then a j else 0

theorem keep_half {a : Fin R → ℝ} (hR : 0 < R) (ha : ∀ j, 0 ≤ a j)
    (hm : Monotone a) :
    ∑ j, a j ≤ 2 * ∑ j, tail a j := by
  let : NeZero R := ⟨hR.ne'⟩
  let u : Fin R := ⟨R/2,by omega⟩
  let e : Equiv.Perm (Fin R) := Equiv.addRight u
  have h (i : Fin R) : a i ≤ tail a i + tail a (e i) := by
    by_cases hi : R/2 ≤ i.val
    · rw [tail,ite_eq_left hi]
      apply le_add_of_nonneg_right
      unfold tail
      split
      · exact ha _
      · exact le_rfl
    have he : (e i).val = i.val + R/2 := by
      change (i+u).val = _
      rw [Fin.val_add,Nat.mod_eq_of_lt (show i.val + u.val < R by unfold u; simp; omega)]
    rw [tail,ite_eq_right hi,zero_add,tail,ite_eq_left (show R/2 ≤ (e i).val by omega)]
    exact hm (show i.val ≤ (e i).val by omega)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => h j
  rw [Finset.sum_add_distrib,Equiv.sum_comp e (tail a)] at hs
  linarith only [hs]

def lengthAt (H : Fin R → ℕ) (j : Fin R) := max R (H j)

def AboveCutoff (s n : ℕ) (ε : ℝ) (H : Fin R → ℕ) (C : ℝ) :=
  ∀ ν : Design s, C ≤ ∑ i, ν.price n ε (lengthAt H i)

def targetAt (ν : Design s) (n : ℕ) (ε : ℝ) (H : Fin R → ℕ) :=
  tail (fun j => ν.charge n ε (lengthAt H j))

theorem retained_price {H : Fin R → ℕ} (hH : Monotone H)
    (hn : 0 < (n:ℝ)) (hR : 0 < R) (ν : Design s)
    (hc : AboveCutoff s n ε H (5*10^15)) :
    12500 ≤ ∑ j, targetAt ν n ε H j := by
  let a := fun j => ν.charge n ε (lengthAt H j)
  have hp (i : Fin R) : 0 < (lengthAt H i:ℝ) := by
    exact_mod_cast hR.trans_le (le_max_left R (H i))
  have ht (i : Fin R) : 0 ≤ a i :=
    div_nonneg (div_nonneg (ν.price_bounds hn ε (hp i)).1 (by norm_num)) (by norm_num)
  have hm : Monotone a := by
    intro i j h
    have hx : (lengthAt H i:ℝ) ≤ lengthAt H j :=
      by exact_mod_cast max_le_max le_rfl (hH h)
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (ν.mono hn ε (hp i) hx) (by norm_num)) (by norm_num)
  have hs := keep_half hR ht hm
  have hv : ∑ j, a j = (1/(2*10^11)) * ∑ j, ν.price n ε (lengthAt H j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by unfold a Design.charge rate; ring
  change 12500 ≤ ∑ j, tail a j
  linarith only [hc ν,hv,hs]

end Joint.Stage
#print axioms Joint.Stage.retained_price
