module

public import Joint.SwitchLocal

@[expose] public section

/-!
# Local cost of the residual and the changed history
Only the event of two trusted hits with at least one blind hit needs
the second comparison. Earlier and later counts go through the light law.
-/
noncomputable section
namespace Joint.Switch
open Tilt

variable {b x A Z : ℝ} {u v : Counts}

def exc (u v : Counts) := size u + size v = 2 ∧ size v ≠ 0

instance (u v : Counts) : Decidable (exc u v) := by unfold exc; infer_instance

def rest (x b : ℝ) (u v : Counts) : ℝ :=
  if exc u v then 0 else residual x b u v

def edge (x b : ℝ) (u v : Counts) : ℝ :=
  if exc u v then residual x b u v else 0

def change (x b : ℝ) (u v : Counts) :=
  redirect (b^2) u * infl x (b^2) (size u + size v)

theorem decay {m : ℕ} (hm : 3 ≤ m) (hx : 0 ≤ x) (hx' : x ≤ 1/8) :
    (8*x)^m ≤ 512*x^3 := by
  rw [← Nat.add_sub_of_le hm, pow_add]
  calc
    _ ≤ (8*x)^3 := mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by positivity) (by linarith))
    _ = _ := by ring

theorem rest_small (hx : 0 ≤ x) (hx' : x ≤ 1/8) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (u v : Counts) :
    (2*x)^(size u+size v) * rest x b u v ^ 2 ≤ 20000 * b^4 * x^3 := by
  have hx1 : x ≤ 1 := by linarith
  by_cases he : exc u v
  · rw [rest,ite_eq_left he,zero_pow (by norm_num : 2 ≠ 0),mul_zero]
    positivity
  rw [rest,ite_eq_right he]
  have hpow {a c : ℝ} (h : |a| ≤ c) : a^2 ≤ c^2 := (sq_le_sq.mpr (h.trans (le_abs_self _)))
  have hc := show 0 ≤ b^4 * x^3 by positivity
  rcases (show size u+size v = 0 ∨ size u+size v = 1 ∨ size u+size v = 2 ∨
      3 ≤ size u+size v by omega) with h|h|h|h
  · rw [h,pow_zero,one_mul]
    calc
      _ ≤ (b^2*x^2)^2 := hpow (residual_zero h hx hx1 hb hb')
      _ = b^4*x^3*x := by ring
      _ ≤ b^4*x^3 := mul_le_of_le_one_right hc hx1
      _ ≤ _ := by linarith only [hc]
  · rw [h,pow_one]
    apply le_trans (mul_le_mul_of_nonneg_left (hpow (residual_one h hx b)) (by positivity))
    linarith only [hc]
  · have hv : size v = 0 := by unfold exc at he; omega
    rw [h]
    apply le_trans (mul_le_mul_of_nonneg_left (hpow (residual_public h hv hx hb hb'))
      (by positivity))
    linarith only [hc,mul_le_of_le_one_right hc hx1]
  · let m := size u+size v
    calc
      _ ≤ (2*x)^m*(6*2^m*b^2)^2 :=
        mul_le_mul_of_nonneg_left (hpow (residual_large hx hx1 hb hb' u v)) (by positivity)
      _ = 36*b^4*(8*x)^m := by rw [mul_pow, mul_pow (8:ℝ), show (8:ℝ)=2^3 by norm_num,
                                  ← pow_mul, mul_comm 3 m,pow_mul]; ring
      _ ≤ 36*b^4*(512*x^3) :=
        mul_le_mul_of_nonneg_left (decay h hx hx') (by positivity)
      _ ≤ _ := by linarith only [hc]

theorem cost_rest (hx : 0 ≤ x) (hx' : x ≤ 1/8) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (hA : 0 ≤ A) (hZ : 0 ≤ Z) (h : A+Z=x) (u v : Counts) :
    (A^size u*Z^size v) * rest x b u v ^ 2 ≤ g b u * (20000 * b^4 * x^3) := by
  have hmn : (1/2:ℝ)^(size u+size v) ≤ g b u :=
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      (Nat.le_add_right (size u) (size v))).trans (g_lower hb hb' u)
  calc
    _ ≤ x^(size u+size v)*rest x b u v ^2 := by rw [pow_add]; gcongr <;> linarith
    _ = (1/2:ℝ)^(size u+size v)*((2*x)^(size u+size v)*rest x b u v ^2) := by
      rw [← mul_assoc,← mul_pow,show (1/2:ℝ)*(2*x)=x by ring]
    _ ≤ _ := mul_le_mul hmn (rest_small hx hx' hb hb' u v) (by positivity)
      (g_nonneg hb hb' u)

theorem cost_edge (hx : 0 ≤ x) (hx' : x ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (hA : 0 ≤ A) (hZ : 0 ≤ Z) (u v : Counts) :
    (A^size u*Z^size v) * edge x b u v ^2 ≤ 16*b^4 * Z*(A+Z) := by
  by_cases he : exc u v
  · rw [edge, ite_eq_left he]
    obtain ⟨hm,hv⟩ := he
    have hc := sq_le_sq.mpr ((residual_special hm hv hx hx' hb hb').trans (le_abs_self _))
    have ht : A^size u * Z^size v ≤ Z*(A+Z) := by
      rcases (show (size u=0 ∧ size v=2) ∨ (size u=1 ∧ size v=1) by omega) with h|h
      all_goals rw [h.1,h.2]; norm_num
      all_goals nlinarith only [mul_nonneg hA hZ,sq_nonneg Z]
    exact (mul_le_mul ht hc (sq_nonneg _) (by positivity)).trans_eq (by ring)
  · rw [edge, ite_eq_right he, zero_pow (by norm_num : 2 ≠ 0),mul_zero]
    positivity

theorem abs_change (hx : 0 ≤ x) (hb : 0 ≤ b) (hb' : b ≤ 1/2) (v : Counts) :
    |change x b (1,1) v| ≤ (2*b^2)*2^(1+size v) := by
  have h := redirect_range (sq_nonneg b) (small_b hb hb') (1,1)
  rw [change,show size (1,1)+size v=1+size v+1 by simp only [size]; omega]
  have hi := infl_pos_le hx (sq_nonneg b) (small_b hb hb') (1+size v)
  rw [abs_of_nonneg (mul_nonneg h.1 hi.1)]
  exact mul_le_mul h.2.2 hi.2 hi.1 (by positivity)

theorem cost_change (hx : 0 ≤ x) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (hA : 0 ≤ A) (hZ : 0 ≤ Z) (hZ' : Z ≤ 1/4) (u v : Counts) :
    (A^size u*Z^size v) * change x b u v ^2 ≤ 16*b^4 * (A+Z)^2 := by
  by_cases hu : u = (1,1)
  · subst u
    have h := sq_le_sq.mpr ((abs_change hx hb hb' v).trans (le_abs_self _))
    have hm : (4*Z)^size v ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
    rw [show size (1,1) = 2 by rfl]
    calc
      _ = 16*b^4 * A^2 * (4*Z)^size v := by
        rw [pow_add,mul_pow (4:ℝ),show (4:ℝ) = 2^2 by norm_num,
          ← pow_mul,mul_comm 2 (size v),pow_mul]
        ring
      _ ≤ _ := by
        apply le_trans (mul_le_of_le_one_right (by positivity) hm)
        gcongr
        exact le_add_of_nonneg_right hZ
  · simp only [change,redirect,ite_eq_right hu,zero_mul,zero_pow (by norm_num : 2 ≠ 0),mul_zero]
    positivity

end Joint.Switch
#print axioms Joint.Switch.cost_rest
#print axioms Joint.Switch.cost_edge
#print axioms Joint.Switch.cost_change
