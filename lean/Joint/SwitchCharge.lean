module

public import Joint.SwitchTail

@[expose] public section

/-!
# Summing the three parts of the discrepancy

We first work in archive and blind coordinates. Attaching a conditional
report per archive never conditions on the blind observations.
-/
noncomputable section
namespace Joint.Switch
open Estimate Tilt

variable {a y z N d b c e : ℝ}

def base (a z d : ℝ) (f : Counts → Counts → ℝ) (w : Counts × Counts) :=
  (flat a d w.1 * flat z d w.2) * f w.1 w.2

def fill (q : Counts × Counts → ℝ) (r : Counts → Counts → ℝ) (w : Cell) :=
  q (w.1,w.2.2) * r w.1 w.2.1

def move : Cell ≃ (Counts × Counts) × Counts where
  toFun w := ((w.1,w.2.2),w.2.1)
  invFun w := (w.1.1,w.2,w.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem attach {f q : Counts × Counts → ℝ} {r s : Counts → Counts → ℝ}
    (h : Charge f q c) (h' : ∀ u, Charge (r u) (s u) e) (hq : ∀ w, 0 ≤ q w) :
    Charge (fill f r) (fill q s) (c*e) :=
  (h.cond (s := fun w : Counts × Counts => r w.1) (t := fun w : Counts × Counts => s w.1) (fun w => h' w.1)
    hq (h' (0,0)).nonneg).reindex move

theorem bounded {f g₀ : Counts → Counts → ℝ}
    (hN : 0 < N) (hd : 0 < d) (ha : 0 ≤ a) (hz : 0 ≤ z)
    (h : a+z ≤ d) (hc : 0 ≤ c)
    (hi : ∀ u v, ((a*d/N^2)^size u * (z*d/N^2)^size v) * (f u v)^2 ≤ g₀ u v * c) :
    Charge (base a z N f) (base a z d g₀) (81*c) := by
  have hr := ref_law.outer ref_law
  have hs := hr.2.mul_right (81*c)
  rw [one_mul] at hs
  refine ⟨_,fun w => mul_nonneg (hr.1 w) (by positivity),hs.summable,hs.tsum_eq.le,?_⟩
  rintro ⟨u,v⟩
  simp only [base,outer]
  rw [mul_pow]
  have hm := show 0 ≤ (flat a d u * flat z d v) * (ref u * ref v) * 81 from
    mul_nonneg (mul_nonneg (mul_nonneg ((flat_law ha hd).1 u) ((flat_law hz hd).1 v))
        (mul_nonneg (ref_law.1 u) (ref_law.1 v))) (by norm_num)
  apply le_trans (mul_le_mul_of_nonneg_right (two_blocks hN hd ha hz h u v)
    (sq_nonneg (f u v)))
  rw [mul_assoc _ ((a*d/N^2)^size u * (z*d/N^2)^size v)]
  exact (mul_le_mul_of_nonneg_left (hi u v) hm).trans_eq (by ring)

theorem base_pos {f : Counts → Counts → ℝ} (hd : 0 < d) (ha : 0 ≤ a)
    (hz : 0 ≤ z) (hf : ∀ u v, 0 ≤ f u v) (w : Counts × Counts) :
    0 ≤ base a z d f w :=
  mul_nonneg (mul_nonneg ((flat_law ha hd).1 w.1) ((flat_law hz hd).1 w.2)) (hf _ _)

theorem rest_bound (hN : 0 < N) (ha : 0 ≤ a) (hz : 0 ≤ z)
    (hx : (a+z)/N ≤ 1/8) (hb : 0 ≤ b) (hb' : b ≤ 1/2) :
    Charge (base a z N (rest ((a+z)/N) b)) (base a z N (fun u _ => g b u))
      (81 * (20000 * b^4 * ((a+z)/N)^3)) := by
  have hs : a+z ≤ N := (div_le_one hN).mp (by linarith)
  exact bounded hN hN ha hz hs (by positivity) (fun u v =>
    cost_rest (by positivity) hx hb hb' (by positivity) (by positivity)
      (by field_simp) u v)

theorem edge_bound (hN : 0 < N) (hd : 0 < d) (ha : 0 ≤ a) (hz : 0 ≤ z)
    (h : a+z ≤ d) (hx : (a+z)/N ≤ 1/8) (hb : 0 ≤ b) (hb' : b ≤ 1/2) :
    Charge (base a z N (edge ((a+z)/N) b)) (base a z d (fun _ _ => 1))
      (81 * (16*b^4 * (z*d/N^2)*((a+z)*d/N^2))) := by
  refine bounded hN hd ha hz h (by positivity) fun u v => ?_
  rw [one_mul,add_mul,add_div (a*d)]
  exact cost_edge (by positivity) (by linarith) hb hb' (by positivity) (by positivity) u v

theorem edge_light (hN : 0 < N) (ha : 0 ≤ a) (hz : 0 ≤ z)
    (hx : (a+z)/N ≤ 1/8) (hb : 0 ≤ b) (hb' : b ≤ 1/2) :
    Charge (base a z N (edge ((a+z)/N) b)) (base a z N (fun u _ => g b u))
      (81 * (16*b^4 * (z*N/N^2)*((a+z)*N/N^2))) := by
  have hs : a+z ≤ N := (div_le_one hN).mp (by linarith)
  refine bounded hN hN ha hz hs (by positivity) fun u v => ?_
  by_cases he : exc u v
  · have hu : size u ≤ 1 := by unfold exc at he; omega
    rw [g_small hu,one_mul,add_mul,add_div (a*N)]
    exact cost_edge (by positivity) (by linarith) hb hb' (by positivity) (by positivity) u v
  · rw [edge,ite_eq_right he,zero_pow (by norm_num : 2 ≠ 0),mul_zero]
    exact mul_nonneg (g_nonneg hb hb' u) (by positivity)

theorem change_bound (hN : 0 < N) (hd : 0 < d) (ha : 0 ≤ a) (hz : 0 ≤ z)
    (h : a+z ≤ d) (hdN : d ≤ N) (hx : (a+z)/N ≤ 1/8)
    (hb : 0 ≤ b) (hb' : b ≤ 1/2) :
    Charge (base a z N (change ((a+z)/N) b)) (base a z d (fun _ _ => 1))
      (81 * (16*b^4 * ((a+z)*d/N^2)^2)) := by
  have ht : z*d/N^2 ≤ 1/4 := by
    calc
      _ ≤ (a+z)*N/N^2 := by gcongr; linarith
      _ = (a+z)/N := by field_simp
      _ ≤ _ := by linarith
  refine bounded hN hd ha hz h (by positivity) fun u v => ?_
  rw [one_mul,add_mul,add_div (a*d)]
  exact cost_change (by positivity) hb hb' (by positivity) (by positivity) ht u v

end Joint.Switch
#print axioms Joint.Switch.change_bound
#print axioms Joint.Switch.rest_bound
#print axioms Joint.Switch.edge_light
#print axioms Joint.Switch.edge_bound
