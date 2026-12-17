module

public import Joint.Base

@[expose] public section

/-!
# Comparing the two masking scales and the fixed-budget score

The cubic and history contributions are kept separate. In particular, the
large-history bound in the sparse case must use the history contribution
even for the term quadratic in the blind effort.
-/
noncomputable section
namespace Joint.Budget

def score (n h m t ε : ℝ) : ℝ :=
  max (ε^4 * min ((h+t)^3 / n^2) ((h+t)^2 / n))
    (t * min (ε^2) (min (ε^4*m^2 / n^2) (ε^4*m / n)))

abbrev a (h : ℝ) := 32*h
abbrev y (m : ℝ) := 32*m
abbrev z (t : ℝ) := 32*t
abbrev x (h t : ℝ) := a h + z t
abbrev w (h m t : ℝ) := x h t + y m
abbrev q (N h m t : ℝ) := min (w h m t) N
abbrev d (N h m t : ℝ) := max (x h t) (Real.sqrt (z t * q N h m t))

theorem x_le_d (N h m t : ℝ) : x h t ≤ d N h m t := le_max_left _ _
theorem q_le_N (N h m t : ℝ) : q N h m t ≤ N := min_le_right _ _

theorem zq_le_d_sq (N h m t : ℝ) : z t * q N h m t ≤ (d N h m t)^2 := by
  have hd : Real.sqrt (z t * q N h m t) ≤ d N h m t := le_max_right _ _
  exact (Real.sqrt_le_iff.mp hd).2

structure Hyp (n N h m t ε : ℝ) : Prop where
  hN : 1 ≤ N
  hNn : N ≤ n
  hnN : n ≤ 3*N
  he : 0 < ε
  he4 : ε ≤ 1/4
  hh : 0 ≤ h
  hm : 0 ≤ m
  ht : 0 ≤ t
  hr : 0 < h+t

namespace Hyp
variable {n N h m t ε : ℝ} (H : Hyp n N h m t ε)

include H

theorem N_pos : 0 < N := lt_of_lt_of_le zero_lt_one H.hN
theorem n_pos : 0 < n := H.N_pos.trans_le H.hNn
theorem x_pos : 0 < x h t := by unfold x a z; linarith only [H.hr]
theorem z_nonneg : 0 ≤ z t := mul_nonneg (by norm_num) H.ht
theorem z_le_x : z t ≤ x h t := le_add_of_nonneg_left (mul_nonneg (by norm_num) H.hh)

theorem score_nonneg : 0 ≤ score n h m t ε := by
  apply le_max_of_le_left
  have hr := H.hr
  have hn := H.n_pos
  positivity

theorem x_le_q (hs : x h t < N / 10^6) : x h t ≤ q N h m t :=
  le_min (le_add_of_nonneg_right (mul_nonneg (by norm_num) H.hm))
    (by linarith only [hs,H.N_pos])

theorem d_le_q (hs : x h t < N / 10^6) : d N h m t ≤ q N h m t := by
  have hxq := H.x_le_q hs
  have hq := H.x_pos.le.trans hxq
  refine max_le hxq (Real.sqrt_le_iff.mpr ⟨hq, ?_⟩)
  rw [sq]
  exact mul_le_mul_of_nonneg_right (H.z_le_x.trans hxq) hq

theorem d_small (hs : x h t < N / 10^6) : d N h m t < N / 1000 := by
  have hN := H.N_pos
  have hq : q N h m t ≤ N := min_le_right _ _
  refine max_lt (by linarith only [hs,hN]) ((Real.sqrt_lt' (by positivity)).mpr ?_)
  calc
    _ ≤ z t * N := mul_le_mul_of_nonneg_left hq H.z_nonneg
    _ < (N/10^6) * N := mul_lt_mul_of_pos_right (H.z_le_x.trans_lt hs) hN
    _ = _ := by ring

theorem d_cube (hs : x h t < N / 10^6) :
    (d N h m t)^3 ≤ (x h t)^3 + z t * (q N h m t)^2 := by
  have hx := H.x_pos.le
  have hz := H.z_nonneg
  have hq := hx.trans (H.x_le_q hs)
  rcases le_total (Real.sqrt (z t * q N h m t)) (x h t) with hl | hl
  · rw [d, max_eq_left hl]
    exact le_add_of_nonneg_right (by positivity)
  · have hd := H.d_le_q hs
    rw [d, max_eq_right hl] at hd ⊢
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [pow_succ, Real.sq_sqrt (mul_nonneg hz hq), sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hd (mul_nonneg hz hq)

/- The comparisons below only use N ≤ Lr. Taking r=h+t or r=m and
   L=32·10^6 or L=64 will recover the constants for the two regimes. -/
private theorem rate_sq {r L : ℝ} (hr : 0 ≤ r) (hl : N ≤ L*r) :
    r/N ≤ 9*L*(r^2/n^2) := by
  have hN := H.N_pos
  have hn := H.n_pos
  rw [← mul_div_assoc, div_le_div_iff₀ hN (by positivity)]
  calc
    _ ≤ r * (3*N)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le H.hnN 2) hr
    _ = (9*r*N)*N := by ring
    _ ≤ (9*r*N)*(L*r) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by ring

private theorem rate_lin {r L : ℝ} (hr : 0 ≤ r) (hl : 1 ≤ L) :
    r/N ≤ 9*L*(r/n) := by
  have hN := H.N_pos
  rw [← mul_div_assoc, div_le_div_iff₀ hN H.n_pos]
  have hn : n ≤ 9*L*N := H.hnN.trans
    (mul_le_mul_of_nonneg_right (by linarith only [hl]) hN.le)
  exact (mul_le_mul_of_nonneg_left hn hr).trans_eq (by ring)

theorem dense_R (hd : N / 10^6 ≤ x h t) :
    ε^4 * (h+t)^2 / N ≤ 288000000 * score n h m t ε := by
  have hr := H.hr.le
  have hl : N ≤ 32000000*(h+t) := by
    unfold x a z at hd
    linarith only [hd]
  have hp : 0 ≤ ε^4 * (h+t) := by positivity
  unfold score
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  rw [← mul_assoc, mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · convert mul_le_mul_of_nonneg_left (H.rate_sq hr hl) hp using 1 <;> ring
  · convert mul_le_mul_of_nonneg_left (H.rate_lin hr (show (1 : ℝ) ≤ 32000000 by norm_num))
      hp using 1 <;> ring

theorem history {L : ℝ} (hL : 1 ≤ L) (hl : N ≤ L*m) :
    min (ε^2*t) (ε^4*t*m/N) ≤ 9*L * score n h m t ε := by
  have ht := H.ht
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hp : 0 ≤ ε^4*t := by positivity
  unfold score
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  rw [← mul_assoc, mul_min_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ((min_le_left _ _).trans ?_) ((min_le_right _ _).trans (le_min ?_ ?_))
  · calc
      ε^2*t = 1 * (t*ε^2) := by ring
      _ ≤ 9*L * (t*ε^2) :=
        mul_le_mul_of_nonneg_right (by linarith only [hL]) (by positivity)
      _ = _ := by ring
  · convert mul_le_mul_of_nonneg_left (H.rate_sq H.hm hl) hp using 1 <;> ring
  · convert mul_le_mul_of_nonneg_left (H.rate_lin H.hm hL) hp using 1 <;> ring

/- Uniform masking when the trusted budget is large. -/
theorem dense_x (hd : N / 10^6 ≤ x h t) :
    ε^4 * (x h t)^2 / N ≤ 1024 * (288000000 * score n h m t ε) := by
  unfold x a z
  convert mul_le_mul_of_nonneg_left (H.dense_R hd) (show (0 : ℝ) ≤ 1024 by norm_num)
    using 1
  ring

theorem dense_archive (hd : N / 10^6 ≤ x h t) :
    ε^4 * (a h)^2 / N ≤ 1024 * (288000000 * score n h m t ε) := by
  have ha : 0 ≤ a h := mul_nonneg (by norm_num) H.hh
  have hN := H.N_pos
  have hax : a h ≤ x h t := le_add_of_nonneg_right H.z_nonneg
  exact le_trans (by gcongr) (H.dense_x hd)

theorem dense_x_arg (hd : N / 10^6 ≤ x h t) (hF : score n h m t ε ≤ 1 / 10^14) :
    ε^2 * x h t / N ≤ 1 := by
  have hx := H.x_pos
  have hp : ε^4 * (x h t)^2 / N ≤ 1 := by linarith only [H.dense_x hd,hF]
  rw [div_le_iff₀ H.N_pos, one_mul]
  apply (sq_le_sq₀ (by positivity) H.N_pos.le).mp
  calc
    _ = ε^4 * (x h t)^2 := by ring
    _ ≤ 1*N := (div_le_iff₀ H.N_pos).mp hp
    _ ≤ N*N := mul_le_mul_of_nonneg_right H.hN H.N_pos.le
    _ = _ := by ring

theorem dense_archive_arg (hd : N / 10^6 ≤ x h t) (hF : score n h m t ε ≤ 1 / 10^14) :
    ε^2 * a h / N ≤ 1 := by
  have hax : a h ≤ x h t := le_add_of_nonneg_right H.z_nonneg
  exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hax (sq_nonneg _))
    H.N_pos.le) (H.dense_x_arg hd hF)

theorem dense_arg (hd : N / 10^6 ≤ x h t) (hF : score n h m t ε ≤ 1 / 10^14) :
    ε^2 * z t / N ≤ 1 :=
  le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H.z_le_x (sq_nonneg _))
    H.N_pos.le) (H.dense_x_arg hd hF)

private theorem second_cap (b : ℝ) :
    2*b^2*z t * min 1 (4*b^2*(a h + y m)/N) ≤ 2*b^2*z t := by
  have hz := H.z_nonneg
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (min_le_left (1 : ℝ) (4*b^2*(a h + y m)/N)) (show 0 ≤ 2*b^2*z t by positivity)

private theorem second_lin (b : ℝ) {r : ℝ} (hr : a h + y m ≤ r) :
    2*b^2*z t * min 1 (4*b^2*(a h + y m)/N) ≤ 8*b^4*z t*r/N := by
  have hz := H.z_nonneg
  have hN := H.N_pos
  calc
    _ ≤ 2*b^2*z t * (4*b^2*r/N) :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (by gcongr)) (by positivity)
    _ = _ := by ring

private theorem dense_second (hd : N / 10^6 ≤ x h t) :
    2*ε^2*z t * min 1 (4*ε^2*(a h + y m)/N) ≤
      16384 * (288000000 * score n h m t ε) := by
  have hz := H.z_nonneg
  have hN := H.N_pos
  have ht := H.ht
  rcases le_total m (h+t) with hm | hm
  · have hu : a h + y m ≤ 2 * x h t := by
      unfold x a z y
      linarith only [hm,ht]
    have hx := H.x_pos
    have hzx := H.z_le_x
    calc
      _ ≤ 8*ε^4*z t*(2*x h t)/N := H.second_lin ε hu
      _ ≤ 8*ε^4*x h t*(2*x h t)/N := by gcongr
      _ = 16 * (ε^4 * (x h t)^2 / N) := by ring
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_left (H.dense_x hd) (show (0 : ℝ) ≤ 16 by norm_num)
          using 1
        ring
  · have hu : a h + y m ≤ 64*m := by
      unfold a y
      linarith only [hm,ht]
    have hm' : N ≤ 32000000*m := by
      unfold x a z at hd
      linarith only [hd,hm]
    have hb : min (ε^2*t) (ε^4*t*m/N) ≤ 288000000 * score n h m t ε := by
      convert H.history (by norm_num) hm' using 1
      ring
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by norm_num))
    rw [mul_min_of_nonneg _ _ (show (0 : ℝ) ≤ 16384 by norm_num)]
    refine le_min ((H.second_cap ε).trans ?_) ((H.second_lin ε hu).trans_eq ?_)
    · unfold z
      linarith only [show 0 ≤ ε^2*t by positivity]
    · unfold z
      ring

/-- Right-hand side of the revealed-type estimate (7) with b=ε. -/
theorem dense7 (hd : N / 10^6 ≤ x h t) :
    ε^4 * (z t)^2 / N + 2*ε^2*z t * min 1 (4*ε^2*(a h + y m)/N) ≤
      17 * 1024 * (288000000 * score n h m t ε) := by
  have hz := H.z_nonneg
  have hzx := H.z_le_x
  have hN := H.N_pos
  have h₁ : ε^4 * (z t)^2 / N ≤ ε^4 * (x h t)^2 / N := by gcongr
  linarith only [h₁,H.dense_x hd,H.dense_second hd]

/- Sparse trusted budget, large total effort. -/
theorem sparse_arg (hs : x h t < N / 10^6) : (2*ε)^2 * z t / N ≤ 1 := by
  have hb : (2*ε)^2 ≤ (1 : ℝ) := by
    have he := H.he
    exact (pow_le_pow_left₀ (by positivity) (show 2*ε ≤ 1 by linarith only [H.he4]) 2).trans_eq
      (by norm_num)
  rw [div_le_iff₀ H.N_pos, one_mul]
  exact (mul_le_of_le_one_left H.z_nonneg hb).trans
    (H.z_le_x.trans ((H.x_le_q hs).trans (q_le_N _ _ _ _)))

/-- Both terms in (7) are absorbed by the history term, including the
    quadratic one, which alone may exceed a constant times the cubic budget. -/
theorem sparse7 (hs : x h t < N / 10^6) (hw : N < w h m t) :
    (2*ε)^4 * (z t)^2 / N + 2*(2*ε)^2*z t * min 1 (4*(2*ε)^2*(a h + y m)/N) ≤
      17 * 10^7 * score n h m t ε := by
  have ht := H.ht
  have hz := H.z_nonneg
  have hN := H.N_pos
  have hm : N ≤ 64*m := by
    unfold w y at hw
    linarith only [hw,hs,hN]
  have hu : a h + y m ≤ 64*m := by
    unfold x a z at hs
    unfold a y
    linarith only [hm,hs,hN,ht]
  have hzm := H.z_le_x.trans ((H.x_le_q hs).trans ((q_le_N _ _ _ _).trans hm))
  have hcap : (2*ε)^4 * (z t)^2 / N ≤ (2*ε)^2*z t := by
    calc
      _ = ((2*ε)^2 * z t / N) * ((2*ε)^2*z t) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (H.sparse_arg hs)
  have hlin : (2*ε)^4 * (z t)^2 / N ≤ (2*ε)^4*z t*(64*m)/N := by
    rw [sq (z t), ← mul_assoc]
    gcongr
  calc
    _ ≤ 294912 * min (ε^2*t) (ε^4*t*m/N) := by
      rw [mul_min_of_nonneg _ _ (show (0 : ℝ) ≤ 294912 by norm_num)]
      refine le_min ((add_le_add hcap (H.second_cap _)).trans ?_)
        ((add_le_add hlin (H.second_lin _ hu)).trans_eq ?_)
      · unfold z
        linarith only [show 0 ≤ ε^2*t by positivity]
      · unfold z
        ring
    _ ≤ _ := by linarith only [H.history (by norm_num) hm,H.score_nonneg]

/- Sparse trusted budget, cost under the two masking scales. -/
theorem sparse_x (hs : x h t < N / 10^6) :
    ε^4 * (x h t)^3 / N^2 ≤ 294912 * score n h m t ε := by
  have hr := H.hr
  have hN := H.N_pos
  have hn := H.n_pos
  have hrn : h+t ≤ n := by
    unfold x a z at hs
    linarith only [hs,hN,H.hNn]
  have hmin : (h+t)^3 / n^2 ≤ (h+t)^2 / n := by
    rw [div_le_div_iff₀ (by positivity) hn]
    calc
      _ = ((h+t)^2*n)*(h+t) := by ring
      _ ≤ ((h+t)^2*n)*n := mul_le_mul_of_nonneg_left hrn (by positivity)
      _ = _ := by ring
  have hrate : (h+t)^3 / N^2 ≤ 9*((h+t)^3 / n^2) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ (h+t)^3 * (3*N)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hn.le H.hnN 2) (by positivity)
      _ = _ := by ring
  rw [score, min_eq_left hmin]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  unfold x a z
  convert mul_le_mul_of_nonneg_left hrate (show 0 ≤ 32768*ε^4 by positivity) using 1 <;> ring

private theorem q_rate (hs : x h t < N / 10^6) (hm : h+t ≤ m) :
    (q N h m t / N)^2 ≤ 192^2 * (m^2/n^2) ∧
    (q N h m t / N)^2 ≤ 192^2 * (m/n) := by
  have hn := H.n_pos
  have hN := H.N_pos
  have hm0 := H.hm
  have hq := H.x_pos.trans_le (H.x_le_q hs)
  have hqm : q N h m t ≤ 64*m := by
    refine le_trans (min_le_left _ _) ?_
    unfold w x a z y
    linarith only [hm]
  have hratio : q N h m t / N ≤ 192*(m/n) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hN hn]
    calc
      _ ≤ (64*m)*(3*N) := mul_le_mul hqm H.hnN hn.le (by positivity)
      _ = _ := by ring
  have hunit := (div_le_one hN).mpr (q_le_N N h m t)
  constructor
  · rw [← div_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hratio 2
  · calc
      _ ≤ q N h m t / N := by rw [sq]; exact mul_le_of_le_one_left (by positivity) hunit
      _ ≤ 192 * (m/n) := hratio
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem sparse_zq (hs : x h t < N / 10^6) :
    ε^4 * z t * (q N h m t)^2 / N^2 ≤ 1179648 * score n h m t ε := by
  have ht := H.ht
  have hN := H.N_pos
  have hx := H.x_pos
  have hq := H.x_pos.trans_le (H.x_le_q hs)
  rcases le_total m (h+t) with hm | hm
  · have hzx := H.z_le_x
    have hqx : q N h m t ≤ 2*x h t := by
      refine le_trans (min_le_left _ _) ?_
      unfold w x a z y
      linarith only [hm]
    calc
      _ ≤ ε^4 * x h t * (2*x h t)^2 / N^2 := by gcongr
      _ = 4 * (ε^4 * (x h t)^3 / N^2) := by ring
      _ ≤ _ := by linarith only [H.sparse_x hs]
  · obtain ⟨hquad,hlin⟩ := H.q_rate hs hm
    have hu : ε^2 * (q N h m t / N) ≤ ε := by
      calc
        _ ≤ ε^2 := mul_le_of_le_one_right (sq_nonneg _) ((div_le_one hN).mpr (q_le_N _ _ _ _))
        _ ≤ ε := by
          rw [sq]
          exact mul_le_of_le_one_left H.he.le (by linarith only [H.he4])
    have hr : ε^4 * (q N h m t / N)^2 ≤
        192^2 * min (ε^2) (min (ε^4*m^2 / n^2) (ε^4*m / n)) := by
      rw [mul_min_of_nonneg _ _ (by norm_num), mul_min_of_nonneg _ _ (by norm_num)]
      refine le_min ?_ (le_min ?_ ?_)
      · calc
          _ = (ε^2 * (q N h m t / N))^2 := by ring
          _ ≤ ε^2 := pow_le_pow_left₀ (by positivity) hu 2
          _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) (by norm_num)
      · convert mul_le_mul_of_nonneg_left hquad (show 0 ≤ ε^4 by positivity) using 1
        ring
      · convert mul_le_mul_of_nonneg_left hlin (show 0 ≤ ε^4 by positivity) using 1
        ring
    unfold score
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    unfold z
    convert mul_le_mul_of_nonneg_left hr (show 0 ≤ 32*t by positivity) using 1 <;> ring

/-- Equation (4), with the sparse tilt b=2ε, holds on both sides of w=N. -/
theorem sparse4 (hs : x h t < N / 10^6) :
    (2*ε)^4 * (2700*(x h t)^3 + 24300*z t*(q N h m t)^2) / N^2 ≤
      5 * 10^11 * score n h m t ε := by
  calc
    _ = 43200 * (ε^4 * (x h t)^3 / N^2) +
        388800 * (ε^4 * z t * (q N h m t)^2 / N^2) := by ring
    _ ≤ _ := by linarith only [H.sparse_x hs,H.sparse_zq hs,H.score_nonneg]

/-- The algebraic right-hand side of (5) admits this bound even outside w≤N.
    The model uses (5) itself only when the history fits the masking scale. -/
theorem small_history_expr (hs : x h t < N / 10^6) :
    600 * (2*ε)^4 * z t * (q N h m t)^2 / N^2 ≤
      12 * 10^9 * score n h m t ε := by
  calc
    _ = 9600 * (ε^4 * z t * (q N h m t)^2 / N^2) := by ring
    _ ≤ _ := by linarith only [H.sparse_zq hs,H.score_nonneg]

theorem sparse5 (hs : x h t < N / 10^6) (hw : w h m t ≤ N) :
    600 * (2*ε)^4 * z t * (w h m t)^2 / N^2 ≤
      12 * 10^9 * score n h m t ε := by
  simpa only [q,min_eq_left hw] using H.small_history_expr hs

end Hyp

/-- Numerical bound for the two tensorized square-root errors in the sparse regime. -/
theorem sparse_total {A B F : ℝ} (hA : A ≤ 5 * 10^11 * F) (hB : B ≤ 12 * 10^9 * F)
    (hF : F ≤ 1 / 10^14) : Real.sqrt A + Real.sqrt B < 82/1000 := by
  have hu : Real.sqrt A < 71/1000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith only [hA,hF])
  have hv : Real.sqrt B < 11/1000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith only [hB,hF])
  linarith only [hu,hv]

/-- Numerical bound for the two tensorized square-root errors in the dense regime. -/
theorem dense_total {A B F : ℝ} (hA : A ≤ 1024 * (288000000 * F))
    (hB : B ≤ 17 * 1024 * (288000000 * F)) (hF : F ≤ 1 / 10^14) :
    Real.sqrt A + Real.sqrt B < 279/1000 := by
  have hu : Real.sqrt A < 55/1000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith only [hA,hF])
  have hv : Real.sqrt B < 224/1000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith only [hB,hF])
  linarith only [hu,hv]

end Joint.Budget

#print axioms Joint.Budget.Hyp.d_small
#print axioms Joint.Budget.Hyp.d_cube
#print axioms Joint.Budget.Hyp.sparse4
#print axioms Joint.Budget.Hyp.sparse5
#print axioms Joint.Budget.Hyp.sparse7
#print axioms Joint.Budget.Hyp.sparse_arg
#print axioms Joint.Budget.Hyp.dense_archive
#print axioms Joint.Budget.Hyp.dense7
#print axioms Joint.Budget.Hyp.dense_arg
#print axioms Joint.Budget.Hyp.dense_archive_arg
#print axioms Joint.Budget.sparse_total
#print axioms Joint.Budget.dense_total
