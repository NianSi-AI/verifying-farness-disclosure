module

public import Joint.Shortfall
public import Joint.Profiles

@[expose] public section

/-!
# One atomic comparison measure for all deterministic prefixes

The index of a mass is immaterial. Repetition is allowed, and only the
number of different locations carrying positive mass counts. In the
witness below there is one index per letter but the entire smallest
positive level is removed.
-/
noncomputable section
namespace Joint.Stage
open Online Online.Training
open scoped Classical

structure Design (s : ℕ) where
  d : ℕ
  w : Fin d → ℝ
  u : Fin d → ℝ
  nonneg : ∀ i, 0 ≤ w i
  positive : ∀ i, 0 < w i → 0 < u i
  mass : ∑ i, w i ≤ 1
  levels : ∃ A : Finset ℝ, A.card < s ∧ ∀ i, 0 < w i → u i ∈ A

def phi (x : ℝ) := x * Real.exp (-x)

variable {s n K k : ℕ} {p q : Fin n → ℝ} {ε : ℝ}

def Design.response (ν : Design s) (x : ℝ) :=
  ∑ i, ν.w i * phi (x * ν.u i)

def Design.denom (ν : Design s) (n : ℕ) (x : ℝ) := x/n + ν.response x

def Design.price (ν : Design s) (n : ℕ) (ε x : ℝ) :=
  min (ε^2) (ε^4 * x^2 / ((n:ℝ)^2 * ν.denom n x))

theorem Design.term_nonneg (ν : Design s) {x : ℝ} (hx : 0 ≤ x) (i : Fin ν.d) :
    0 ≤ ν.w i * phi (x * ν.u i) := by
  rcases (ν.nonneg i).eq_or_lt with hw|hw
  · rw [←hw,zero_mul]
  · have hu := ν.positive i hw
    unfold phi
    positivity

theorem Design.floor_le (ν : Design s) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x/n ≤ ν.denom n x :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => ν.term_nonneg hx i)

theorem Design.price_bounds (ν : Design s) (hn : 0 < (n:ℝ)) (ε : ℝ)
    {x : ℝ} (hx : 0 < x) :
    0 ≤ ν.price n ε x ∧ ν.price n ε x ≤ ε^2 ∧
    ν.price n ε x * n ≤ ε^4 * x ∧
    ν.price n ε x * ((n:ℝ)^2 * ν.denom n x) ≤ ε^4*x^2 := by
  have hd := ν.floor_le n hx.le
  have hD := (div_pos hx hn).trans_le hd
  have hh : ν.price n ε x * ((n:ℝ)^2 * ν.denom n x) ≤ ε^4*x^2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hz : 0 ≤ ν.price n ε x := le_min (by positivity) (by positivity)
  refine ⟨hz,min_le_left _ _,?_,hh⟩
  have hm : x*n ≤ (n:ℝ)^2 * ν.denom n x := by
    calc
      _ = (n:ℝ)^2 * (x/n) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (sq_nonneg _)
  apply le_of_mul_le_mul_right _ hx
  linarith only [hh,mul_le_mul_of_nonneg_left hm hz]

/-- A single frequency works at every scale in the stated range. -/
theorem scaled_window {x r t : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r)
    (htx : t ≤ x) (hxt : x ≤ 8*t) :
    r * window t r ≤ 64 * (r/2 * phi (x*(r/32))) := by
  have h1 : t*r ≤ 32*(x*(r/32)) := by linarith only [mul_le_mul_of_nonneg_right htx hr]
  have h2 : Real.exp (-(t*r)/4) ≤ Real.exp (-(x*(r/32))) :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hxt hr])
  unfold window phi
  have he := mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
  linarith only [mul_le_mul_of_nonneg_left he hr]

theorem least_mass (hp : Law p) (hq : Law q) :
    ∃ i, 0 < p i+q i ∧ ∀ j, 0 < p j+q j → p i+q i ≤ p j+q j := by
  let A := Finset.univ.filter (fun i => 0 < p i+q i)
  have hx : A.Nonempty := by
    by_contra ha
    have h : ∑ i, (p i + q i) ≤ 0 := Finset.sum_nonpos fun i _ =>
      le_of_not_gt (fun hi => ha ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩)
    rw [Finset.sum_add_distrib,Decision.mass hp,Decision.mass hq] at h
    norm_num at h
  obtain ⟨i,hi,h⟩ := Finset.exists_min_image A (fun i => p i+q i) hx
  exact ⟨i,(Finset.mem_filter.mp hi).2, fun j hj =>
    h j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩

theorem common_design (hp : Law p) (hq : Law q) (hs : Model.Levels s p q)
    (hn : 0 < (n:ℝ)) :
    ∃ ν : Design s, ∀ (K k : ℕ), k ≤ K → K ≤ 8*k →
      ((smallSet p q k).card:ℝ)^2 * nuisance p q k ≤
        64 * ((n:ℝ)^2 * ν.denom n K) := by
  obtain ⟨i,hi,hmin⟩ := least_mass hp hq
  obtain ⟨A,hcard,hA⟩ := hs
  let a := p i+q i
  let u (j : Fin n) := (p j+q j)/32
  let w (j : Fin n) := if p j+q j = a then (0:ℝ) else (p j+q j)/2
  have hw0 (j : Fin n) : 0 ≤ w j := by
    unfold w
    split
    · exact le_rfl
    · exact div_nonneg (add_nonneg (hp.1 _) (hq.1 _)) (by norm_num)
  have hw (j : Fin n) (h : 0 < w j) : p j+q j ≠ a ∧ 0 < p j+q j := by
    unfold w at h
    split at h
    next => exact (lt_irrefl _ h).elim
    next h' => exact ⟨h',by linarith only [h]⟩
  have hm : ∑ j, w j ≤ 1 := by
    calc
      _ ≤ ∑ j, (p j+q j)/2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        unfold w
        split
        · exact div_nonneg (add_nonneg (hp.1 _) (hq.1 _)) (by norm_num)
        · exact le_rfl
      _ = _ := by
        simp only [div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib,Decision.mass hp,Decision.mass hq]
        norm_num
  let B := (A.erase a).image fun r => r/32
  have hB : B.card < s :=
    lt_of_le_of_lt Finset.card_image_le
      (lt_of_lt_of_le (Finset.card_erase_lt_of_mem (hA i hi.ne')) hcard)
  let ν : Design s :=
    ⟨n,w,u,hw0,(fun j hj => div_pos (hw j hj).2 (by norm_num)),hm,
      B,hB,(fun j hj => Finset.mem_image.mpr ⟨p j+q j,
        Finset.mem_erase.mpr ⟨(hw j hj).1,hA j (hw j hj).2.ne'⟩,rfl⟩)⟩
  refine ⟨ν,?_⟩
  intro K k hkl hlu
  have h₁ : (k:ℝ) ≤ K := by exact_mod_cast hkl
  have h₂ : (K:ℝ) ≤ 8*(k:ℝ) := by exact_mod_cast hlu
  have hz : 0 ≤ a := hi.le
  have hK := Nat.cast_nonneg (α := ℝ) K
  have hcmp (j : Fin n) :
      (p j+q j) * window k (p j+q j) ≤
        (p j+q j)*((K:ℝ)*a) + 64*(w j * phi ((K:ℝ)*u j)) := by
    have hr := add_nonneg (hp.1 j) (hq.1 j)
    by_cases he : p j+q j = a
    · rw [show w j = 0 by simp [w,he],zero_mul,mul_zero,add_zero,he]
      exact mul_le_mul_of_nonneg_left
        ((window_small (Nat.cast_nonneg k) hz).trans (mul_le_mul_of_nonneg_right h₁ hz)) hz
    · apply le_add_of_nonneg_of_le (mul_nonneg hr (by positivity))
      rw [show w j = (p j+q j)/2 by simp [w,he]]
      exact scaled_window hK hr h₁ h₂
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => hcmp j
  rw [Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_add_distrib,
    Decision.mass hp,Decision.mass hq,←Finset.mul_sum] at hsum
  let m := ((smallSet p q k).card:ℝ)
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hmn : m ≤ n := by
    unfold m
    exact_mod_cast (Finset.card_le_univ (smallSet p q k)).trans_eq (Fintype.card_fin _)
  have hma : m*a ≤ 2 := by
    have hh := Finset.sum_le_sum (s := smallSet p q k) fun j hj => hmin j ((small_mem j).mp hj).1
    rw [Finset.sum_const,nsmul_eq_mul] at hh
    exact hh.trans (partial_mass hp hq _)
  have hr : 0 ≤ ν.response K :=
    Finset.sum_nonneg fun j _ => ν.term_nonneg hK j
  change nuisance p q k ≤ (1+1)*((K:ℝ)*a) + 64 * ν.response K at hsum
  have hns : (n:ℝ)^2 * ((K:ℝ)/n) = K*(n:ℝ) := by field_simp
  change m^2 * _ ≤ _
  rw [Design.denom,mul_add,hns]
  have hprod := mul_le_mul_of_nonneg_left
    (mul_le_mul hmn hma (by positivity) hn.le) hK
  linarith only [mul_le_mul_of_nonneg_left hsum (sq_nonneg m),hprod,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm0 hmn 2) hr,mul_nonneg hK hn.le]

end Joint.Stage
#print axioms Joint.Stage.common_design
