module

public import Joint.FilterRisk

@[expose] public section

/-!
# The light and heavy absolute differences
If little mass of the difference lies on low-probability symbols, the
ordinary score has substantial energy. Otherwise the occupancy filter
aligns at a rate controlled by the actual number of light symbols.
-/

noncomputable section
namespace Joint.Online.Training
open scoped Classical

variable {X : Type} [Fintype X] {p q : X → ℝ} {K k l : ℕ} {ε : ℝ}

def smallSet (p q : X → ℝ) (K : ℕ) :=
  Finset.univ.filter (fun i => 0 < p i+q i ∧ (K:ℝ)*(p i+q i) ≤ 1)

def bigSet (p q : X → ℝ) (K : ℕ) :=
  Finset.univ.filter (fun i => 1 < (K:ℝ)*(p i+q i))

theorem small_mem (i : X) : i ∈ smallSet p q K ↔
    0 < p i+q i ∧ (K:ℝ)*(p i+q i) ≤ 1 := by simp [smallSet]

theorem big_mem (i : X) : i ∈ bigSet p q K ↔ 1 < (K:ℝ)*(p i+q i) := by simp [bigSet]

theorem difference_partition (hp : Law p) (hq : Law q) (K : ℕ) :
    (∑ i ∈ smallSet p q K, |p i-q i|) + (∑ i ∈ bigSet p q K, |p i-q i|) =
      ∑ i, |p i-q i| := by
  rw [smallSet,bigSet,Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases le_or_gt ((K:ℝ)*(p i+q i)) 1 with h|h
  · by_cases ht : 0 < p i+q i
    · simp [ht,h,not_lt.mpr h]
    · have hi : p i=0 := by linarith only [hp.1 i,hq.1 i,ht]
      have hj : q i=0 := by linarith only [hp.1 i,hq.1 i,ht]
      simp [hi,hj]
  · simp [h,not_le.mpr h]

theorem partial_mass (hp : Law p) (hq : Law q) (s : Finset X) :
    ∑ i ∈ s, (p i+q i) ≤ 2 := by
  refine (Finset.sum_le_univ_sum_of_nonneg (fun i => add_nonneg (hp.1 i) (hq.1 i))).trans ?_
  rw [Finset.sum_add_distrib,Decision.mass hp,Decision.mass hq]
  norm_num

theorem heavy_energy (hp : Law p) (hq : Law q) (hK : 0 < (K:ℝ))
    (he : 0 < ε) (hd : ε ≤ ∑ i ∈ bigSet p q K, |p i-q i|) :
    ε^2/12 ≤ energy p q K := by
  let s := bigSet p q K
  let w (i : X) := 2*(p i+q i+2/(K:ℝ))
  have hw (i : X) : 0 < w i := by
    have h := add_nonneg (hp.1 i) (hq.1 i)
    unfold w
    positivity
  have hm : (∑ i ∈ s, w i) ≤ 12 := by
    calc
      _ ≤ ∑ i ∈ s, 6*(p i+q i) := by
        apply Finset.sum_le_sum
        intro i hi
        have hb := (big_mem i).mp hi
        have h : 2/(K:ℝ) ≤ 2*(p i+q i) := (div_le_iff₀ hK).mpr (by linarith only [hb])
        unfold w
        linarith only [h]
      _ ≤ _ := by rw [← Finset.mul_sum]; linarith only [partial_mass hp hq s]
  have hcf : ε ≤ ∑ i ∈ s, |p i-q i| := hd
  have hs : 0 < ∑ i ∈ s, w i := by
    have hn : s.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at hcf
      exact he.not_ge hcf
    exact Finset.sum_pos (fun i _ => hw i) hn
  have hc := Finset.sq_sum_div_le_sum_sq_div s (fun i => |p i-q i|)
    (g := w) (fun i _ => hw i)
  simp only [sq_abs] at hc
  exact ((div_le_div_of_nonneg_left (sq_nonneg ε) hs hm).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ he.le hcf 2) hs.le)).trans
    (hc.trans (Finset.sum_le_univ_sum_of_nonneg (fun i =>
      div_nonneg (sq_nonneg (p i-q i)) (hw i).le)))

theorem light_difference (hp : Law p) (hq : Law q) (hK : 0 < (K:ℝ))
    (he : 0 < ε) (hd : ε ≤ Model.dist p q) (hJ : energy p q K < ε^2/12) :
    ε ≤ ∑ i ∈ smallSet p q K, |p i-q i| := by
  have hb : (∑ i ∈ bigSet p q K, |p i-q i|) < ε :=
    lt_of_not_ge fun h => hJ.not_ge (heavy_energy hp hq hK he h)
  unfold Model.dist at hd
  linarith only [hd,hb,difference_partition hp hq K]

theorem light_alignment (hp : Law p) (hq : Law q) (hs : K=k+l) (hk : K ≤ 3*k)
    (he : 0 < ε) (hd : ε ≤ ∑ i ∈ smallSet p q K, |p i-q i|) :
    (K:ℝ)*ε^2 ≤ 24*((smallSet p q K).card:ℝ)*alignment p q k l := by
  let s := smallSet p q K
  have hK : (K:ℝ) = (k:ℝ)+l := by exact_mod_cast hs
  have hk' : (K:ℝ) ≤ 3*(k:ℝ) := by exact_mod_cast hk
  have hμ : (K:ℝ)/24 * (∑ i ∈ s, (p i-q i)^2) ≤ alignment p q k l := by
    rw [Finset.mul_sum,alignment]
    apply le_trans _ (Finset.sum_le_univ_sum_of_nonneg (s := s) (fun i =>
      mul_nonneg (sq_nonneg (p i-q i)) (gain_nonneg (hit_le hp hq i) k l)))
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨h₁,h₂⟩ := (small_mem i).mp hi
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (gain_window hK hk' h₁.le (hit_le hp hq i) h₂)
      (sq_nonneg _)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => |p i-q i|)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,sq_abs] at hc
  have hsq := (pow_le_pow_left₀ he.le hd 2).trans hc
  change (K:ℝ)*ε^2 ≤ 24*(s.card:ℝ)*alignment p q k l
  linarith only [mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) K),
    mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg (α := ℝ) s.card)]

end Joint.Online.Training
#print axioms Joint.Online.Training.light_alignment
#print axioms Joint.Online.Training.light_difference
