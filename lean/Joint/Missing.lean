module

public import Joint.Bilateral

@[expose] public section

/-!
# Fixed lengths with an occasional missing pair

The equality prior can use pairs of raw mass zero. On assignments where
the total mass is too small, bound the score by one. Only the expected
fraction of absent pairs enters the penalty.
-/

noncomputable section
namespace Joint
open Model

theorem shortage_half {l : ℝ} {k : ℕ} (hl : 16 * (k : ℝ) ≤ l) :
    (∑ i ∈ Finset.range (2*k), poi l i) ≤ 1 / 1000 := by
  by_cases hk : k = 0
  · simp [hk]
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have hl₀ : 0 ≤ l := by linarith
  have he : Real.exp (-1) ≤ 368 / 1000 := by linarith [Real.exp_neg_one_lt_d9]
  calc
    _ ≤ _ := poi_lower_tail_exp hl₀ (2*k)
    _ ≤ Real.exp ((7 : ℕ) * (-1 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      push_cast
      linarith only [hl,hk₁,mul_le_mul_of_nonneg_left he hl₀]
    _ = Real.exp (-1) ^ 7 := Real.exp_nat_mul _ _
    _ ≤ (368 / 1000 : ℝ) ^ 7 := pow_le_pow_left₀ (Real.exp_pos _).le he _
    _ ≤ 1 / 1000 := by norm_num

theorem extract_half {X : Type} [Fintype X] [Nonempty X] {p : X → ℝ}
    {k : ℕ} {l : ℝ} (hp : Law p) (hk : 16 * (k : ℝ) ≤ l)
    (x : Fin (2*k) → X) :
    (0.999) * tensor p (2*k) x ≤
      ∑' c : X → ℕ, (∏ i, poi (l * p i) (c i)) * Extract.draw (2*k) c x := by
  have hl : 0 ≤ l := le_trans (by positivity) hk
  let u i := l * p i
  have hs : (∑ i, u i) = l := by
    rw [show (∑ i, u i) = l * ∑ i, p i from (Finset.mul_sum _ _ _).symm,hp.sum_one,mul_one]
  have hu : ∀ i, 0 ≤ u i := fun i => mul_nonneg hl (hp.1 i)
  have hup : ∀ i, u i = (∑ i, u i) * p i := by intro i; rw [hs]
  have ht : (0.999:ℝ) ≤ 1 - ∑ n ∈ Finset.range (2*k), poi (∑ i, u i) n := by
    rw [hs]
    linarith only [shortage_half hk]
  refine (mul_le_mul_of_nonneg_right ht (TensorTools.tensor_nonneg hp.1 _ x)).trans
    (hasSum_le (fun c => ?_) (Extract.draw_success hu hup x) (Extract.draw_summable hu x).hasSum)
  split
  · exact mul_nonneg ((poi_product_law hu).1 c) ((Extract.draw_law _ c).1 x)
  · exact le_rfl

theorem pair_zero_law {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) :
    Law (pair a u 0) := by
  unfold pair
  exact (poi_law (by positivity)).outer (poi_law (by norm_num; positivity))

/-- A prior on equality pairs with a bounded probability of zero mass. -/
structure Missing (C : Type) [Fintype C] (N k : ℕ) where
  w : C → ℝ
  u : C → ℝ
  pen : C → ℝ
  hN : 0 < (N : ℝ)
  hw : Law w
  hu : ∀ j, 0 ≤ u j
  hp : ∀ j, 0 ≤ pen j
  lower : ∀ j, 1/(N:ℝ) ≤ u j + pen j
  expense : (N:ℝ) * (∑ j, w j * pen j) ≤ 1/5
  levels : ∃ s : Finset ℝ, s.card ≤ k ∧ ∀ j, u j ≠ 0 → u j ∈ s

namespace Missing
variable {N k h m t : ℕ} {C : Type} [Fintype C] (P : Missing C N k)

def total (θ : Fin N → C) := ∑ i, P.u (θ i)
def loss (θ : Fin N → C) := ∑ i, P.pen (θ i)

theorem loss_nonneg (θ : Fin N → C) : 0 ≤ P.loss θ :=
  Finset.sum_nonneg fun i _ => P.hp (θ i)

theorem total_loss (θ : Fin N → C) : 1 ≤ P.total θ + P.loss θ := by
  have hN := P.hN
  unfold total loss
  rw [← Finset.sum_add_distrib]
  calc
    1 = ∑ _i : Fin N, (1/(N:ℝ)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => P.lower (θ i)

theorem mean_loss : (∑ θ, tensor P.w N θ * P.loss θ) ≤ 1/5 :=
  (iid_sum P.hw P.pen N).le.trans P.expense

def prob (θ : Fin N → C) (x : Letter N) := P.u (θ x.1) / 2 / P.total θ

theorem prob_law {θ : Fin N → C} (ht : 0 < P.total θ) : Law (P.prob θ) := by
  refine ⟨fun x => div_nonneg (div_nonneg ?_ (by norm_num)) ht.le,?_⟩
  · exact P.hu _
  · convert hasSum_fintype (P.prob θ) using 1
    rw [Fintype.sum_prod_type]
    have he (i : Fin N) : (∑ b : Bool, P.prob θ (i,b)) = P.u (θ i) * (P.total θ)⁻¹ := by
      rw [Fintype.sum_bool]
      unfold prob
      ring
    simp_rw [he]
    rw [← Finset.sum_mul]
    exact (mul_inv_cancel₀ ht.ne').symm

theorem prob_levels (θ : Fin N → C) : Levels k (P.prob θ) (P.prob θ) := by
  classical
  obtain ⟨s,hs,hu⟩ := P.levels
  refine ⟨s.image (fun a => a / P.total θ),Finset.card_image_le.trans hs, fun i hi => ?_⟩
  refine Finset.mem_image.mpr ⟨P.u (θ i.1),hu _ ?_,?_⟩
  · intro hz
    simp [prob,hz] at hi
  · unfold prob
    ring

def marginal (θ : Fin N → C) (t : ℝ) (c : Array2 N) :=
  ∏ i, pair t (P.u (θ i)) 0 (c i)

theorem marginal_law (θ : Fin N → C) {a : ℝ} (ha : 0 ≤ a) : Law (P.marginal θ a) :=
  independent_law _ (fun i => pair_zero_law ha (P.hu (θ i)))

theorem marginal_endpoints {θ : Fin N → C} (ht : 0 < P.total θ) (a : ℝ) :
    P.marginal θ a = (fun c => ∏ i, poi (a * P.total θ * P.prob θ i)
      (endpoints N c i)) := by
  funext c
  rw [marginal,Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_bool]
  simp only [endpoints,Equiv.coe_fn_mk,prob,Bool.false_eq_true,ite_true,ite_false,pair,outer,
    add_zero,sub_zero,mul_one]
  congr 2 <;> field_simp

section Verify
variable [Nonempty (Letter N)]

theorem extracted {θ : Fin N → C} (ht : 1/2 ≤ P.total θ) (h : ℕ)
    (x : Sample (Letter N) h) :
    0.999 * tensor (P.prob θ) (2*h) x ≤
      Decision.mixture (P.marginal θ (32*h)) (order h) x := by
  have hk : 16 * (h:ℝ) ≤ 32 * (h:ℝ) * P.total θ := by
    linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) h)]
  have ht' : 0 < P.total θ := by linarith
  have H := extract_half (P.prob_law ht') hk x
  rw [← (endpoints N).tsum_eq] at H
  rw [Decision.mixture,accept,P.marginal_endpoints ht' (32*h)]
  exact H

end Verify
end Missing
end Joint
#print axioms Joint.Missing.extracted
