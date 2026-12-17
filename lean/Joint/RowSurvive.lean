module

public import Joint.RowRecur

@[expose] public section

/-!
# Summation of the surviving light error

A deterministic estimate for the recursion suffices since the sum of
all its amplification coefficients is bounded by one half.
-/
noncomputable section
namespace Joint.Stage.Rows
open Online
variable {T : ℕ}

theorem bounded_recursion (v : ℕ → ℝ) (d a : Fin T → ℝ) (h₀ : v 0 ≤ 0)
    (hd : ∀ i, 0 ≤ d i) (ha : ∀ i, 0 ≤ a i) (ht : ∑ i, a i ≤ 1/2)
    (h : ∀ i : Fin T, v (i.val+1) ≤ (1+a i)*v i.val+d i) :
    v T ≤ 2*∑ i, d i := by
  have hb (r : ℕ) : ∑ i ∈ past T r, a i ≤ 1/2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => ha _)).trans ht
  have hi (r : ℕ) (hr : r ≤ T) :
      v r ≤ (1+2*∑ i ∈ past T r, a i)*(∑ i ∈ past T r, d i) := by
    induction r with
    | zero => simpa
    | succ r ih =>
      let i : Fin T := ⟨r,hr⟩
      have hq := ih (Nat.le_of_succ_le hr)
      have hl : 0 ≤ ∑ j ∈ past T r, d j := Finset.sum_nonneg fun j _ => hd j
      have hk : 0 ≤ ∑ j ∈ past T r, a j := Finset.sum_nonneg fun j _ => ha j
      have h₁ := mul_le_mul_of_nonneg_left hq (add_nonneg zero_le_one (ha i))
      have h₂ := mul_nonneg (mul_nonneg (ha i) hl) (sub_nonneg.mpr (hb r))
      have h₃ := mul_nonneg (add_nonneg hk (ha i)) (hd i)
      have e₁ := sum_step i a
      have e₂ := sum_step i d
      change ∑ j ∈ past T (r+1), a j = (∑ j ∈ past T r, a j)+a i at e₁
      change ∑ j ∈ past T (r+1), d j = (∑ j ∈ past T r, d j)+d i at e₂
      rw [e₁,e₂]
      exact (h i).trans (by
        change (1+a i)*v r+d i ≤ _
        linarith only [h₁,h₂,h₃])
  have hfin := hi T le_rfl
  rw [past_end] at hfin
  exact hfin.trans (mul_le_mul_of_nonneg_right (by linarith only [ht])
    (Finset.sum_nonneg fun j _ => hd j))

namespace Line
variable {c b : ℝ} (D : Line T)

def survivor (c b : ℝ) (x : Trace T) := product (D.incoming c b) x * product (D.keep b) x

namespace Small
variable {D} (h : D.Small c b)
include h

theorem error_total :
    D.squaredError c b T ≤ 2 * ∑ i, D.survivalCost c b i := by
  refine bounded_recursion _ _ _ ?_ h.survival_nonneg h.carry_nonneg h.carry_small h.error_step
  simp [squaredError,density,accept]

theorem survivor_charge :
    Charge (fun x => D.survivor c b x - product (D.reference c b) x)
      (product (D.reference c b)) (2*∑ i, D.survivalCost c b i) := by
  let w := product (D.reference c b)
  have hw : Law w := (D.reference_valid h.hc.le h.low.le h.weak).law
  refine ⟨fun x => w x*(D.density c b T x-1)^2,
    fun x => mul_nonneg (hw.1 _) (sq_nonneg _),(hasSum_fintype _).summable,
    h.error_total,fun x => ?_⟩
  dsimp only
  rw [survivor,h.survivor_exact]
  unfold w
  exact le_of_eq (by ring)

end Small
end Line
end Joint.Stage.Rows
#print axioms Joint.Stage.Rows.Line.Small.survivor_charge
