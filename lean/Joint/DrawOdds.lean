module

public import Joint.DrawFinal
public import Joint.RowEntry

@[expose] public section

/-!
# Independent rows and singleton columns

For nonnegative odds the singleton decoder has one distinct preimage
per signed row. Its mass is proportional to the raw odds, divided by
a common product. The product bound is uniform through both endpoints
of the permitted interval for the sum of the odds.
-/

noncomputable section
namespace Joint.Stage.Draw
open Rows
open scoped Classical

variable {N s : ℕ} {u b : Fin N → ℝ}

abbrev Column (N : ℕ) := Fin N → Entry

def columnLaw (u b : Fin N → ℝ) : Column N → ℝ :=
  independent fun i => trial (chance (u i)) (b i)

/-- The level budget counts distinct nonzero odds only. -/
def Good (s : ℕ) (u : Fin N → ℝ) :=
  (∀ i, 0 ≤ u i) ∧ (1/2:ℝ) ≤ ∑ i, u i ∧ (∑ i, u i) ≤ 2 ∧
  ∃ A : Finset ℝ, A.card ≤ s ∧ ∀ i, u i ≠ 0 → u i ∈ A

theorem Good.total_pos (hu : Good s u) : 0 < ∑ i, u i :=
  lt_of_lt_of_le (by norm_num) hu.2.1

theorem column_law (hu : ∀ i, 0 ≤ u i) (hb : ∀ i, |b i| ≤ 1) : Law (columnLaw u b) :=
  law_independent fun i =>
    trial_law (chance_bounds (hu i)).1 (chance_bounds (hu i)).2.le (hb i)

/-- Two tangent lower bounds for exp at zero yield upper bounds for
exp t via exp (1-t) or exp (2-t). -/
theorem exp_le_five_total {t : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ 2) : Real.exp t ≤ 5*t := by
  have h₁ : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
  have h (a : ℝ) : Real.exp t * (1+a-t) ≤ Real.exp a := by
    calc
      _ ≤ Real.exp t * Real.exp (a-t) :=
        mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (a-t)])
          (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf
  by_cases hlow : t ≤ 1
  · apply le_of_mul_le_mul_right _ (show 0 < 1+1-t by linarith only [hlow])
    exact (h 1).trans (by nlinarith only [h₁,ht,hlow])
  · have h₂ : Real.exp 2 ≤ 9 := by
      rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
      exact (mul_self_le_mul_self (Real.exp_pos _).le h₁).trans (by norm_num)
    apply le_of_mul_le_mul_right _ (show 0 < 1+2-t by linarith only [ht'])
    exact (h 2).trans (by nlinarith only [h₂,hlow,ht'])

theorem product_pos (hu : ∀ i, 0 ≤ u i) : 0 < ∏ i, (1+u i) :=
  Finset.prod_pos fun i _ => add_pos_of_pos_of_nonneg one_pos (hu i)

/-- Lower bound on the probability of exactly one hit. -/
theorem Good.singleton_bound (hu : Good s u) :
    1/5 ≤ (∑ i, u i) / (∏ i, (1+u i)) := by
  have h : ∏ i, (1+u i) ≤ Real.exp (∑ i, u i) := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun i _ => add_nonneg zero_le_one (hu.1 i))
      (fun i _ => by rw [add_comm]; exact Real.add_one_le_exp _)
  rw [le_div_iff₀ (product_pos hu.1)]
  linarith only [h,exp_le_five_total hu.2.1 hu.2.2.1]

/-- One hit, of the specified sign, at the specified row. -/
def singletonColumn (y : Model.Letter N) : Column N :=
  fun i => if y.1 = i then some y.2 else none

theorem singleton_injective : Function.Injective (singletonColumn (N := N)) := by
  rintro ⟨i,c⟩ ⟨j,d⟩ h
  have he := congrFun h i
  by_cases hi : j = i
  · subst j
    simpa [singletonColumn] using he
  · simp [singletonColumn,hi] at he

/-- Read exactly one hit. Empty and multiple-hit columns both return none. -/
def readColumn : Column N → Option (Model.Letter N) :=
  Function.extend singletonColumn some (fun _ => none)

theorem read_iff (a : Column N) (y : Model.Letter N) :
    readColumn a = some y ↔ a = singletonColumn y := by
  by_cases ha : a ∈ Set.range singletonColumn
  · obtain ⟨z,rfl⟩ := ha
    rw [readColumn,singleton_injective.extend_apply,singleton_injective.eq_iff,Option.some.injEq]
  · rw [readColumn,Function.extend_apply' _ _ _ ha]
    constructor
    · intro h
      cases h
    · exact fun h => (ha ⟨y,h.symm⟩).elim

/-- Signed raw mass of one letter, before division by the total odds. -/
def weight (u b : Fin N → ℝ) (y : Model.Letter N) : ℝ :=
  u y.1 * (if y.2 then 1+b y.1 else 1-b y.1) / 2

def letterLaw (u b : Fin N → ℝ) (y : Model.Letter N) : ℝ :=
  weight u b y / (∑ i, u i)

/-- Exact mass in the original, unconditioned column experiment. -/
theorem singleton_mass (hu : ∀ i, 0 ≤ u i) (b : Fin N → ℝ) (y : Model.Letter N) :
    columnLaw u b (singletonColumn y) = weight u b y / (∏ i, (1+u i)) := by
  have h (i : Fin N) : trial (chance (u i)) (b i) (singletonColumn y i) =
      (if y.1 = i then weight u b y else 1)/(1+u i) := by
    by_cases hi : y.1 = i
    · subst i
      cases hc : y.2 <;> simp [singletonColumn,trial,chance,weight,hc] <;> ring
    · simp only [singletonColumn,ite_eq_right hi,trial,odds_empty (hu i)]
  unfold columnLaw independent
  simp only [h,Finset.prod_div_distrib,Fintype.prod_ite_eq]

/-- The probability of success times the conditional letter law, atom by
atom. No division by a single row's odds or sign probability occurs. -/
theorem Good.reads (hu : Good s u) (b : Fin N → ℝ) :
    Reads readColumn (columnLaw u b) (letterLaw u b) := by
  refine ⟨_,hu.singleton_bound,fun y => ?_⟩
  simp only [accept,tsum_fintype,read_iff,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,singleton_mass hu.1,letterLaw]
  have ht := hu.total_pos
  have hd := product_pos hu.1
  field_simp

end Joint.Stage.Draw

#print axioms Joint.Stage.Draw.column_law
#print axioms Joint.Stage.Draw.Good.singleton_bound
#print axioms Joint.Stage.Draw.Good.reads
