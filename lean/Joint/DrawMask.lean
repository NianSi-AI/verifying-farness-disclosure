module

public import Joint.DrawCount

@[expose] public section

/-!
# Latent mask assignment

A row first receives either a mask type or the light designation.
A separate independent mark is drawn even for masks. It can then be
ignored by the mask's observation law. A zero-weight mask type never
enters the set of levels on a supported assignment.
-/

noncomputable section
namespace Joint.Stage.Draw
open Online Rows Decision
open scoped Classical
variable {J K : Type} {N s T : ℕ}

abbrev Kind (J K : Type) := Option J × K

def assign (y : J → ℝ) (light : K → ℝ) (z : Kind J K) : ℝ :=
  match z.1 with
  | none => light z.2
  | some j => y j

def price (y : J → ℝ) : Kind J K → ℝ := assign y (fun _ => 0)

def costly (y : J → ℝ) (θ : Fin N → Kind J K) : Prop :=
  1/2 < ∑ i, price y (θ i)

variable [Fintype J] {y β : J → ℝ} {p : K → ℝ}

def maskLaw (β : J → ℝ) : Option J → ℝ
  | none => 1-∑ j, β j
  | some j => β j

theorem mask_law (hβ : ∀ j, 0 ≤ β j) (hm : ∑ j, β j ≤ 1) : Law (maskLaw β) := by
  constructor
  · rintro (_|j)
    · exact sub_nonneg.mpr hm
    · exact hβ j
  · convert hasSum_fintype (maskLaw β) using 1
    simp [Fintype.sum_option,maskLaw]

theorem supported_mask (hβ : ∀ j, 0 ≤ β j) (j : J) (k : K)
    (hz : outer (maskLaw β) p (some j,k) ≠ 0) : 0 < β j := by
  exact (hβ j).lt_of_ne (fun h => hz (by simp [outer,maskLaw,← h]))

omit [Fintype J] in
theorem assign_nonneg (hy : ∀ j, 0 ≤ y j) {l : K → ℝ} (hl : ∀ k, 0 ≤ l k)
    (z : Kind J K) : 0 ≤ assign y l z := by
  rcases z with ⟨_|j,k⟩
  · exact hl k
  · exact hy j

/-- Each supported assignment uses the positive mask levels plus one
possible nonzero light value, even if some light rows are absent. -/
theorem assignment_good {r : ℝ} {l : K → ℝ} {θ : Fin N → Kind J K}
    (hy : ∀ j, 0 ≤ y j) (hβ : ∀ j, 0 ≤ β j)
    (hlev : ∃ A : Finset ℝ, A.card < s ∧ ∀ j, 0 < β j → y j ∈ A)
    (hr : 0 ≤ r) (hcap : (N:ℝ)*r ≤ 3/2) (hl : ∀ k, l k = 0 ∨ l k = r)
    (hθ : tensor (outer (maskLaw β) p) N θ ≠ 0) (hc : ¬costly y θ)
    (hlo : 1/2 ≤ ∑ i, assign y l (θ i)) :
    Good s (fun i => assign y l (θ i)) := by
  have hn (k : K) : 0 ≤ l k := by
    rcases hl k with h|h
    · exact h.ge
    · exact hr.trans_eq h.symm
  have ht (z : Kind J K) : assign y l z ≤ r + price y z := by
    rcases z with ⟨_|j,k⟩
    · change l k ≤ r + 0
      rw [add_zero]
      rcases hl k with h|h
      · exact h.le.trans hr
      · exact h.le
    · exact le_add_of_nonneg_left hr
  refine ⟨fun i => assign_nonneg hy hn _,hlo,?_,?_⟩
  · have h : (∑ i, price y (θ i)) ≤ 1/2 := le_of_not_gt hc
    have hm := Finset.sum_le_sum (s := Finset.univ) fun i _ => ht (θ i)
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_fin,nsmul_eq_mul] at hm
    linarith only [h,hm,hcap]
  · obtain ⟨A,hA,hm⟩ := hlev
    refine ⟨insert r A,(Finset.card_insert_le _ _).trans hA,?_⟩
    intro i hi
    dsimp only at hi ⊢
    have he := supported_coordinate hθ i
    rcases h : θ i with ⟨_|j,k⟩
    · rw [h] at hi
      change l k ≠ 0 at hi
      exact Finset.mem_insert.mpr (Or.inl ((hl k).resolve_left hi))
    · rw [h] at he
      exact Finset.mem_insert.mpr (Or.inr (hm j (supported_mask hβ j k he)))

variable [Fintype K]

theorem kind_average (β : J → ℝ) (p : K → ℝ) (f : Kind J K → ℝ) :
    accept (outer (maskLaw β) p) f =
      (1-∑ j, β j)*accept p (fun k => f (none,k)) +
      ∑ j, β j*accept p (fun k => f (some j,k)) := by
  rw [avg_prod]
  simp only [accept,tsum_fintype,Fintype.sum_option,maskLaw]

/-- The row mixture remains the original blend, with no conditioning
on the quality of the entire array. -/
theorem kind_blend (hp : Law p) {f : Kind J K → Trace T → ℝ}
    (hf : ∀ j k, f (some j,k) = Line.maskPath T (y j)) :
    mixture (outer (maskLaw β) p) f =
      Line.blend y β (mixture p (fun k => f (none,k))) := by
  funext x
  simp only [mixture,kind_average,hf,accept_const hp,Line.blend,Line.reserve]

theorem costly_bound (hp : Law p) (hy : ∀ j, 0 ≤ y j) (hβ : ∀ j, 0 ≤ β j)
    (hm : ∑ j, β j ≤ 1) (hpay : (N:ℝ) * (∑ j, β j*y j) ≤ 1/100) :
    prob (tensor (outer (maskLaw β) p) N) (costly y) ≤ 1/50 := by
  refine expensive_bound (law_outer (mask_law hβ hm) hp) (price := price y)
    (assign_nonneg hy (fun _ => le_rfl)) ?_
  simpa only [kind_average, price,assign,accept_const hp,mul_zero,zero_add] using! hpay

end Joint.Stage.Draw

#print axioms Joint.Stage.Draw.assignment_good
#print axioms Joint.Stage.Draw.kind_blend
#print axioms Joint.Stage.Draw.costly_bound
