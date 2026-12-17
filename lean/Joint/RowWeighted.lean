module

public import Joint.RowPacket

@[expose] public section

/-!
# Combining the switched submeasures

Within a time, charges may share an observation but have different
reference components. Across times the supports are disjoint and
a single reference suffices. These two summation rules have no
dependence on the number of times or destinations.
-/
noncomputable section
namespace Joint.Stage.Rows
variable {X I : Type} [Fintype I]
open scoped Classical

theorem weighted_square (f q w : I → ℝ) (hq : ∀ i, 0 ≤ q i) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, (f i)^2 ≤ q i*w i) :
    (∑ i, f i)^2 ≤ (∑ i, q i)*(∑ i, w i) := by
  have h (i : I) : |f i| ≤ Real.sqrt (q i)*Real.sqrt (w i) := by
    rw [←Real.sqrt_mul (hq i)]
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact hf i)
  have hh := (Finset.abs_sum_le_sum_abs f Finset.univ).trans (Finset.sum_le_sum fun i _ => h i)
  have hz := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hz
  have he := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (q i)) (fun i => Real.sqrt (w i))
  simpa only [Real.sq_sqrt (hq _),Real.sq_sqrt (hw _)] using hz.trans he

theorem charge_ref_sum [Fintype X] {f q : I → X → ℝ} {c : I → ℝ}
    (hq : ∀ i x, 0 ≤ q i x) (hc : ∀ i, Charge (f i) (q i) (c i)) :
    Charge (fun x => ∑ i, f i x) (fun x => ∑ i, q i x) (∑ i, c i) := by
  choose w hw hs hm he using hc
  refine ⟨fun x => ∑ i, w i x,fun x => Finset.sum_nonneg fun i _ => hw i x,
      (hasSum_fintype _).summable,?_,?_⟩
  · rw [tsum_fintype,Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ => by simpa only [tsum_fintype] using hm i
  · exact fun x => weighted_square (fun i => f i x) (fun i => q i x) (fun i => w i x)
      (fun i => hq i x) (fun i => hw i x) (fun i => he i x)

theorem charge_disjoint [Fintype X] {f : I → X → ℝ} {q : X → ℝ} {c : I → ℝ}
    (hc : ∀ i, Charge (f i) q (c i))
    (hd : ∀ x i j, f i x ≠ 0 → f j x ≠ 0 → i=j) :
    Charge (fun x => ∑ i, f i x) q (∑ i, c i) := by
  choose w hw hs hm he using hc
  refine ⟨fun x => ∑ i, w i x,fun x => Finset.sum_nonneg fun i _ => hw i x,
      (hasSum_fintype _).summable,?_,?_⟩
  · rw [tsum_fintype,Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ => by simpa only [tsum_fintype] using hm i
  intro x
  have h : (∑ i, f i x)^2 = ∑ i, (f i x)^2 := by
    by_cases hex : ∃ i, f i x ≠ 0
    · obtain ⟨i,hi⟩ := hex
      have h₀ (j : I) (_ : j ∈ Finset.univ) (hne : j ≠ i) : f j x = 0 := by
        by_contra hj
        exact hne (hd x j i hj hi)
      rw [Finset.sum_eq_single i h₀ (by simp),Finset.sum_eq_single i]
      · intro j hj hne
        rw [h₀ j hj hne]
        norm_num
      · simp
    push Not at hex
    simp [hex]
  dsimp only
  rw [h,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => he i x

theorem zero_charge (q : X → ℝ) : Charge (fun _ => 0) q 0 :=
  ⟨fun _ => 0,fun _ => le_rfl,summable_zero,by simp,fun _ => by simp⟩

theorem density_scale {f q : X → ℝ} {c a : ℝ} (h : Charge f q c) (ha : 0 ≤ a) :
    Charge (fun x => a*f x) (fun x => a*q x) (a*c) := by
  rcases ha.eq_or_lt with h₀|h₀
  · rw [← h₀]; simpa using (zero_charge (fun _ : X => (0:ℝ)))
  have he := (h.scale a).scale_ref h₀
  rwa [show a^2*c/a = a*c by field_simp] at he

end Joint.Stage.Rows
#print axioms Joint.Stage.Rows.charge_disjoint

