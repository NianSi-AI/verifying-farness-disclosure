module

public import Joint.DrawMask
public import Joint.DrawGenuine

@[expose] public section

/-!
# The sparse alternative prior

Each light row has odds 1/N and one independent fair sign for the
entire row. A mask has odds at least 1/N. Hence the total odds are
always at least one and a mask mass of at most one half leaves enough
light mass for separation at half the assigned bias.
-/

noncomputable section
namespace Joint.Stage.Draw
open Online Rows Decision
open scoped Classical
variable {N T s : ℕ} {J : Type} {y : J → ℝ} {ε b : ℝ}

def altOdds (N : ℕ) (y : J → ℝ) := assign y (fun _ : Bool => 1/(N:ℝ))

def altBias (b : ℝ) (z : Kind J Bool) : ℝ :=
  match z.1 with
  | none => signOf b z.2
  | some _ => 0

def altRow (T N : ℕ) (y : J → ℝ) (b : ℝ) (z : Kind J Bool) :=
  tensor (trial (chance (altOdds N y z)) (altBias b z)) T

theorem alt_bias_bound (J : Type) (hb : 0 ≤ b) (hb' : b ≤ 1) (z : Kind J Bool) :
    |altBias b z| ≤ 1 := by
  rcases z with ⟨_|j,v⟩
  · exact (sign_abs hb v).le.trans hb'
  · exact (abs_zero : |(0:ℝ)| = 0).le.trans zero_le_one

theorem alt_law (T N : ℕ) (hy : ∀ j, 0 ≤ y j) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (z : Kind J Bool) : Law (altRow T N y b z) := by
  have hu : 0 ≤ altOdds N y z := assign_nonneg hy (fun _ => by positivity) z
  exact tensor_law (trial_law (chance_bounds hu).1 (chance_bounds hu).2.le
    (alt_bias_bound J hb hb' z)) _

theorem alt_total (hN : 0 < N) (hy : ∀ j, 1/(N:ℝ) ≤ y j)
    (θ : Fin N → Kind J Bool) : 1 ≤ ∑ i, altOdds N y (θ i) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hu (z : Kind J Bool) : 1/(N:ℝ) ≤ altOdds N y z := by
    rcases z with ⟨_|j,k⟩
    · exact le_rfl
    · exact hy j
  calc
    (1:ℝ) = ∑ _i : Fin N, 1/(N:ℝ) := by
      rw [Finset.sum_const,Finset.card_fin,nsmul_eq_mul]
      field_simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => hu (θ i)

theorem alt_signal (hN : 0 < N) (he : 0 < ε) (hy : ∀ j, 1/(N:ℝ) ≤ y j)
    {θ : Fin N → Kind J Bool} (hc : ¬costly y θ) :
    ε * (∑ i, altOdds N y (θ i)) ≤ ∑ i, altOdds N y (θ i)*|altBias (2*ε) (θ i)| := by
  have heq (z : Kind J Bool) :
      altOdds N y z * |altBias (2*ε) z| = 2*ε*(altOdds N y z - price y z) := by
    rcases z with ⟨_|j,k⟩
    · simp only [altBias,altOdds,price,assign,sign_abs (show 0 ≤ 2*ε by positivity),sub_zero]
      ring
    · simp [altBias,altOdds,price,assign]
  simp_rw [heq,← Finset.mul_sum,Finset.sum_sub_distrib]
  have hcost : (∑ i, price y (θ i)) ≤ 1/2 := le_of_not_gt hc
  have ht := alt_total hN hy θ
  nlinarith only [hcost,ht,he]

variable [Fintype J] {β : J → ℝ} {ρ : Fin T → J → ℝ} {D : Line T} {G : Grid N T → ℝ}

theorem alt_mixture (hN : 0 < N) (T : ℕ) (b : ℝ) (y β : J → ℝ) :
    mixture (outer (maskLaw β) coin) (altRow T N y b) =
      Line.blend y β (actual T (1/((N:ℝ)+1)) b) := by
  have hf (j : J) (v : Bool) : altRow T N y b (some j,v) = Line.maskPath T (y j) := rfl
  rw [kind_blend coin_law hf,actual_mixture]
  simp only [altRow,altOdds,altBias,assign,unit_chance hN]

/-- An unconditional power guarantee for the exact row mixture used in
the row-distance comparison. -/
theorem Handles.sparse_power (hG : Handles D s ε G)
    (hN : 0 < N) (he : 0 < ε) (he' : ε ≤ 1/4)
    (ha : D.Allowed (1/((N:ℝ)+1)) y β ρ)
    (hy : ∀ j, 1/(N:ℝ) ≤ y j)
    (hpay : (N:ℝ) * (∑ j, β j*y j) ≤ 1/100)
    (hlev : ∃ A : Finset ℝ, A.card < s ∧ ∀ j, 0 < β j → y j ∈ A) :
    13/20 - 1/50 ≤ accept (tensor (Line.blend y β (actual T (1/((N:ℝ)+1)) (2*ε))) N) G := by
  have hpos : 0 < (N:ℝ) := by exact_mod_cast hN
  have hb : 0 ≤ 2*ε := by positivity
  have hb' : 2*ε ≤ 1 := by linarith only [he']
  have hy₀ (j) := (ha.odds j).le
  have hcap : (N:ℝ) * (1/(N:ℝ)) ≤ 3/2 := by
    rw [mul_one_div,div_self hpos.ne']
    norm_num
  rw [← alt_mixture hN]
  refine lower_average (law_outer (mask_law ha.nonneg ha.mass) coin_law)
    (alt_law T N hy₀ hb hb') hG.bounded (costly_bound coin_law hy₀ ha.nonneg ha.mass hpay) ?_
  intro θ hθ hc
  have hlo : 1/2 ≤ ∑ i, altOdds N y (θ i) :=
    le_trans (by norm_num) (alt_total hN hy θ)
  have hgood := assignment_good (l := fun _ : Bool => 1/(N:ℝ)) hy₀ ha.nonneg hlev
    (by positivity) hcap (fun _ => Or.inr rfl) hθ hc hlo
  exact hG.power _ _ hgood (fun i => alt_bias_bound J hb hb' (θ i)) (alt_signal hN he hy hc)

end Joint.Stage.Draw

#print axioms Joint.Stage.Draw.alt_signal
#print axioms Joint.Stage.Draw.alt_mixture
#print axioms Joint.Stage.Draw.Handles.sparse_power
