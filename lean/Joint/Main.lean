module

public import Joint.Impossibility
public import Joint.Protocol
public import Joint.Risk
public import Joint.Allocation

@[expose] public section

/-!
# The joint sample boundary

The tests here are real-valued scores on the three finite strings.
Soundness maximizes over all public-archive-indexed reports at each fixed
null. The formula and the sample constraints appear without parameters
for hidden laws, losses, idealized sample sizes or asymptotic conventions.
-/
noncomputable section
namespace Joint
open Online Model Budget

variable {n h m t : ℕ} {ε : ℝ}

/-- One of the two regular score checks suffices at the indicated budget. -/
theorem joint_upper (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/4)
    (hF : 10^8 ≤ score n h m t ε) : Feasible n h m t ε := by
  obtain ⟨k,v,hk,hv,hbud,hs⟩ := allocation hn he he' hF
  apply protocol (f := fun x : Fin k → Obs (Fin n) => checkScore (learn x) (v := v))
    (fun x => test_checkScore (learn x) v) (fun _ hp x => null_checkScore hp (learn x) v) _ hbud
  intro p q hp hq hd
  have hl := energy_bound hp hq hk he hd
  rw [Fintype.card_fin] at hl
  obtain ⟨h₁,h₂,h₃⟩ := hs _ hl
  apply honest hp hq hk hv he hd h₁ h₂
  rwa [Fintype.card_fin]

/-- Two absolute constants work for the entire original fixed-budget problem. -/
theorem joint_boundary (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/4) :
    (score n h m t ε ≤ 1/10^14 → ¬ Feasible n h m t ε) ∧
    (10^8 ≤ score n h m t ε → Feasible n h m t ε) :=
  ⟨joint_lower hn he he',joint_upper hn he he'⟩

/-- Quantified version, with all three per-source budgets and variable accuracy. -/
theorem absolute_constants :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧
      ∀ (n h m t : ℕ) (ε : ℝ), 2 ≤ n → 0 < ε → ε ≤ 1/4 →
      (score n h m t ε ≤ c → ¬ Feasible n h m t ε) ∧
      (C ≤ score n h m t ε → Feasible n h m t ε) :=
  ⟨1/10^14,10^8,by norm_num,by norm_num,
    fun _ _ _ _ _ hn he he' => joint_boundary hn he he'⟩
end Joint
#print axioms Joint.joint_upper
#print axioms Joint.joint_boundary
#print axioms Joint.absolute_constants
