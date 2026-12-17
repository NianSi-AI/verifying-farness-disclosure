module

public import Joint.DrawAverage

@[expose] public section

/-!
# Laws of the genuine and simulated rows

The genuine light law is a mixture over a single independent fair sign
per row. In the simulation the binary subtype and the table of routing
selectors are sampled before running the row policy.
-/

noncomputable section
namespace Joint.Stage.Draw
open Online Rows Decision
open scoped Classical
variable {T N : ℕ} {c b : ℝ} {D : Line T}

theorem actual_law (T : ℕ) (hc : 0 ≤ c) (hc' : c ≤ 1) (hb : |b| < 1) :
    Law (actual T c b) := by
  rw [← genuine_product T c hb]
  exact (honest_valid hc hc' hb).law

def coin (_ : Bool) : ℝ := 1/2

theorem coin_law : Law coin := by
  refine ⟨fun _ => by norm_num [coin],?_⟩
  convert hasSum_fintype coin using 1
  norm_num [coin,Fintype.sum_bool]

def signOf (b : ℝ) (v : Bool) : ℝ := if v then b else -b

theorem sign_abs (hb : 0 ≤ b) (v : Bool) : |signOf b v| = b := by
  cases v <;> simp [signOf,abs_of_nonneg hb]

theorem actual_mixture (T : ℕ) (c b : ℝ) :
    actual T c b = mixture coin (fun v => tensor (trial c (signOf b v)) T) := by
  funext x
  simp only [actual,mixture,accept,tsum_fintype,Fintype.sum_bool,coin,signOf,
    ite_true,Bool.false_eq_true,ite_false]
  ring

theorem unit_chance (hN : 0 < N) :
    chance (1/(N:ℝ)) = 1/((N:ℝ)+1) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  unfold chance
  field_simp

theorem unit_rate (hN : 0 < N) :
    0 < 1/((N:ℝ)+1) ∧ 1/((N:ℝ)+1) < 1 := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith only [hp])⟩

variable {J : Type} [Fintype J] {y β : J → ℝ} {ρ : Fin T → J → ℝ}

theorem simulated_law (hs : D.Small c b) (hy : ∀ j, 0 ≤ y j) (hr : D.Routing ρ) :
    Law (D.simulated c b y ρ) := by
  apply law_mixture hs.subtype_law
  intro v
  apply law_mixture (hs.lottery_law hr)
  intro s
  exact (hs.policy_auth hy v s).1.law

theorem genuine_blend_law (ha : D.Allowed c y β ρ) (hs : D.Small c b) :
    Law (Line.blend y β (actual T c b)) :=
  ha.blend_law (actual_law T hs.hc.le hs.low.le hs.weak)

theorem simulated_blend_law (ha : D.Allowed c y β ρ) (hs : D.Small c b) :
    Law (Line.blend y β (D.simulated c b y ρ)) :=
  ha.blend_law (simulated_law hs (fun j => (ha.odds j).le) ha.routing)

end Joint.Stage.Draw

#print axioms Joint.Stage.Draw.actual_law
#print axioms Joint.Stage.Draw.simulated_law
#print axioms Joint.Stage.Draw.genuine_blend_law
#print axioms Joint.Stage.Draw.simulated_blend_law
