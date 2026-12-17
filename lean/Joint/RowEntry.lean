module

public import Joint.RowGap

@[expose] public section

/-!
# The one-column observation

The hit chance is c. The sign at a hit has mean b. The point mass
at the empty outcome is included (c=0). Conditional on exactly one
hit in a column of independent rows the weights are proportional to
the odds of a hit in each row.
-/
noncomputable section
namespace Joint.Stage.Rows
open Online
abbrev Entry := Option Bool

def hits : Entry → ℕ
  | none => 0
  | some _ => 1

def endpoint : Entry → ℝ
  | none => 0
  | some true => 1
  | some false => -1

def trial (c b : ℝ) : Entry → ℝ
  | none => 1-c
  | some true => c*(1+b)/2
  | some false => c*(1-b)/2

def chance (u : ℝ) := u/(1+u)
def fair (c : ℝ) := trial c 0

variable {c b : ℝ}

theorem chance_bounds {u : ℝ} (hu : 0 ≤ u) : 0 ≤ chance u ∧ chance u < 1 := by
  unfold chance
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem chance_pos {u : ℝ} (h : 0 < u) : 0 < chance u := by
  unfold chance
  positivity

theorem odds_empty {u : ℝ} (h : 0 ≤ u) : 1-chance u = 1/(1+u) := by
  unfold chance
  field_simp
  ring

theorem trial_law (hc : 0 ≤ c) (hc' : c ≤ 1) (hb : |b| ≤ 1) :
    Law (trial c b) := by
  have ⟨hb₁,hb₂⟩ := abs_le.mp hb
  refine ⟨?_,?_⟩
  · rintro (_|(_|_)) <;> simp only [trial] <;>
      nlinarith only [hc,hc',hb₁,hb₂]
  · convert hasSum_fintype (trial c b) using 1
    simp only [Fintype.sum_option,Fintype.sum_bool,trial]
    ring

theorem trial_pos (hc : 0 < c) (hc' : c < 1) (hb : |b| < 1) :
    ∀ z, 0 < trial c b z := by
  have ⟨hb₁,hb₂⟩ := abs_lt.mp hb
  rintro (_|(_|_)) <;> simp only [trial] <;> nlinarith only [hc,hc',hb₁,hb₂]

theorem fair_law (hc : 0 ≤ c) (hc' : c ≤ 1) : Law (fair c) :=
  trial_law hc hc' (by norm_num : |(0:ℝ)| ≤ 1)

theorem fair_pos (hc : 0 < c) (hc' : c < 1) : ∀ z, 0 < fair c z :=
  trial_pos hc hc' (by norm_num : |(0:ℝ)| < 1)

theorem trial_density (c b : ℝ) (z : Entry) :
    trial c b z = fair c z * (1+b * endpoint z) := by
  rcases z with _|(_|_) <;> simp [fair,trial,endpoint] <;> ring

theorem fair_hit (c : ℝ) (x : Bool) : fair c (some x) = c/2 := by
  cases x <;> simp [fair,trial]

theorem trial_mean (c b : ℝ) (f : Entry → ℝ) :
    accept (trial c b) f =
      (1-c)*f none+c*(1+b)/2*f (some true)+c*(1-b)/2*f (some false) := by
  simp only [accept,tsum_fintype,Fintype.sum_option,Fintype.sum_bool,trial]
  ring

theorem trial_hit (c b : ℝ) (f : ℕ → ℝ) :
    accept (trial c b) (fun z => f (hits z)) = (1-c)*f 0 + c*f 1 := by
  rw [trial_mean]
  simp only [hits]
  ring

theorem sign_charge (hc : 0 ≤ c) (b : ℝ) :
    Charge (fun z => trial c b z - fair c z) (fair c) (c*b^2) := by
  let w : Entry → ℝ := fun z => if z = none then 0 else c*b^2/2
  refine ⟨w,fun z => by unfold w; split <;> positivity, (hasSum_fintype _).summable, ?_,?_⟩
  · rw [tsum_fintype,Fintype.sum_option,Fintype.sum_bool]
    simp [w]
  · rintro (_|(_|_)) <;> simp [w,trial,fair] <;> apply le_of_eq <;> ring

theorem no_charge (p : Entry → ℝ) :
    Charge (fun z => p z - p z) p 0 := by
  refine ⟨fun _ => 0, fun _ => le_rfl,(hasSum_fintype _).summable,by simp,fun z => ?_⟩
  simp

end Joint.Stage.Rows
