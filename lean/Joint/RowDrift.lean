module

public import Joint.RowCount

@[expose] public section

/-!
# Energy of the hidden sign

At a single hit the squared posterior is exactly the squared bias.
Subtracting this contribution from the global drift estimate leaves
a quadratic rather than a linear cost in the expected count.
-/
noncomputable section
namespace Joint.Stage.Rows
open Online
variable {c b a : ℝ} {T r : ℕ}

theorem post_initial (hb : |b| < 1) (hr : r ≤ T) (x : Trace T) :
    (seen r x = 0 → posterior b r x = 0) ∧
    (seen r x = 1 → posterior b r x = b ∨ posterior b r x = -b) := by
  induction r with
  | zero => simp
  | succ r ih =>
    let i : Fin T := ⟨r,hr⟩
    obtain ⟨h₀,h₁⟩ := ih (Nat.le_of_succ_le hr)
    change (seen (i.val+1) x = 0 → posterior b (i.val+1) x = 0) ∧
      (seen (i.val+1) x = 1 → posterior b (i.val+1) x = b ∨ posterior b (i.val+1) x = -b)
    rw [seen_step,post_step hb]
    rcases x i with _|(_|_)
    · simpa [revise,endpoint,hits] using And.intro h₀ h₁
    · simp [hits,revise,endpoint]
      intro h
      rw [show posterior b i.val x = 0 from h₀ h]
      simp
    · simp [hits,revise,endpoint]
      intro h
      rw [show posterior b i.val x = 0 from h₀ h]
      simp

theorem one_drift (hc : 0 ≤ c) (ha : |a| ≤ 1) (hb : |b| < 1) :
    accept (trial c (b*a)) (fun z => (revise a b z)^2) ≤ a^2+c*b^2 := by
  have hl : |b*a| < 1 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) ha) hb
  have h₁ : 0 < 1+b*a := by linarith only [(abs_lt.mp hl).1]
  have h₂ : 0 < 1-b*a := by linarith only [(abs_lt.mp hl).2]
  have he : accept (trial c (b*a)) (fun z => (revise a b z)^2) =
      a^2+c*b^2*((1-a^2)^2/((1+b*a)*(1-b*a))) := by
    rw [trial_mean]
    simp only [revise,endpoint,mul_zero,mul_neg,mul_one,add_zero,div_one,←sub_eq_add_neg]
    rw [mul_comm b a] at h₁ h₂ ⊢
    field_simp [h₁.ne',h₂.ne']
    ring
  have ha' : a^2 ≤ 1 := by nlinarith only [sq_abs a,ha,abs_nonneg a]
  have hb' : b^2 ≤ 1 := by nlinarith only [sq_abs b,hb,abs_nonneg b]
  rw [he]
  have hr : (1-a^2)^2/((1+b*a)*(1-b*a)) ≤ 1 := by
    rw [div_le_one (mul_pos h₁ h₂)]
    linarith only [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr ha'),
      mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hb')]
  exact add_le_add_right (mul_le_of_le_one_right (by positivity) hr) _

theorem posterior_second (hc : 0 ≤ c) (hc' : c ≤ 1) (hb : |b| < 1)
    (hr : r ≤ T) :
    accept (product (honest T c b)) (fun x => (posterior b r x)^2) ≤ b^2*(r*c) := by
  have ha : Valid (honest T c b) := honest_valid hc hc' hb
  induction r with
  | zero => simp [Decision.accept_const ha.law]
  | succ r ih =>
    let i : Fin T := ⟨r,hr⟩
    have he : Before i.val (fun x : Trace T => fun z => (revise (posterior b i.val x) b z)^2) := by
      intro x y e
      dsimp only
      rw [posterior_before _ _ x y e]
    change accept _ (fun x => (posterior b (i.val+1) x)^2) ≤ _
    simp_rw [post_step hb]
    rw [ha.step i _ he]
    refine (Decision.accept_mono ha.law (fun x => one_drift hc
      (posterior_bound hb i.val x) hb)).trans ?_
    rw [avg_add,Decision.accept_const ha.law]
    dsimp only [i]
    push_cast
    linarith only [ih (Nat.le_of_succ_le hr)]

def residual (b : ℝ) (r : ℕ) (x : Trace T) :=
  if 2 ≤ seen r x then (posterior b r x)^2 else 0

theorem residual_point (hb : |b| < 1) (hr : r ≤ T) (x : Trace T) :
    residual b r x ≤ (posterior b r x)^2 - b^2*(seen r x) + b^2 * factorial (seen r x) := by
  unfold residual factorial
  obtain ⟨h₀,h₁⟩ := post_initial hb hr x
  by_cases h : 2 ≤ seen r x
  · rw [ite_eq_left h]
    have hh : 2 ≤ (seen r x:ℝ) := by exact_mod_cast h
    linarith only [mul_nonneg (sq_nonneg b)
      (mul_nonneg (Nat.cast_nonneg (seen r x)) (sub_nonneg.mpr hh))]
  · rw [ite_eq_right h]
    have : seen r x = 0 ∨ seen r x = 1 := by omega
    rcases this with h|h
    · simp [h,h₀ h]
    · rcases h₁ h with he|he <;> simp [h,he]

theorem residual_second (hc : 0 ≤ c) (hc' : c ≤ 1) (hb : |b| < 1)
    (hr : r ≤ T) :
    accept (product (honest T c b)) (residual b r) ≤ b^2*(r*c)^2 := by
  have ha : Valid (honest T c b) := honest_valid hc hc' hb
  refine (Decision.accept_mono ha.law (residual_point hb hr)).trans ?_
  rw [avg_add,avg_sub,avg_scale,avg_scale,count_mean ha (honest_rate T c b) hr]
  linarith only [posterior_second hc hc' hb hr,
    mul_le_mul_of_nonneg_left (count_second ha (honest_rate T c b) hr) (sq_nonneg b)]

end Joint.Stage.Rows
#print axioms Joint.Stage.Rows.residual_second
