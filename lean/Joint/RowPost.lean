module

public import Joint.RowEntry
public import Joint.RowTime

@[expose] public section

/-!
# The latent fair sign and its predictive probabilities

Conditional probabilities for an arbitrary prefix are computed from
two strictly positive products with the hit probabilities removed.
-/
noncomputable section
namespace Joint.Stage.Rows
open Online

variable {T : ℕ} {c b a : ℝ}
abbrev Trace (T : ℕ) := Path Entry T

def tilt (b : ℝ) (r : ℕ) (x : Trace T) :=
  ∏ i ∈ past T r, (1+b*endpoint (x i))

def posterior (b : ℝ) (r : ℕ) (x : Trace T) :=
  (tilt b r x - tilt (-b) r x) / (tilt b r x + tilt (-b) r x)

def revise (a b : ℝ) (z : Entry) :=
  (a+b*endpoint z)/(1+b*a*endpoint z)

def honest (T : ℕ) (c b : ℝ) : Kernel Entry T :=
  fun i x => trial c (b * posterior b i.val x)

def actual (T : ℕ) (c b : ℝ) (x : Trace T) :=
  (tensor (trial c b) T x + tensor (trial c (-b)) T x)/2

variable {r : ℕ} {x : Trace T}

theorem tilt_pos (hb : |b| < 1) (r : ℕ) (x : Trace T) : 0 < tilt b r x := by
  apply Finset.prod_pos
  intro i _
  have ⟨h₁,h₂⟩ := abs_lt.mp hb
  rcases x i with _|(_|_) <;> simp only [endpoint] <;> linarith

theorem tilt_before (b : ℝ) (r : ℕ) : Before r (tilt (T := T) b r) := by
  intro x y e
  apply Finset.prod_congr rfl
  intro i hi
  rw [e _ (mem_past.mp hi)]

theorem posterior_before (b : ℝ) (r : ℕ) : Before r (posterior (T := T) b r) := by
  intro x y e
  unfold posterior
  rw [tilt_before _ _ x y e,tilt_before _ _ x y e]

theorem posterior_bound (hb : |b| < 1) (r : ℕ) (x : Trace T) :
    |posterior b r x| ≤ 1 := by
  have hp := tilt_pos hb r x
  have hm := tilt_pos (by rwa [abs_neg] : |-b| < 1) r x
  unfold posterior
  rw [abs_div,abs_of_pos (add_pos hp hm),div_le_one (add_pos hp hm),abs_le]
  constructor <;> linarith

theorem post_bias (hb : |b| < 1) (r : ℕ) (x : Trace T) :
    |b * posterior b r x| < 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (posterior_bound hb r x)).trans_lt hb

@[simp] theorem post_start (b : ℝ) (x : Trace T) : posterior b 0 x = 0 := by
  simp [posterior,tilt]

theorem honest_valid (hc : 0 ≤ c) (hc' : c ≤ 1) (hb : |b| < 1) :
    Valid (honest T c b) := by
  refine ⟨?_,fun i x => trial_law hc hc' (post_bias hb _ _).le⟩
  intro i x y e
  unfold honest
  rw [posterior_before _ _ x y e]

theorem honest_pos (hc : 0 < c) (hc' : c < 1) (hb : |b| < 1) :
    ∀ i x z, 0 < honest T c b i x z :=
  fun i x => trial_pos hc hc' (post_bias hb i.val x)

theorem tilt_step (b : ℝ) (i : Fin T) (x : Trace T) :
    tilt b (i.val+1) x = tilt b i.val x * (1+b*endpoint (x i)) := prod_step _ _

theorem post_step (hb : |b| < 1) (i : Fin T) (x : Trace T) :
    posterior b (i.val+1) x = revise (posterior b i.val x) b (x i) := by
  have hp := tilt_pos hb i.val x
  have hm := tilt_pos (by rwa [abs_neg] : |-b| < 1) i.val x
  have hh : 0 < tilt b i.val x+tilt (-b) i.val x := add_pos hp hm
  have haux (s t y : ℝ) (h : 0 < s+t) :
      (s*(1+b*y) - t*(1+ -b*y))/(s*(1+b*y) + t*(1+ -b*y)) =
      ((s-t)/(s+t)+b*y)/(1+b*((s-t)/(s+t))*y) := by
    symm
    rw [← mul_div_mul_left _ _ h.ne']
    congr 1 <;> field_simp <;> ring
  unfold posterior revise
  rw [tilt_step, tilt_step]
  exact haux _ _ _ hh

theorem genuine_product (T : ℕ) (c : ℝ) (hb : |b| < 1) :
    product (honest T c b) = actual T c b := by
  funext x
  have aux (r : ℕ) (hr : r ≤ T) :
      run (honest T c b) r x =
        run (repeated T (fair c)) r x * ((tilt b r x + tilt (-b) r x)/2) := by
    induction r with
    | zero => norm_num [tilt]
    | succ r ih =>
      let i : Fin T := ⟨r,hr⟩
      change run _ (i.val+1) _ = run _ (i.val+1) _ * ((tilt _ (i.val+1) _ + tilt _ (i.val+1) _)/2)
      rw [run_step,run_step,tilt_step,tilt_step,ih (Nat.le_of_succ_le hr)]
      simp only [honest,repeated,trial_density c (b * _),posterior]
      have hh := add_pos (tilt_pos hb r x)
        (tilt_pos (by rwa [abs_neg] : |-b| < 1) r x)
      change 0 < tilt b i.val x+tilt (-b) i.val x at hh
      dsimp [i] at *
      field_simp
      ring
  have ht (u : ℝ) :
      tensor (trial c u) T x = tensor (fair c) T x * tilt u T x := by
    simp only [tensor,tilt,past_end,trial_density c u,Finset.prod_mul_distrib]
  have h := aux T le_rfl
  rw [run_end,run_end,repeated_value] at h
  rw [h,actual,ht,ht]
  ring

end Joint.Stage.Rows
#print axioms Joint.Stage.Rows.genuine_product
