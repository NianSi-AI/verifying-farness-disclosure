module

public import Joint.RowCompare

@[expose] public section

/-!
# Exposure until the first informative hit

A late private report carries no information on the missing subtype.
In estimating the posterior of this subtype we count the trials in
all early columns and all trusted columns, with no multiplicities.
-/
noncomputable section
namespace Joint.Stage.Rows
open Online

variable {T r : ℕ} {c b : ℝ}

def missing (b : ℝ) := b^2/(1+b^2)
def inflated (c b : ℝ) := (1+b^2)*c
def switchProb (b : ℝ) := 2*b^2/(1+b^2)

theorem missing_range (hb : b ≤ 1/2) (hb₀ : 0 ≤ b) :
    0 ≤ missing b ∧ missing b ≤ 1/5 := by
  refine ⟨by unfold missing; positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith only [hb,hb₀]

theorem switch_range (hb : b ≤ 1/2) (hb₀ : 0 ≤ b) :
    0 ≤ switchProb b ∧ switchProb b ≤ 1 := by
  unfold switchProb
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith only [hb,hb₀]

namespace Line
variable (D : Line T)
def watch (i : Fin T) := D.early i || D.auth i

theorem watch_initial (i : Fin T) (he : D.early i = true) (x : Trace T) :
    watched D.watch i.val x = seen i.val x := by
  apply Finset.sum_congr rfl
  intro j hj
  have h := D.initial j i (mem_past.mp hj) he
  simp [watch,h]

theorem occasions_mono (f : Fin T → Bool) : Monotone (occasions f) := by
  intro i j h
  apply Finset.sum_le_sum_of_subset
  exact fun k hk => mem_past.mpr ((mem_past.mp hk).trans_le h)

theorem occasions_le (f : Fin T → Bool) (h : r ≤ T) : occasions f r ≤ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    let i : Fin T := ⟨r,h⟩
    change occasions f (i.val+1) ≤ r+1
    rw [occasions_step]
    exact Nat.add_le_add (ih (Nat.le_of_succ_le h)) (by split <;> omega)

theorem occasions_initial (i : Fin T) (he : D.early i = true) :
    occasions D.watch (i.val+1) = i.val+1 := by
  have aux (r : ℕ) (hr : r ≤ i.val+1) : occasions D.watch r = r := by
    induction r with
    | zero => simp
    | succ r ih =>
      let j : Fin T := ⟨r,hr.trans i.isLt⟩
      have hj : j ≤ i := Nat.le_of_succ_le_succ hr
      have hj' : D.early j = true := by
        rcases lt_or_eq_of_le hj with h|h
        · exact D.initial j i h he
        · rwa [h]
      change occasions D.watch (j.val+1) = _
      rw [occasions_step,ih (Nat.le_of_succ_le hr)]
      simp [watch,hj']
  exact aux _ le_rfl

/-- Numerical assumptions for the missing-versus-inflated prior.
The all-late case uses no such prior. -/
structure Small (c b : ℝ) : Prop where
  hc : 0 < c
  hc' : c ≤ 1/100
  hb : 0 < b
  hb' : b ≤ 1/2
  rare : (occasions D.watch T:ℝ)*c ≤ 1/100

namespace Small
variable {D} (h : D.Small c b)
include h

theorem low : c < 1 := by linarith only [h.hc']
theorem weak : |b| < 1 := by rw [abs_of_pos h.hb]; linarith only [h.hb']
theorem bound : b^2 ≤ 1/4 := by nlinarith only [h.hb,h.hb']
theorem inflate : 0 < inflated c b ∧ inflated c b ≤ 2*c ∧ inflated c b < 1 := by
  have hc := h.hc
  have h₂ := mul_le_mul_of_nonneg_right h.bound hc.le
  unfold inflated
  exact ⟨by positivity, by linarith only [hc,h₂],by linarith only [hc,h₂,h.hc']⟩

theorem rare_prefix (hr : r ≤ T) :
    (occasions D.watch r:ℝ)*c ≤ 1/100 := by
  apply le_trans _ h.rare
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast occasions_mono D.watch hr) h.hc.le

theorem early_small (i : Fin T) (he : D.early i = true) :
    ((i.val:ℝ)+1)*c ≤ 1/100 := by
  simpa only [D.occasions_initial i he,Nat.cast_add,Nat.cast_one] using
    h.rare_prefix (show i.val+1 ≤ T from i.isLt)

end Small

def remain (c b : ℝ) (i : Fin T) (p : ℝ) :=
  if D.auth i then p-(p-missing b)*inflated c b
  else if D.early i then p*(1-c)
  else p

def emptyMass (c b : ℝ) : ℕ → ℝ
  | 0 => 1
  | r+1 => if hi : r < T then D.remain c b ⟨r,hi⟩ (emptyMass c b r) else 1

@[simp] theorem empty_start (c b : ℝ) : D.emptyMass c b 0 = 1 := by simp [emptyMass]
theorem empty_next (c b : ℝ) (i : Fin T) :
    D.emptyMass c b (i.val+1) = D.remain c b i (D.emptyMass c b i.val) := by
  rw [emptyMass,dite_eq_left i.isLt]

variable {D}
namespace Small
variable (h : D.Small c b)
include h

theorem empty_bounds (hr : r ≤ T) :
    1-2*((occasions D.watch r:ℝ)*c) ≤ D.emptyMass c b r ∧ D.emptyMass c b r ≤ 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    let i : Fin T := ⟨r,hr⟩
    have hh := Nat.le_of_succ_le hr
    obtain ⟨hlo,hup⟩ := ih hh
    have hl : 98/100 ≤ D.emptyMass c b i.val := by
      linarith only [h.rare_prefix hh,hlo]
    have hz := missing_range h.hb' h.hb.le
    have h₀ : 0 ≤ D.emptyMass c b i.val - missing b := by linarith only [hl,hz.2]
    have h₁ : D.emptyMass c b i.val - missing b ≤ 1 := by linarith only [hz.1,hup]
    have h₂ := mul_le_of_le_one_left h.inflate.1.le h₁
    have h₃ := mul_nonneg h₀ h.inflate.1.le
    have h₄ := mul_le_of_le_one_left h.hc.le hup
    have h₅ := mul_nonneg (show 0 ≤ D.emptyMass c b i.val by linarith only [hl]) h.hc.le
    change 1-2*((occasions D.watch (i.val+1):ℝ)*c) ≤ D.emptyMass c b (i.val+1) ∧
      D.emptyMass c b (i.val+1) ≤ 1
    rw [empty_next,occasions_step]
    cases ht : D.auth i <;> cases he : D.early i <;>
      simp [remain,watch,ht,he] <;> constructor <;>
      linarith only [hlo,hup,h₂,h₃,h₄,h₅,h.inflate.2,h.hc]

theorem empty_large (hr : r ≤ T) : 98/100 ≤ D.emptyMass c b r := by
  linarith only [(h.empty_bounds hr).1,h.rare_prefix hr]

end Small
end Line
end Joint.Stage.Rows
#print axioms Joint.Stage.Rows.Line.Small.empty_bounds
