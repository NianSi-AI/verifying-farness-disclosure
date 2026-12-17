module

public import Joint.MarkEnvelope

@[expose] public section

/-!
# Switching at any length, including a deterministic latent mark

A zero-likelihood prefix is never used to define a genuine posterior.
We can work on supported prefixes, or use the algebraic cancellation
without any positivity assumption on that prefix.
-/

noncomputable section
namespace Joint.Stage.Marks

variable {b : ℝ} {x y : List ℝ}

/-- Probability of keeping the current reporting rule. -/
def keep (b : ℝ) (x y : List ℝ) : ℝ :=
  (even (x ++ y) * F b x.length) / (even x * F b (x.length + y.length))

def change (b : ℝ) (x y : List ℝ) : ℝ := 1 - keep b x y

theorem append_allowed (hx : Allowed b x) (hy : Allowed b y) : Allowed b (x ++ y) := by
  intro a ha
  rcases List.mem_append.mp ha with h|h
  · exact hx a h
  · exact hy a h

theorem keep_range (h : 0 ≤ b) (h' : b ≤ 1) (hx : Allowed b x) (hy : Allowed b y) :
    0 ≤ keep b x y ∧ keep b x y ≤ 1 := by
  have h₁ := mul_nonneg (even_nonneg h' (append_allowed hx hy)) (F_pos h h' x.length).le
  have h₂ := mul_nonneg (even_nonneg h' hx) (F_pos h h' (x.length+y.length)).le
  refine ⟨div_nonneg h₁ h₂, ?_⟩
  unfold keep
  rcases h₂.eq_or_lt with h₀|hp
  · rw [←h₀,div_zero]
    exact zero_le_one
  · exact (div_le_one hp).mpr (joint_envelope h h' hx hy)

theorem change_range (h : 0 ≤ b) (h' : b ≤ 1) (hx : Allowed b x) (hy : Allowed b y) :
    0 ≤ change b x y ∧ change b x y ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := keep_range h h' hx hy
  exact ⟨sub_nonneg.mpr h₂,sub_le_self _ h₁⟩

theorem survival (h : 0 ≤ b) (h' : b ≤ 1) (hx : Allowed b x) (hy : Allowed b y) :
    (1-change b x y) * (even x * F b (x.length + y.length)) =
      even (x ++ y) * F b x.length := by
  rw [change,sub_sub_cancel,keep]
  by_cases hd : even x * F b (x.length+y.length) = 0
  · have hi := joint_envelope h h' hx hy
    rw [hd] at hi
    rw [hd,mul_zero]
    exact le_antisymm
      (mul_nonneg (even_nonneg h' (append_allowed hx hy)) (F_pos h h' _).le) hi
  · exact div_mul_cancel₀ _ hd

theorem keep_empty (h : 0 ≤ b) (h' : b ≤ 1) (hx : 0 < even x) :
    change b x [] = 0 := by
  have hh := mul_pos hx (F_pos h h' x.length)
  simp [change,keep,div_self hh.ne']

theorem keep_first (a b : ℝ) : change b [] [a] = 0 := by
  simp only [change,keep,List.nil_append,List.length_nil,List.length_cons,Nat.zero_add,
    even,pos,neg,List.map_nil,List.map_cons,List.prod_cons,List.prod_nil,F]
  norm_num

theorem deficit (h : 0 ≤ b) (h' : b ≤ 1) (hy : Allowed b y) :
    F b y.length - even y ≤ (y.length : ℝ) * ((y.length : ℝ) - 1) * b^2 * F b y.length := by
  induction y with
  | nil => norm_num [even,pos,neg]
  | cons a y ih =>
    have ha := hy a (by simp)
    have hy' : Allowed b y := fun c hc => hy c (List.mem_cons_of_mem a hc)
    have h₁ : -(a * odd y) ≤ b * O b y.length := by
      apply le_trans (neg_le_abs _)
      rw [abs_mul]
      exact mul_le_mul ha (bounds h h' hy').2 (abs_nonneg _) h
    have h₂ := mul_le_mul_of_nonneg_left (O_le h h' y.length) h
    have h₃ := mul_nonneg h (O_nonneg h h' y.length)
    have h₄ := mul_nonneg
      (show 0 ≤ ((y.length:ℝ)+1) * (y.length:ℝ) * b^2 by positivity) h₃
    rw [List.length_cons,Nat.cast_succ,F_succ,even_cons]
    linarith only [ih hy',h₁,h₂,h₄]

/-- A polynomial bound from the actual collision count. -/
theorem change_le (h : 0 ≤ b) (h' : b ≤ 1) (hx : Allowed b x) (hy : Allowed b y)
    (he : 0 < even x) :
    change b x y ≤ ((y.length:ℝ) * ((y.length:ℝ)-1) +
       2*(x.length:ℝ)*y.length) * b^2 := by
  have hfx := F_pos h h' x.length
  have hfy := F_pos h h' y.length
  have hox := O_nonneg h h' x.length
  have hoy := O_nonneg h h' y.length
  have ha : -(odd x * odd y * F b x.length) ≤ even x * O b x.length * O b y.length := by
    calc
      _ ≤ |odd x * odd y * F b x.length| := neg_le_abs _
      _ = |odd x| * F b x.length * |odd y| := by
        rw [abs_mul,abs_mul,abs_of_pos hfx]
        ring
      _ ≤ _ := mul_le_mul (posterior_envelope h' hx) (bounds h h' hy).2 (abs_nonneg _)
        (mul_nonneg he.le hox)
  have hb := mul_le_mul_of_nonneg_left (deficit h h' hy) (mul_pos he hfx).le
  have hc := mul_le_mul_of_nonneg_left
    (mul_le_mul (O_le h h' x.length) (O_le h h' y.length) hoy
      (hox.trans (O_le h h' x.length))) he.le
  have hd : 0 ≤ (y.length:ℝ) * ((y.length:ℝ)-1) := by
    by_cases hy₀ : y.length = 0
    · simp [hy₀]
    have h₁ : (1:ℝ) ≤ y.length := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hy₀
    exact mul_nonneg (by positivity) (sub_nonneg.mpr h₁)
  have hh := mul_nonneg
    (show 0 ≤ ((y.length:ℝ) * ((y.length:ℝ)-1) + 2*(x.length:ℝ)*y.length) * b^2
      from mul_nonneg (add_nonneg hd (by positivity)) (sq_nonneg _))
    (mul_nonneg he.le (mul_nonneg hox hoy))
  have hs := survival h h' hx hy
  apply le_of_mul_le_mul_right _ (mul_pos he (F_pos h h' (x.length+y.length)))
  rw [F_add,even_append] at hs
  rw [F_add]
  linarith only [hs,ha,hb,hc,hh]

end Joint.Stage.Marks
#print axioms Joint.Stage.Marks.survival

#print axioms Joint.Stage.Marks.change_le
