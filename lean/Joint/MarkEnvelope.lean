module

public import Joint.Base

@[expose] public section

/-!
# A likelihood envelope at every number of hits

The hidden sign is fair and constant across observations on a letter pair.
The signed tilt of an observed mark has magnitude at most b. The likelihood
of a block at either sign can vanish at b = 1. The extremal conditional
likelihood is the ratio of the even powers for two consecutive lengths.
-/

noncomputable section
namespace Joint.Stage.Marks

variable {b : ℝ}

/-- Average likelihood of n equal maximal marks. -/
def F (b : ℝ) (n : ℕ) := ((1+b)^n + (1-b)^n) / 2

/-- Half the difference of the two sign likelihoods at maximal marks. -/
def O (b : ℝ) (n : ℕ) := ((1+b)^n - (1-b)^n) / 2

@[simp] theorem F_zero (b : ℝ) : F b 0 = 1 := by norm_num [F]
@[simp] theorem O_zero (b : ℝ) : O b 0 = 0 := by norm_num [O]

theorem F_succ (b : ℝ) (n : ℕ) : F b (n+1) = F b n + b * O b n := by
  unfold F O
  rw [pow_succ, pow_succ]
  ring

theorem O_succ (b : ℝ) (n : ℕ) : O b (n+1) = O b n + b * F b n := by
  unfold F O
  rw [pow_succ, pow_succ]
  ring

theorem F_add (b : ℝ) (k j : ℕ) : F b (k+j) = F b k * F b j + O b k * O b j := by
  unfold F O
  rw [pow_add, pow_add]
  ring

theorem O_nonneg (h : 0 ≤ b) (h' : b ≤ 1) (n : ℕ) : 0 ≤ O b n :=
  div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr h') (by linarith) n))
    (by norm_num)

theorem O_le_F (h' : b ≤ 1) (n : ℕ) : O b n ≤ F b n := by
  unfold O F
  linarith only [pow_nonneg (sub_nonneg.mpr h') n]

theorem F_one_le (h : 0 ≤ b) (h' : b ≤ 1) (n : ℕ) : 1 ≤ F b n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [F_succ]
    exact ih.trans (le_add_of_nonneg_right (mul_nonneg h (O_nonneg h h' n)))

theorem F_pos (h : 0 ≤ b) (h' : b ≤ 1) (n : ℕ) : 0 < F b n :=
  zero_lt_one.trans_le (F_one_le h h' n)

theorem O_le (h : 0 ≤ b) (h' : b ≤ 1) (n : ℕ) : O b n ≤ n * b * F b n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [O_succ, F_succ, Nat.cast_succ]
    have hs := mul_nonneg (mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) (sq_nonneg b))
      (O_nonneg h h' n)
    linarith only [ih, hs]

/-- The two components of a sign likelihood from an arbitrary finite
sequence of marked observations. -/
def pos (x : List ℝ) := (x.map (fun a => 1+a)).prod
def neg (x : List ℝ) := (x.map (fun a => 1-a)).prod
def even (x : List ℝ) := (pos x + neg x) / 2
def odd (x : List ℝ) := (pos x - neg x) / 2

def Allowed (b : ℝ) (x : List ℝ) := ∀ a ∈ x, |a| ≤ b

theorem even_cons (a : ℝ) (x : List ℝ) :
    even (a :: x) = even x + a * odd x := by
  simp only [even, odd, pos, neg, List.map_cons, List.prod_cons]
  ring

theorem odd_cons (a : ℝ) (x : List ℝ) :
    odd (a :: x) = odd x + a * even x := by
  simp only [even, odd, pos, neg, List.map_cons, List.prod_cons]
  ring

theorem even_append (x y : List ℝ) :
    even (x ++ y) = even x * even y + odd x * odd y := by
  simp only [even, odd, pos, neg, List.map_append, List.prod_append]
  ring

theorem sides (h' : b ≤ 1) {x : List ℝ} (hx : Allowed b x) :
    (1-b)^x.length ≤ pos x ∧ pos x ≤ (1+b)^x.length ∧
    (1-b)^x.length ≤ neg x ∧ neg x ≤ (1+b)^x.length := by
  induction x with
  | nil => simp [pos,neg]
  | cons a x ih =>
    have ha := abs_le.mp (hx a (by simp))
    obtain ⟨hp,hp',hm,hm'⟩ := ih (fun c hc => hx c (List.mem_cons_of_mem a hc))
    have hz := pow_nonneg (sub_nonneg.mpr h') x.length
    have hp₀ := hz.trans hp
    have hm₀ := hz.trans hm
    simp only [List.length_cons, pow_succ', pos, neg, List.map_cons, List.prod_cons]
    exact ⟨mul_le_mul (by linarith) hp hz (by linarith),
      mul_le_mul (by linarith) hp' hp₀ (by linarith),
      mul_le_mul (by linarith) hm hz (by linarith),
      mul_le_mul (by linarith) hm' hm₀ (by linarith)⟩

theorem even_nonneg (h' : b ≤ 1) {x : List ℝ} (hx : Allowed b x) : 0 ≤ even x := by
  obtain ⟨hp,_,hm,_⟩ := sides h' hx
  unfold even
  linarith only [hp,hm,pow_nonneg (sub_nonneg.mpr h') x.length]

theorem bounds (h : 0 ≤ b) (h' : b ≤ 1) {x : List ℝ} (hx : Allowed b x) :
    even x ≤ F b x.length ∧ |odd x| ≤ O b x.length := by
  induction x with
  | nil => norm_num [even,odd,pos,neg]
  | cons a x ih =>
    have ha := hx a (by simp)
    have hx' : Allowed b x := fun c hc => hx c (List.mem_cons_of_mem a hc)
    obtain ⟨he,ho⟩ := ih hx'
    rw [even_cons,odd_cons,List.length_cons,F_succ,O_succ]
    refine ⟨add_le_add he ((le_abs_self _).trans ?_), (abs_add_le _ _).trans
      (add_le_add ho ?_)⟩
    · rw [abs_mul]
      exact mul_le_mul ha ho (abs_nonneg _) h
    · rw [abs_mul,abs_of_nonneg (even_nonneg h' hx')]
      exact mul_le_mul ha he (even_nonneg h' hx') h

theorem posterior_envelope (h' : b ≤ 1) {x : List ℝ} (hx : Allowed b x) :
    |odd x| * F b x.length ≤ even x * O b x.length := by
  obtain ⟨hp,hp',hm,hm'⟩ := sides h' hx
  have hz := pow_nonneg (sub_nonneg.mpr h') x.length
  have hp₀ := hz.trans hp
  have hm₀ := hz.trans hm
  have hmax := hp₀.trans hp'
  unfold odd even F O
  rcases le_total (neg x) (pos x) with h | h
  · rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr h) (by norm_num))]
    linarith only [mul_le_mul hp' hm hz hmax]
  · rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by norm_num))]
    linarith only [mul_le_mul hm' hp hz hmax]

theorem joint_envelope (h : 0 ≤ b) (h' : b ≤ 1) {x y : List ℝ}
    (hx : Allowed b x) (hy : Allowed b y) :
    even (x ++ y) * F b x.length ≤ even x * F b (x.length + y.length) := by
  rw [even_append, F_add]
  obtain ⟨he,ho⟩ := bounds h h' hy
  have hf := (F_pos h h' x.length).le
  have hi := even_nonneg h' hx
  have hh : odd x * odd y * F b x.length ≤ even x * O b x.length * O b y.length := by
    calc
      _ ≤ |odd x| * |odd y| * F b x.length := by
        rw [← abs_mul]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) hf
      _ = |odd x| * F b x.length * |odd y| := by ring
      _ ≤ _ := mul_le_mul (posterior_envelope h' hx) ho (abs_nonneg _)
        (mul_nonneg hi (O_nonneg h h' _))
  linarith only [hh, mul_le_mul_of_nonneg_left he (mul_nonneg hi hf)]

end Joint.Stage.Marks
#print axioms Joint.Stage.Marks.joint_envelope
