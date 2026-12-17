module

public import Joint.RowPost

@[expose] public section

/-!
# Hit counts under arbitrary predictive signs

The reference path can forget a sign at some predictable times. Its
hit probability does not change. The first two factorial moments and
the mean count in any deterministic subset of times follow by the
same conditional expectation identity.
-/
noncomputable section
namespace Joint.Stage.Rows
open Online
variable {T r : ℕ} {c b : ℝ} {a : Kernel Entry T}

def seen (r : ℕ) (x : Trace T) : ℕ := ∑ i ∈ past T r, hits (x i)
def watched (f : Fin T → Bool) (r : ℕ) (x : Trace T) : ℕ :=
  ∑ i ∈ past T r, if f i then hits (x i) else 0
def occasions (f : Fin T → Bool) (r : ℕ) : ℕ :=
  ∑ i ∈ past T r, if f i then 1 else 0
def factorial (k : ℕ) := (k:ℝ)^2-k
def AtRate (a : Kernel Entry T) (c : ℝ) := ∀ i x, ∃ d, a i x = trial c d

@[simp] theorem seen_zero (x : Trace T) : seen 0 x = 0 := by simp [seen]
@[simp] theorem watched_zero (f : Fin T → Bool) (x : Trace T) :
    watched f 0 x = 0 := by simp [watched]
@[simp] theorem occasions_zero (f : Fin T → Bool) : occasions f 0 = 0 := by simp [occasions]

theorem seen_step (i : Fin T) (x : Trace T) :
    seen (i.val+1) x = seen i.val x + hits (x i) := sum_step i _

theorem watched_step (f : Fin T → Bool) (i : Fin T) (x : Trace T) :
    watched f (i.val+1) x = watched f i.val x + if f i then hits (x i) else 0 := sum_step i _

theorem occasions_step (f : Fin T → Bool) (i : Fin T) :
    occasions f (i.val+1) = occasions f i.val + if f i then 1 else 0 := sum_step i _

theorem seen_before (r : ℕ) : Before r (seen (T := T) r) := by
  intro x y e
  apply Finset.sum_congr rfl
  intro i hi
  rw [e _ (mem_past.mp hi)]

theorem watched_before (f : Fin T → Bool) (r : ℕ) : Before r (watched f r) := by
  intro x y e
  apply Finset.sum_congr rfl
  intro i hi
  rw [e _ (mem_past.mp hi)]

theorem seen_mono (x : Trace T) : Monotone (fun r => seen r x) := by
  intro i j h
  apply Finset.sum_le_sum_of_subset
  exact fun k hk => mem_past.mpr ((mem_past.mp hk).trans_le h)

theorem factorial_nonneg (k : ℕ) : 0 ≤ factorial k := by
  cases k with
  | zero => norm_num [factorial]
  | succ k =>
    simp only [factorial,Nat.cast_succ]
    nlinarith only [Nat.cast_nonneg (α := ℝ) k,sq_nonneg (k:ℝ)]

theorem rate_step (ha : Valid a) (hc : AtRate a c) (i : Fin T)
    (f : Trace T → ℕ → ℝ) (hf : Before i.val f) :
    accept (product a) (fun x => f x (hits (x i))) =
      accept (product a) (fun x => (1-c)*f x 0+c*f x 1) := by
  have h : Before i.val (fun x z => f x (hits z)) := by
    intro x y e
    dsimp only
    rw [hf x y e]
  rw [ha.step i _ h]
  apply congrArg (accept _)
  funext x
  obtain ⟨d,hd⟩ := hc i x
  rw [hd, trial_hit]

theorem watch_mean (ha : Valid a) (hc : AtRate a c) (f : Fin T → Bool) (hr : r ≤ T) :
    accept (product a) (fun x => (watched f r x : ℝ)) = occasions f r * c := by
  induction r with
  | zero => simp [Decision.accept_const ha.law]
  | succ r ih =>
    let i : Fin T := ⟨r,hr⟩
    have hh := ih (Nat.le_of_succ_le hr)
    change accept _ (fun x => (watched f (i.val+1) x : ℝ)) = occasions f (i.val+1) * c
    simp_rw [watched_step,occasions_step]
    by_cases he : f i = true
    · simp only [he,ite_true,Nat.cast_add,Nat.cast_one,avg_add]
      have h := rate_step ha hc i (fun _ k => (k:ℝ)) (fun _ _ _ => rfl)
      simp only [Decision.accept_const ha.law,Nat.cast_zero,Nat.cast_one,mul_zero,zero_add,mul_one] at h
      rw [h,hh]
      ring
    · simpa [he] using hh

theorem count_mean (ha : Valid a) (hc : AtRate a c) (hr : r ≤ T) :
    accept (product a) (fun x => (seen r x : ℝ)) = r*c := by
  induction r with
  | zero => simp [Decision.accept_const ha.law]
  | succ r ih =>
    let i : Fin T := ⟨r,hr⟩
    have h := rate_step ha hc i (fun _ k => (k:ℝ)) (fun _ _ _ => rfl)
    simp only [Decision.accept_const ha.law,Nat.cast_zero,Nat.cast_one,mul_zero,zero_add,mul_one] at h
    change accept _ (fun x => (seen (i.val+1) x : ℝ)) = _
    simp only [seen_step,Nat.cast_add,Nat.cast_one,avg_add]
    rw [h,ih (Nat.le_of_succ_le hr)]
    ring

theorem count_second (ha : Valid a) (hc : AtRate a c) (hr : r ≤ T) :
    accept (product a) (fun x => factorial (seen r x)) ≤ (r*c)^2 := by
  induction r with
  | zero => simp [Decision.accept_const ha.law,factorial]
  | succ r ih =>
    let i : Fin T := ⟨r,hr⟩
    have h : Before i.val (fun x : Trace T => fun k => factorial (seen i.val x + k)) := by
      intro x y e
      dsimp only
      rw [seen_before _ x y e]
    have he (k : ℕ) : (1-c)*factorial (k+0)+c*factorial (k+1) =
        factorial k + (2*c)*(k:ℝ) := by
      simp only [factorial,Nat.cast_add,Nat.cast_zero,Nat.cast_one]
      ring
    change accept _ (fun x => factorial (seen (i.val+1) x)) ≤ _
    simp only [seen_step]
    rw [rate_step ha hc i _ h]
    simp only [he,avg_add,avg_scale]
    rw [count_mean ha hc i.isLt.le]
    dsimp only [i]
    push_cast
    linarith only [ih (Nat.le_of_succ_le hr),sq_nonneg c]

theorem honest_rate (T : ℕ) (c b : ℝ) : AtRate (honest T c b) c :=
  fun _ _ => ⟨_,rfl⟩

end Joint.Stage.Rows
#print axioms Joint.Stage.Rows.count_second
