module

public import Joint.RowPath

@[expose] public section

/-!
# Products and counts before a deterministic index
-/
noncomputable section
namespace Joint.Stage.Rows

variable {Y Z : Type} {T : ℕ}

def past (T r : ℕ) := Finset.univ.filter (fun i : Fin T => i.val < r)
def run (a : Kernel Y T) (r : ℕ) (x : Path Y T) := ∏ j ∈ past T r, a j x (x j)

@[simp] theorem mem_past {j : Fin T} {r : ℕ} : j ∈ past T r ↔ j.val < r := by
  simp [past]

@[simp] theorem past_zero (T : ℕ) : past T 0 = ∅ := by ext; simp
@[simp] theorem past_end (T : ℕ) : past T T = Finset.univ := by ext; simp

theorem past_succ (i : Fin T) : past T (i.val+1) = insert i (past T i.val) := by
  ext j
  rw [Finset.mem_insert,mem_past,mem_past,Fin.ext_iff]
  omega

@[simp] theorem past_free (i : Fin T) : i ∉ past T i.val := by simp

theorem sum_step {X : Type} [AddCommMonoid X] (i : Fin T) (f : Fin T → X) :
    ∑ j ∈ past T (i.val+1), f j = (∑ j ∈ past T i.val, f j) + f i := by
  rw [past_succ, Finset.sum_insert (past_free i),add_comm]

theorem prod_step (i : Fin T) (f : Fin T → ℝ) :
    ∏ j ∈ past T (i.val+1), f j = (∏ j ∈ past T i.val, f j) * f i := by
  rw [past_succ, Finset.prod_insert (past_free i),mul_comm]

theorem progress {P : ℕ → Prop} (h : P 0) (hs : ∀ i : Fin T, P i.val → P (i.val+1))
    {r : ℕ} (hr : r ≤ T) : P r := by
  induction r with
  | zero => exact h
  | succ r ih => exact hs ⟨r,hr⟩ (ih (Nat.le_of_succ_le hr))

theorem telescope (v : ℕ → ℝ) (d : Fin T → ℝ)
    (hz : v 0 ≤ 0) (h : ∀ i : Fin T, v (i.val+1) ≤ v i.val + d i) :
    v T ≤ ∑ i, d i := by
  have aux (r : ℕ) (hr : r ≤ T) : v r ≤ ∑ i ∈ past T r, d i := by
    induction r with
    | zero => simpa
    | succ r ih =>
      let i : Fin T := ⟨r,hr⟩
      exact ((h i).trans (add_le_add_left (ih (Nat.le_of_succ_le hr)) _)).trans_eq
        (sum_step i d).symm
  simpa using aux T le_rfl

@[simp] theorem run_zero (a : Kernel Y T) (x : Path Y T) : run a 0 x = 1 := by
  simp [run]

@[simp] theorem run_end (a : Kernel Y T) : run a T = product a := by
  funext x
  simp [run,product]

theorem run_step (a : Kernel Y T) (i : Fin T) (x : Path Y T) :
    run a (i.val+1) x = run a i.val x * a i x (x i) :=
  prod_step i _

theorem run_before {a : Kernel Y T} (ha : Predictable a)
    (r : ℕ) : Before r (run a r) := by
  intro x y e
  apply Finset.prod_congr rfl
  intro j hj
  have hj' := mem_past.mp hj
  rw [ha j x y (fun k hk => e k ((show k.val < j.val from hk).trans hj')),e j hj']

def repeated (T : ℕ) (w : Y → ℝ) : Kernel Y T := fun _ _ => w

theorem repeated_valid {w : Y → ℝ} (hw : Law w) (T : ℕ) : Valid (repeated T w) :=
  ⟨fun _ _ _ _ => rfl,fun _ _ => hw⟩

@[simp] theorem repeated_value (w : Y → ℝ) (T : ℕ) :
    product (repeated T w) = tensor w T := rfl

end Joint.Stage.Rows

