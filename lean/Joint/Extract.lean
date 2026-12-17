module

public import Joint.Charge
public import Joint.Tails
public import Joint.Tensor

@[expose] public section

/-!
# Ordered extraction from independent Poisson counts

The kernel depends only on the observed histogram. It consumes one occurrence
of the selected letter per step, choosing proportionally to the remaining counts.
If these run out it fills the suffix with a fixed letter. The successful part
of the law is exactly the iid product times the probability of enough letters.
-/

noncomputable section
open scoped Classical
namespace Joint.Extract

variable {X : Type}

def removeOne (i : X) (c : X → ℕ) : X → ℕ :=
  Function.update c i (c i - 1)

private def addOne (i : X) (c : X → ℕ) : X → ℕ :=
  Function.update c i (c i + 1)

private theorem remove_add (i : X) (c : X → ℕ) : removeOne i (addOne i c) = c := by
  simp [removeOne, addOne]

private theorem add_injective (i : X) : Function.Injective (addOne i) :=
  Function.LeftInverse.injective (remove_add i)

private theorem zero_of_not_range (i : X) (c : X → ℕ) (h : c ∉ Set.range (addOne i)) :
    c i = 0 := by
  by_contra hn
  apply h
  refine ⟨removeOne i c, ?_⟩
  simp [removeOne, addOne, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]

private theorem poi_succ (l : ℝ) (n : ℕ) :
    poi l (n + 1) * ((n + 1 : ℕ) : ℝ) = l * poi l n := by
  unfold poi
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hf : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  field_simp

variable [Fintype X]

private theorem total_add (i : X) (c : X → ℕ) :
    (∑ j, addOne i c j) = (∑ j, c j) + 1 := by
  unfold addOne
  rw [Finset.sum_update_of_mem (Finset.mem_univ i),
    Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) c]
  omega

private theorem mass_add (u : X → ℝ) (i : X) (c : X → ℕ) :
    (∏ j, poi (u j) (addOne i c j)) * (addOne i c i : ℝ) =
      u i * ∏ j, poi (u j) (c j) := by
  have he : (fun j => poi (u j) (addOne i c j)) =
      Function.update (fun j => poi (u j) (c j)) i (poi (u i) (c i + 1)) :=
    funext (Function.apply_update (fun j => poi (u j)) c i (c i + 1))
  rw [he, Finset.prod_update_of_mem (Finset.mem_univ i),
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i)
      (fun j => poi (u j) (c j))]
  rw [show addOne i c i = c i + 1 by simp [addOne], mul_right_comm, poi_succ, mul_assoc]

variable [Nonempty X]

def step (c : X → ℕ) (i : X) : ℝ :=
  if 0 < ∑ j, c j then (c i : ℝ) / (∑ j, c j : ℕ)
  else if i = Classical.arbitrary X then 1 else 0

private theorem step_law (c : X → ℕ) : Law (step c) := by
  unfold Law step
  by_cases hc : 0 < ∑ j, c j
  · simp only [ite_eq_left hc]
    refine ⟨fun i => by positivity, ?_⟩
    have hs := (hasSum_fintype (fun i => (c i : ℝ))).div_const ((∑ j, c j : ℕ) : ℝ)
    rwa [← Nat.cast_sum, div_self (Nat.cast_ne_zero.mpr hc.ne')] at hs
  · simp only [ite_eq_right hc]
    exact ⟨fun _ => ite_nonneg zero_le_one le_rfl, hasSum_ite_eq (Classical.arbitrary X) 1⟩

/-- Sample an ordered tuple without replacement, padding only after exhaustion. -/
def draw (k : ℕ) (c : X → ℕ) : (Fin k → X) → ℝ :=
  match k with
  | 0 => fun _ => 1
  | n + 1 => fun x => step c (x 0) * draw n (removeOne (x 0) c) (Fin.tail x)

/-- The extraction kernel has unit mass on every histogram, including the empty one. -/
theorem draw_law (k : ℕ) (c : X → ℕ) : Law (draw k c) := by
  induction k generalizing c with
  | zero => exact ⟨fun _ => zero_le_one, hasSum_unique (draw 0 c)⟩
  | succ k ih =>
    refine ⟨fun x => mul_nonneg ((step_law c).1 (x 0))
      ((ih (removeOne (x 0) c)).1 (Fin.tail x)), ?_⟩
    apply (Fin.consEquiv (n := k) fun _ => X).hasSum_iff.mp
    have hs := (step_law c).cond (s := fun i => draw k (removeOne i c))
      (fun i => ih (removeOne i c))
    refine hs.2.congr_fun fun y => ?_
    simp only [Function.comp_apply, Fin.consEquiv_apply, draw, Fin.cons_zero, Fin.tail_cons]

variable {u p : X → ℝ} {k n : ℕ}

private theorem draw_succ (c : X → ℕ) (x : Fin (k + 1) → X) :
    draw (k + 1) c x = step c (x 0) * draw k (removeOne (x 0) c) (Fin.tail x) := rfl

private theorem mass_step_add (u : X → ℝ) (x : Fin (k + 1) → X)
    (c : X → ℕ) (hc : (∑ j, c j) = n) :
    (∏ j, poi (u j) (addOne (x 0) c j)) * draw (k + 1) (addOne (x 0) c) x =
      u (x 0) / ((n + 1 : ℕ) : ℝ) *
        ((∏ j, poi (u j) (c j)) * draw k c (Fin.tail x)) := by
  rw [draw_succ, step, total_add, hc, ite_eq_left (Nat.succ_pos n), remove_add,
    ← mul_assoc, ← mul_div_assoc, mass_add]
  ring

/-- At each admissible total, the joint mass of that total and the output
factors exactly. The formulation also allows total intensity zero. -/
theorem draw_joint (hu : ∀ i, 0 ≤ u i) (hup : ∀ i, u i = (∑ j, u j) * p i)
    (hkn : k ≤ n) (x : Fin k → X) :
    HasSum (fun c : X → ℕ => if (∑ j, c j) = n then
      (∏ j, poi (u j) (c j)) * draw k c x else 0)
      (poi (∑ j, u j) n * tensor p k x) := by
  induction k generalizing n with
  | zero => simpa [draw, tensor] using (poi_product_total hu) n
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hrate : poi (∑ j, u j) (n + 1) =
          (∑ j, u j) * poi (∑ j, u j) n / ((n + 1 : ℕ) : ℝ) :=
        (eq_div_iff (by positivity)).mpr (poi_succ _ _)
      have hmass : u (x 0) / ((n + 1 : ℕ) : ℝ) *
          (poi (∑ j, u j) n * tensor p k (Fin.tail x)) =
          poi (∑ j, u j) (n + 1) * tensor p (k + 1) x := by
        rw [hup (x 0), hrate]
        simp only [tensor, Fin.prod_univ_succ, Fin.tail]
        ring
      rw [← hmass]
      refine ((add_injective (x 0)).hasSum_iff ?_).mp ?_
      · intro c hc
        split
        · rename_i ht
          rw [draw_succ, step, ht, ite_eq_left (Nat.succ_pos n), zero_of_not_range _ _ hc]
          simp
        · rfl
      · have h := ih (Nat.le_of_succ_le_succ hkn) (Fin.tail x)
        refine (h.mul_left _).congr_fun fun c => ?_
        simp only [Function.comp_apply, total_add, Nat.succ.injEq]
        by_cases hc : (∑ j, c j) = n
        · rw [ite_eq_left hc, ite_eq_left hc, mass_step_add u x c hc]
        · simp [hc]

/-- The output mass of any individual tuple is summable over histograms. -/
theorem draw_summable (hu : ∀ i, 0 ≤ u i) (x : Fin k → X) :
    Summable fun c : X → ℕ => (∏ j, poi (u j) (c j)) * draw k c x := by
  have hm := poi_product_law hu
  refine Summable.of_nonneg_of_le (fun c => mul_nonneg (hm.1 c) ((draw_law k c).1 x))
    (fun c => mul_le_of_le_one_right (hm.1 c) ?_) hm.2.summable
  exact le_hasSum (draw_law k c).2 x (fun y _ => (draw_law k c).1 y)

/-- Exact iid sublaw carried by the histograms that supply all requested letters. -/
theorem draw_success (hu : ∀ i, 0 ≤ u i) (hup : ∀ i, u i = (∑ j, u j) * p i)
    (x : Fin k → X) :
    HasSum (fun c : X → ℕ => if (∑ j, c j) < k then 0 else
      (∏ j, poi (u j) (c j)) * draw k c x)
      ((1 - ∑ n ∈ Finset.range k, poi (∑ j, u j) n) * tensor p k x) := by
  let w (c : X → ℕ) := if (∑ j, c j) < k then 0 else
    (∏ j, poi (u j) (c j)) * draw k c x
  have hw : Summable w := by
    have hn (c : X → ℕ) := mul_nonneg ((poi_product_law hu).1 c) ((draw_law k c).1 x)
    refine Summable.of_nonneg_of_le (fun c => ite_nonneg le_rfl (hn c))
      (fun c => ?_) (draw_summable hu x)
    unfold w
    split
    · exact hn c
    · exact le_rfl
  have hl : 0 ≤ ∑ j, u j := Finset.sum_nonneg fun i _ => hu i
  have ht := ((poi_law hl).2.sub ((poi_count (∑ j, u j)).lower_tail_hasSum k)).mul_right
    (tensor p k x)
  apply hw.hasSum_iff.mpr
  apply (hw.hasSum.tsum_fiberwise (fun c => ∑ j, c j)).unique
  refine ht.congr_fun fun n => ?_
  rw [tsum_subtype _ w]
  simp only [id_eq, Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, w]
  by_cases hn : n < k
  · rw [ite_eq_left hn, sub_self, zero_mul]
    refine (hasSum_zero.congr_fun fun c => ?_).tsum_eq
    by_cases hc : (∑ j, c j) = n <;> simp [hc, hn]
  · rw [ite_eq_right hn, sub_zero, ← (draw_joint hu hup (le_of_not_gt hn) x).tsum_eq]
    apply tsum_congr
    intro c
    by_cases hc : (∑ j, c j) = n <;> simp [hc, hn]

private theorem draw_lower_of_factor (hu : ∀ i, 0 ≤ u i) (hp : ∀ i, 0 ≤ p i)
    (hup : ∀ i, u i = (∑ j, u j) * p i) (hk : 16 * (k : ℝ) ≤ ∑ j, u j)
    (x : Fin k → X) :
    (999 / 1000) * tensor p k x ≤
      ∑' c : X → ℕ, (∏ i, poi (u i) (c i)) * draw k c x := by
  have ht : (999 / 1000 : ℝ) ≤ 1 - ∑ n ∈ Finset.range k, poi (∑ j, u j) n := by
    linarith [poi_lower_tail hk]
  refine (mul_le_mul_of_nonneg_right ht (TensorTools.tensor_nonneg hp k x)).trans
    (hasSum_le (fun c => ?_) (draw_success hu hup x) (draw_summable hu x).hasSum)
  split
  · exact mul_nonneg ((poi_product_law hu).1 c) ((draw_law k c).1 x)
  · exact le_rfl

/-- For positive total rate, extraction dominates 999/1000 times the iid law of
the normalized rates, even when some individual rates vanish. -/
theorem draw_lower (hu : ∀ i, 0 ≤ u i) (hpos : 0 < ∑ i, u i)
    (hk : 16 * (k : ℝ) ≤ ∑ i, u i) (x : Fin k → X) :
    (999 / 1000) * tensor (fun i => u i / (∑ j, u j)) k x ≤
      ∑' c : X → ℕ, (∏ i, poi (u i) (c i)) * draw k c x := by
  refine draw_lower_of_factor hu (fun i => div_nonneg (hu i) hpos.le) (fun i => ?_) hk x
  exact (mul_div_cancel₀ (u i) hpos.ne').symm

/-- A probability law scaled by a common exposure. This also covers zero
exposure with zero requested letters, without dividing by the exposure. -/
theorem draw_lower_normalized {l : ℝ} (hp : Law p) (hk : 16 * (k : ℝ) ≤ l)
    (x : Fin k → X) :
    (999 / 1000) * tensor p k x ≤
      ∑' c : X → ℕ, (∏ i, poi (l * p i) (c i)) * draw k c x := by
  have hl : 0 ≤ l := le_trans (by positivity) hk
  have hs : (∑ i, l * p i) = l := by
    rw [← Finset.mul_sum, (hasSum_fintype p).unique hp.2, mul_one]
  exact draw_lower_of_factor (u := fun i => l * p i) (fun i => mul_nonneg hl (hp.1 i))
    hp.1 (fun _ => by rw [hs]) (by rwa [hs]) x

end Joint.Extract

#print axioms Joint.Extract.draw_law
#print axioms Joint.Extract.draw_joint
#print axioms Joint.Extract.draw_summable
#print axioms Joint.Extract.draw_success
#print axioms Joint.Extract.draw_lower
#print axioms Joint.Extract.draw_lower_normalized
