module

public import Joint.Online
public import Joint.Embed

@[expose] public section

/-!
# Implementing a fixed-length test in the original experiment

The input has one labelled block per source in each of the archive, report
and blind samples. Each block is first reindexed into pairs. A private fair
coin selects one source per training pair. The selected letter and its source
label are sufficient for the proposed training rule.

Two allocations are supported. A history-trained test has the full blind
sample for evaluation. A test using only trusted data can repartition all
archive and blind pairs, since it never uses the report. Both reductions are
identities of finite expectations, including for empty blocks.
-/

noncomputable section
namespace Joint.Online
open Model

namespace Protocol

variable {A B X : Type} {h m t k v : ℕ}

/-! ### Reindexing the independent blocks -/

private theorem avg_equiv (e : A ≃ B) (p : A → ℝ) (q : B → ℝ)
    (he : ∀ x, p x = q (e x)) (f : A → ℝ) :
    accept p f = accept q (fun y => f (e.symm y)) := by
  unfold accept
  rw [← e.tsum_eq]
  simp only [he, Equiv.symm_apply_apply]

private theorem avg_outer [Fintype A] [Fintype B] (p : A → ℝ) (q : B → ℝ)
    (f : A × B → ℝ) :
    accept (outer p q) f = accept p (fun x => accept q (fun y => f (x,y))) := by
  simp only [accept, tsum_fintype, Fintype.sum_prod_type, outer, Finset.mul_sum, mul_assoc]

private theorem avg_comm [Fintype A] [Fintype B] (p : A → ℝ) (q : B → ℝ)
    (f : A → B → ℝ) :
    accept p (fun x => accept q (f x)) =
      accept q (fun y => accept p (fun x => f x y)) := by
  simp only [accept, tsum_fintype, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private def unzip (A B : Type) (k : ℕ) :
    (Fin k → A × B) ≃ (Fin k → A) × (Fin k → B) :=
  Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => A) (fun _ => B)

private theorem tensor_unzip (p : A → ℝ) (q : B → ℝ) (x : Fin k → A × B) :
    tensor (outer p q) k x = outer (tensor p k) (tensor q k) (unzip A B k x) := by
  apply Finset.prod_mul_distrib

/-- Pair the j-th letter from each source without introducing a permutation
depending on the data. -/
private def pairs (X : Type) (k : ℕ) : Sample X k ≃ (Fin k → X × X) :=
  ((finCongr (two_mul k)).arrowCongr (Equiv.refl X)).trans
    ((Fin.appendEquiv k k).symm.trans (unzip X X k).symm)

private theorem sample_pairs (p q : X → ℝ) (x : Sample X k) :
    sample p q k x = tensor (outer p q) k (pairs X k x) := by
  unfold sample
  rw [← (finCongr (two_mul k)).symm.prod_comp, Fin.prod_univ_add]
  simp [finCongr, tensor, outer, Finset.prod_mul_distrib, pairs, unzip]

private theorem avg_pairs (p q : X → ℝ) (k : ℕ) (f : Sample X k → ℝ) :
    accept (sample p q k) f =
      accept (tensor (outer p q) k) (fun x => f ((pairs X k).symm x)) :=
  avg_equiv (pairs X k) _ _ (sample_pairs p q) f

private theorem tensor_append (p : A → ℝ) (x : (Fin h → A) × (Fin t → A)) :
    tensor p (h+t) (Fin.appendEquiv h t x) = outer (tensor p h) (tensor p t) x := by
  unfold tensor outer
  rw [Fin.prod_univ_add]
  simp only [Fin.appendEquiv_apply, Fin.append_left, Fin.append_right]

private theorem tensor_cast {a b : ℕ} (e : a = b) (p : A → ℝ) (x : Fin a → A) :
    tensor p b (((finCongr e).arrowCongr (Equiv.refl A)) x) = tensor p a x := by
  subst b
  rfl

/-- Concatenate, then cut at the desired training length. -/
private def repartition (A : Type) (e : k+v = h+t) :
    (Fin h → A) × (Fin t → A) ≃ (Fin k → A) × (Fin v → A) :=
  (Fin.appendEquiv h t).trans
    (((finCongr e.symm).arrowCongr (Equiv.refl A)).trans (Fin.appendEquiv k v).symm)

private theorem repartition_mass (e : k+v = h+t) (p : A → ℝ)
    (x : (Fin h → A) × (Fin t → A)) :
    outer (tensor p h) (tensor p t) x =
      outer (tensor p k) (tensor p v) (repartition A e x) := by
  rw [← tensor_append, ← tensor_append]
  simp only [repartition, Equiv.trans_apply, Equiv.apply_symm_apply, tensor_cast]

private theorem avg_repartition [Fintype A] (e : k+v = h+t) (p : A → ℝ)
    (f : (Fin k → A) × (Fin v → A) → ℝ) :
    accept (tensor p h) (fun x =>
      accept (tensor p t) (fun y => f (repartition A e (x,y)))) =
    accept (tensor p k) (fun x => accept (tensor p v) (fun y => f (x,y))) := by
  have hh := avg_equiv (repartition A e) _ _ (repartition_mass e p)
    (fun z => f (repartition A e z))
  simpa only [Equiv.apply_symm_apply, avg_outer] using hh

/-! ### Independent private source choices -/

def coin (_ : Bool) : ℝ := 1/2

theorem coin_law : Law coin := by
  refine ⟨fun _ => by norm_num [coin], ?_⟩
  convert hasSum_fintype coin using 1
  norm_num [coin, Fintype.sum_bool]

def pick (z : (X × X) × Bool) : Obs X :=
  (if z.2 then z.1.1 else z.1.2, z.2)

private theorem avg_coin (f : Bool → ℝ) :
    accept coin f = 1/2 * f true + 1/2 * f false := by
  simp only [accept, tsum_fintype, coin, Fintype.sum_bool]

private theorem avg_pick [Fintype X] {p q : X → ℝ} (hp : Law p) (hq : Law q)
    (f : Obs X → ℝ) :
    accept (outer (outer p q) coin) (fun z => f (pick z)) = accept (signed p q) f := by
  rw [avg_outer, avg_comm, avg_coin]
  simp only [avg_outer, pick, ite_true, Bool.false_eq_true, ite_false,
    Decision.accept_const hp, Decision.accept_const hq]
  simp only [accept, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool, signed,
    Bool.false_eq_true, ite_false, ite_true, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

private theorem avg_cons [Fintype A] (p : A → ℝ) (f : (Fin (k+1) → A) → ℝ) :
    accept (tensor p (k+1)) f =
      accept p (fun a => accept (tensor p k) (fun x => f (Fin.cons a x))) := by
  unfold accept
  rw [← (Fin.consEquiv (n := k) fun _ => A).tsum_eq]
  simp only [tsum_fintype, Fintype.sum_prod_type, Fin.consEquiv_apply,
    tensor, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.mul_sum, mul_assoc]

private theorem avg_map [Fintype A] [Fintype B] (p : A → ℝ) (q : B → ℝ)
    (u : A → B) (hu : ∀ g : B → ℝ, accept p (fun a => g (u a)) = accept q g)
    (k : ℕ) (f : (Fin k → B) → ℝ) :
    accept (tensor p k) (fun x => f (fun j => u (x j))) = accept (tensor q k) f := by
  induction k with
  | zero =>
    simp [accept, tensor]
    exact congrArg f (Subsingleton.elim _ _)
  | succ k ih =>
    have he (a : A) (x : Fin k → A) :
        (fun j => u ((Fin.cons a x : Fin (k+1) → A) j)) = Fin.cons (u a) (fun j => u (x j)) := by
      funext j
      cases j using Fin.cases <;> simp
    rw [avg_cons, avg_cons]
    simp only [he]
    have ht (a : A) := ih (fun x => f (Fin.cons (u a) x))
    simp only [ht]
    exact hu (fun b => accept (tensor q k) (fun x => f (Fin.cons b x)))

def select (x : Fin k → X × X) (b : Fin k → Bool) : Fin k → Obs X :=
  fun j => pick (x j, b j)

/-- The law seen by training holds for every statistic of the signed string. -/
theorem avg_select [Fintype X] {p q : X → ℝ} (hp : Law p) (hq : Law q)
    (f : (Fin k → Obs X) → ℝ) :
    accept (tensor (outer p q) k) (fun x => accept (tensor coin k)
      (fun b => f (select x b))) = accept (tensor (signed p q) k) f := by
  rw [← avg_map _ _ pick (avg_pick hp hq), avg_equiv (unzip _ _ k) _ _
    (tensor_unzip (outer p q) coin), avg_outer]
  rfl

private def randomized (f : (Fin k → Obs X) → (Fin v → X × X) → ℝ)
    (x : Fin k → X × X) (y : Fin v → X × X) : ℝ :=
  accept (tensor coin k) (fun b => f (select x b) y)

variable {f : (Fin k → Obs X) → (Fin v → X × X) → ℝ}

private theorem randomized_test (hf : ∀ x, Test (f x)) (x : Fin k → X × X) :
    Test (randomized f x) :=
  fun y => Decision.accept_range (tensor_law coin_law k) (fun b => hf (select x b) y)

variable [Fintype X] {p q : X → ℝ} {α : ℝ}

private theorem randomized_null
    (hs : ∀ x, accept (tensor (outer p p) v) (f x) ≤ α) (x : Fin k → X × X) :
    accept (tensor (outer p p) v) (randomized f x) ≤ α := by
  unfold randomized
  rw [avg_comm]
  have hc := tensor_law coin_law k
  exact (Decision.accept_mono hc (fun b => hs (select x b))).trans_eq (Decision.accept_const hc _)

private theorem randomized_honest (hp : Law p) (hq : Law q)
    (f : (Fin k → Obs X) → (Fin v → X × X) → ℝ) :
    accept (tensor (outer p q) k) (fun x =>
      accept (tensor (outer p q) v) (randomized f x)) =
    accept (tensor (signed p q) k) (fun x => accept (tensor (outer p q) v) (f x)) := by
  rw [← avg_select hp hq]
  congr 1
  funext x
  exact avg_comm _ _ (fun y b => f (select x b) y)

end Protocol

open Protocol

variable {X : Type} [Fintype X] {n h m t k v : ℕ} {α ε : ℝ}

/-- The same decision works for all laws. A size bound conditional on
training gives the same bound against every archive-dependent report table.
The exact honest power is preserved, so several tests can share the data. -/
theorem realize {f : (Fin k → Obs X) → (Fin v → X × X) → ℝ}
    (hf : ∀ x, Test (f x))
    (hs : ∀ p : X → ℝ, Law p → ∀ x, accept (tensor (outer p p) v) (f x) ≤ α)
    (bud : (k = m ∧ v = t) ∨ k+v = h+t) :
    ∃ g : Sample X h × Sample X m × Sample X t → ℝ, Test g ∧
      (∀ p : X → ℝ, Law p →
        Decision.TableSound (sample p p h) (fun _ => sample p p t) g α) ∧
      (∀ p q : X → ℝ, Law p → Law q →
        accept (outer (sample p q h) (outer (sample p q m) (sample p q t))) g =
        accept (tensor (signed p q) k) (fun x => accept (tensor (outer p q) v) (f x))) := by
  rcases bud with ⟨rfl,rfl⟩ | e
  · -- The report can depend on the archive. For each fixed report the blind
    -- sample is still independent and the size bound holds pointwise.
    refine ⟨fun z => randomized f (pairs X k z.2.1) (pairs X v z.2.2),
      fun _ => randomized_test hf _ _, ?_, ?_⟩
    · intro p hp d
      have ha := sample_law hp hp h
      apply le_trans _ (Decision.accept_const ha α).le
      apply Decision.accept_mono ha
      intro a
      simp only [Decision.payoff, avg_pairs, Equiv.apply_symm_apply]
      exact randomized_null (hs p hp) _
    · intro p q hp hq
      simp only [avg_outer, Decision.accept_const (sample_law hp hq h),
        avg_pairs, Equiv.apply_symm_apply]
      exact randomized_honest hp hq f
  · -- Both trusted blocks may be repartitioned because no report is used.
    let F := fun z : (Fin k → X × X) × (Fin v → X × X) => randomized f z.1 z.2
    let G := fun a b => F (repartition (X × X) e (pairs X h a, pairs X t b))
    have he (p q : X → ℝ) :
        accept (sample p q h) (fun a => accept (sample p q t) (G a)) =
        accept (tensor (outer p q) k) (fun x =>
          accept (tensor (outer p q) v) (randomized f x)) := by
      simp only [G, avg_pairs, Equiv.apply_symm_apply]
      exact avg_repartition e (outer p q) F
    refine ⟨fun z => G z.1 z.2.2, fun _ => randomized_test hf _ _, ?_, ?_⟩
    · intro p hp d
      have hx := tensor_law (Decision.law_outer hp hp) k
      change accept (sample p p h) (fun a => accept (sample p p t) (G a)) ≤ α
      rw [he]
      exact (Decision.accept_mono hx (randomized_null (hs p hp))).trans_eq
        (Decision.accept_const hx _)
    · intro p q hp hq
      simp only [avg_outer, Decision.accept_const (sample_law hp hq m)]
      exact (he p q).trans (randomized_honest hp hq f)

/-- Lift a fixed training and evaluation rule to the original finite model. -/
theorem protocol {f : (Fin k → Obs (Fin n)) → (Fin v → Fin n × Fin n) → ℝ}
    (hf : ∀ x, Test (f x))
    (hs : ∀ p : Fin n → ℝ, Law p → ∀ x, accept (tensor (outer p p) v) (f x) ≤ 1/16)
    (hc : ∀ p q : Fin n → ℝ, Law p → Law q → ε ≤ Model.dist p q →
      2/3 ≤ accept (tensor (signed p q) k) (fun x => accept (tensor (outer p q) v) (f x)))
    (bud : (k = m ∧ v = t) ∨ k+v = h+t) : Model.Feasible n h m t ε := by
  obtain ⟨g,hg,hn,he⟩ := realize hf hs bud
  refine ⟨g, hg, fun p hp d => (hn p hp d).trans (by norm_num), ?_⟩
  intro p q hp hq hd
  rw [he p q hp hq]
  exact hc p q hp hq hd

end Joint.Online

#print axioms Joint.Online.realize
#print axioms Joint.Online.protocol
