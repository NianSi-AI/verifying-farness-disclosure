module

public import Joint.Flat
public import Joint.Main

@[expose] public section

/-!
Independent endpoint audit. The handwritten definitions in the first section use
two ordered strings per block, elementary finite products and finite sums.
They do not call the project's sample, feasibility, law, or soundness definitions.
-/
noncomputable section
namespace Audit
variable {n h m t k : ℕ} {ε : ℝ}

abbrev D (n k : ℕ) := (Fin k → Fin n) × (Fin k → Fin n)
abbrev Triple (n h m t : ℕ) := D n h × D n m × D n t

def pmf (p : Fin n → ℝ) := (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1

def wt (p q : Fin n → ℝ) (k : ℕ) (x : D n k) :=
  (∏ j, p (x.1 j)) * (∏ j, q (x.2 j))

def nullPay (p : Fin n → ℝ) (d : D n h → D n m) (f : Triple n h m t → ℝ) :=
  ∑ u, wt p p h u * ∑ v, wt p p t v * f (u, d u, v)

def power (p q : Fin n → ℝ) (f : Triple n h m t → ℝ) :=
  ∑ u, wt p q h u * ∑ s, wt p q m s * ∑ v, wt p q t v * f (u,s,v)

def Raw (n h m t : ℕ) (ε : ℝ) (A : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  ∃ f : Triple n h m t → ℝ,
    (∀ z, 0 ≤ f z ∧ f z ≤ 1) ∧
    (∀ p, pmf p → ∀ d, nullPay p d f ≤ 1/3) ∧
    (∀ p q, pmf p → pmf q → (∑ j, |p j - q j|) / 2 ≥ ε → A p q →
      power p q f ≥ 2/3)

def F (n h m t : ℕ) (ε : ℝ) :=
  let r := h + t
  max (ε^4 * min (((r^3 : ℕ) : ℝ) / (n^2 : ℕ)) (((r^2 : ℕ) : ℝ) / n))
    ((t : ℝ) * min (ε^2) (min (ε^4 * (m^2 : ℕ) / (n^2 : ℕ)) (ε^4 * m / n)))

/-! The two representations are isomorphic for every choice of natural budgets. -/
open Joint Joint.Model

theorem score_eq : F n h m t ε = Budget.score n h m t ε := by
  simp [F,Budget.score]

theorem pmf_iff (p : Fin n → ℝ) : pmf p ↔ Law p := by
  constructor
  · rintro ⟨hp,h1⟩
    exact ⟨hp,h1 ▸ hasSum_fintype p⟩
  · exact fun hp => ⟨hp.1,Decision.mass hp⟩

def splitBlock (n k : ℕ) : Sample (Fin n) k ≃ D n k :=
  ((finCongr (two_mul k)).arrowCongr (Equiv.refl (Fin n))).trans (Fin.appendEquiv k k).symm

theorem splitMass (p q : Fin n → ℝ) (k : ℕ) (x : Sample (Fin n) k) :
    sample p q k x = wt p q k (splitBlock n k x) := by
  unfold sample
  rw [← (finCongr (two_mul k)).symm.prod_comp, Fin.prod_univ_add]
  simp [finCongr, wt, splitBlock]

theorem sumSplit (p q : Fin n → ℝ) (k : ℕ) (g : D n k → ℝ) :
    (∑ x, wt p q k x * g x) = accept (sample p q k) (fun x => g (splitBlock n k x)) := by
  rw [← (splitBlock n k).sum_comp, accept, tsum_fintype]
  simp only [splitMass]

abbrev Data (n h m t : ℕ) :=
  Sample (Fin n) h × Sample (Fin n) m × Sample (Fin n) t

def pull (f : Triple n h m t → ℝ) (z : Data n h m t) : ℝ :=
  f (splitBlock n h z.1, splitBlock n m z.2.1, splitBlock n t z.2.2)

theorem pull_test (f : Triple n h m t → ℝ) :
    (∀ z, 0 ≤ f z ∧ f z ≤ 1) ↔ Test (pull f) := by
  refine ⟨fun hf _ => hf _, ?_⟩
  rintro hf ⟨u,s,v⟩
  simpa only [pull, Equiv.apply_symm_apply] using
    hf ((splitBlock n h).symm u,(splitBlock n m).symm s,(splitBlock n t).symm v)

theorem size_eq (p : Fin n → ℝ) (f : Triple n h m t → ℝ) (d : D n h → D n m) :
    nullPay p d f =
      accept (sample p p h) (fun u =>
        Decision.payoff (fun _ => sample p p t) (pull f) u
          ((splitBlock n m).symm (d (splitBlock n h u)))) := by
  simp only [nullPay,sumSplit, Decision.payoff,pull,Equiv.apply_symm_apply]

theorem size_iff (p : Fin n → ℝ) (f : Triple n h m t → ℝ) :
    (∀ d, nullPay p d f ≤ 1/3) ↔
      Decision.TableSound (sample p p h) (fun _ => sample p p t) (pull f) (1/3) := by
  constructor
  · intro hs d
    have hh := hs (fun x => splitBlock n m (d ((splitBlock n h).symm x)))
    simpa only [size_eq,Equiv.symm_apply_apply] using hh
  · intro hs d
    rw [size_eq]
    exact hs _

theorem power_eq (p q : Fin n → ℝ) (f : Triple n h m t → ℝ) :
    power p q f =
      accept (outer (sample p q h) (outer (sample p q m) (sample p q t))) (pull f) := by
  simp only [power,sumSplit]
  simp only [accept, tsum_fintype, Fintype.sum_prod_type, outer, Finset.mul_sum, mul_assoc, pull]

def Form (n h m t : ℕ) (ε : ℝ) (A : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :=
  ∃ g : Data n h m t → ℝ,
    Test g ∧
    (∀ p, Law p → Decision.TableSound (sample p p h) (fun _ => sample p p t) g (1/3)) ∧
    (∀ p q, Law p → Law q → ε ≤ Model.dist p q → A p q →
      2/3 ≤ accept (outer (sample p q h) (outer (sample p q m) (sample p q t))) g)

theorem raw_iff (A : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :
    Raw n h m t ε A ↔ Form n h m t ε A := by
  constructor
  · rintro ⟨f,ht,hs,hc⟩
    refine ⟨pull f,(pull_test f).mp ht,?_,?_⟩
    · exact fun p hp => (size_iff p f).mp (hs p ((pmf_iff _).mpr hp))
    · intro p q hp hq hd ha
      rw [← power_eq]
      exact hc p q ((pmf_iff _).mpr hp) ((pmf_iff _).mpr hq) hd ha
  · rintro ⟨g,ht,hs,hc⟩
    let f : Triple n h m t → ℝ := fun z =>
      g ((splitBlock n h).symm z.1,(splitBlock n m).symm z.2.1,(splitBlock n t).symm z.2.2)
    have heq : pull f = g := by
      funext z
      simp [pull,f]
    refine ⟨f, (pull_test f).mpr (heq.symm ▸ ht), ?_, ?_⟩
    · intro p hp
      rw [size_iff, heq]
      exact hs p ((pmf_iff _).mp hp)
    · intro p q hp hq hd ha
      rw [power_eq, heq]
      exact hc p q ((pmf_iff _).mp hp) ((pmf_iff _).mp hq) hd ha

theorem all_iff : Raw n h m t ε (fun _ _ => True) ↔ Model.Feasible n h m t ε := by
  rw [raw_iff]
  simp only [Form, Model.Feasible, true_implies]

theorem profile_iff :
    Raw n h m t ε (Model.Levels k) ↔ Model.Profile k n h m t ε :=
  raw_iff (Model.Levels k)

theorem lower (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/4)
    (hb : F n h m t ε ≤ 1/100000000000000) :
    ¬ Raw n h m t ε (fun _ _ => True) := by
  rw [score_eq] at hb
  exact fun hraw => Joint.joint_lower hn he he' (hb.trans (by norm_num)) (all_iff.mp hraw)

theorem restricted (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/4)
    (hb : F n h m t ε ≤ 1/100000000000000) :
    ¬ Raw n h m t ε (Model.Levels 3) := by
  rw [score_eq] at hb
  exact fun hraw => Joint.three_level_lower hn he he' (hb.trans (by norm_num))
    (profile_iff.mp hraw)

theorem challenge (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/4)
    (hb : F n h m t ε ≤ 1/1000000000000000000000000) :
    ¬ Raw n h m t ε (fun _ _ => True) := by
  rw [score_eq] at hb
  exact fun hraw => Joint.target_lower hn he he' (hb.trans (by norm_num)) (all_iff.mp hraw)

theorem flat (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/4)
    (hb : max (ε^4 * (((h+t)^2:ℕ):ℝ) / n)
      ((t:ℝ) * min (ε^2) (ε^4*m/n)) ≤ 1/1000000000000) :
    ¬ Raw n h m t ε (Model.Levels 1) := by
  have hscore : Budget.flatScore n h m t ε ≤ 1/10^12 := by
    norm_num [Budget.flatScore] at hb ⊢
    exact hb
  exact fun hraw => Joint.one_level_lower hn he he' hscore (profile_iff.mp hraw)

end Audit

#print axioms Audit.all_iff
#print axioms Audit.profile_iff
#print axioms Audit.lower
#print axioms Audit.restricted
#print axioms Audit.challenge
#print axioms Audit.flat

namespace Audit
open Joint Joint.Model
variable {n h m t : ℕ} {ε : ℝ}

theorem upper (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/4)
    (hb : 100000000 ≤ F n h m t ε) : Raw n h m t ε (fun _ _ => True) := by
  rw [score_eq] at hb
  exact all_iff.mpr (Joint.joint_upper hn he he' ((by norm_num : (10:ℝ)^8 ≤ 100000000).trans hb))

/-! An abstract normal-form check of the interface. A may be the entire type
of proposer strategies with arbitrary memory. J integrates all the coins and
interaction for each fixed strategy, archive and blind sample. The semantic
fact that a particular protocol supplies such J remains an interpretation. -/
theorem no_strategy (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/4)
    (hb : F n h m t ε ≤ 1/100000000000000)
    {A : Type*} (J : D n h → A → D n t → ℝ) (H : D n h → D n m → A)
    (ht : ∀ u a v, 0 ≤ J u a v ∧ J u a v ≤ 1)
    (hs : ∀ p, pmf p → ∀ a : D n h → A,
      (∑ u, wt p p h u * ∑ v, wt p p t v * J u (a u) v) ≤ 1/3)
    (hc : ∀ p q, pmf p → pmf q → (∑ j, |p j - q j|) / 2 ≥ ε →
      (∑ u, wt p q h u * ∑ s, wt p q m s * ∑ v, wt p q t v * J u (H u s) v) ≥ 2/3) :
    False := by
  exact lower hn he he' hb ⟨fun z => J z.1 (H z.1 z.2.1) z.2.2, fun _ => ht _ _ _,
    fun p hp d => hs p hp (fun u => H u (d u)), fun p q hp hq hd _ => hc p q hp hq hd⟩

theorem wtLaw {p q : Fin n → ℝ} (hp : pmf p) (hq : pmf q) (k : ℕ) :
    Law (wt p q k) := by
  refine ⟨fun x => mul_nonneg (Finset.prod_nonneg fun i _ => hp.1 (x.1 i))
    (Finset.prod_nonneg fun i _ => hq.1 (x.2 i)), ?_⟩
  have h := sumSplit p q k (fun _ => 1)
  rw [Decision.accept_const (sample_law ((pmf_iff _).mp hp) ((pmf_iff _).mp hq) k)] at h
  simp only [mul_one] at h
  exact h ▸ hasSum_fintype _

/-- All archive-only randomized strategies are covered after committing to one report. -/
theorem one_report {p : Fin n → ℝ} (hn : 2 ≤ n) (hp : pmf p) (f : Triple n h m t → ℝ)
    (hs : ∀ d, nullPay p d f ≤ 1/3) (K : D n h → D n m → ℝ)
    (hK : ∀ u s, 0 ≤ K u s) (hm : ∀ u, ∑ s, K u s = 1) :
    (∑ u, wt p p h u * ∑ s, K u s * ∑ v, wt p p t v * f (u,s,v)) ≤ 1/3 := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hs' : Decision.TableSound (wt p p h) (fun _ => wt p p t) f (1/3) := by
    intro d
    simpa only [accept,tsum_fintype,Decision.payoff,nullPay] using hs d
  have hu (u : D n h) : Law (K u) := ⟨hK u, hm u ▸ hasSum_fintype _⟩
  have hh := (Decision.public_minimax (wtLaw hp hp h) (fun _ => wt p p t) f (1/3)).1.mp hs' K hu
  rw [Decision.accept_experiment] at hh
  simpa only [accept,tsum_fintype,Decision.payoff] using hh

/-! Nonvacuity, boundary and label checks. -/
theorem separated_exists (hn : 2 ≤ n) (he : ε ≤ 1/4) :
    ∃ p q : Fin n → ℝ, pmf p ∧ pmf q ∧ (∑ i, |p i - q i|) / 2 ≥ ε ∧ Levels 1 p q := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,hn⟩
  have hij : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  refine ⟨Decision.point i,Decision.point j,(pmf_iff _).mpr (Decision.law_point _),
    (pmf_iff _).mpr (Decision.law_point _),?_,levels_point hij le_rfl⟩
  change ε ≤ Model.dist _ _
  rw [dist_point hij]
  linarith only [he]

theorem labels :
    let p := Decision.point (0 : Fin 2)
    let q := Decision.point (1 : Fin 2)
    wt p q 1 (fun _ => 0, fun _ => 1) = 1 ∧
    wt p q 1 (fun _ => 1, fun _ => 0) = 0 := by
  simp [wt,Decision.point]

theorem empty (p q : Fin n → ℝ) (u : D n 0) : wt p q 0 u = 1 := by
  simp [wt]

theorem badLaw : ¬ Law (fun i : Fin 2 => if i = 0 then (2 : ℝ) else -1) := by
  intro hp
  have := hp.1 1
  norm_num at this

theorem no_trusted_any_history (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/4) :
    ¬ Raw n 0 m 0 ε (fun _ _ => True) := by
  apply lower hn he he'
  simp [F]

theorem equality14 : F 100 99 1 1 (1/10000) = 1/100000000000000 ∧
    ¬ Raw 100 99 1 1 (1/10000) (fun _ _ => True) := by
  have hF : F 100 99 1 1 (1/10000) = 1/100000000000000 := by norm_num [F, min_def, max_def]
  exact ⟨hF,lower (by norm_num) (by norm_num) (by norm_num) hF.le⟩

theorem equality24 : F 10000 9999 1 1 (1/10000000) = 1/1000000000000000000000000 ∧
    ¬ Raw 10000 9999 1 1 (1/10000000) (fun _ _ => True) := by
  have hF : F 10000 9999 1 1 (1/10000000) = 1/1000000000000000000000000 := by
    norm_num [F, min_def, max_def]
  exact ⟨hF,challenge (by norm_num) (by norm_num) (by norm_num) hF.le⟩

theorem odd_sparse_short : ¬ Raw 10000000000001 1 1 1 (1/4) (fun _ _ => True) := by
  apply challenge (by norm_num) (by norm_num) le_rfl
  norm_num [F, min_def, max_def]

theorem odd_sparse_long : ¬ Raw 10000000000001 0 10000000000001 1 (1/1000000)
    (fun _ _ => True) := by
  apply challenge (by norm_num) (by norm_num) (by norm_num)
  norm_num [F, min_def, max_def]

theorem odd_no_report : ¬ Raw 3 0 0 1 (1/1000000) (fun _ _ => True) := by
  apply challenge (by norm_num) (by norm_num) (by norm_num)
  norm_num [F, min_def, max_def]

theorem no_blind (m : ℕ) : ¬ Raw 2 1 m 0 (1/1000000) (fun _ _ => True) := by
  apply challenge (by norm_num) (by norm_num) (by norm_num)
  norm_num [F, min_def, max_def]

theorem possible_no_blind : Raw 2 1000000 0 0 (1/4) (fun _ _ => True) := by
  apply upper (by norm_num) (by norm_num) le_rfl
  norm_num [F, min_def, max_def]

theorem possible_by_history :
    Raw 1000000000000 0 16000000000000 1600000000 (1/4) (fun _ _ => True) := by
  apply upper (by norm_num) (by norm_num) le_rfl
  norm_num [F, min_def, max_def]

end Audit

#print axioms Audit.upper
#print axioms Audit.no_strategy
#print axioms Audit.one_report
#print axioms Audit.separated_exists
#print axioms Audit.labels
#print axioms Audit.empty
#print axioms Audit.badLaw
#print axioms Audit.no_trusted_any_history
#print axioms Audit.equality14
#print axioms Audit.equality24
#print axioms Audit.odd_sparse_short
#print axioms Audit.odd_sparse_long
#print axioms Audit.odd_no_report
#print axioms Audit.no_blind
#print axioms Audit.possible_no_blind
#print axioms Audit.possible_by_history

/-!
Adversarial quantifier checks at the actual 1/3 threshold. Each public,
private and blind block has exactly one ordered observation from each of
two fixed sources on a binary alphabet. The examples concern soundness only.
-/
namespace Audit
open Joint
abbrev BitPair := D 2 1
def bit (a b : Fin 2) : BitPair := (fun _ => a, fun _ => b)
def fair (_ : Fin 2) : ℝ := 1/2

theorem fairPmf : pmf fair := by
  constructor
  · intro i
    norm_num [fair]
  · norm_num [fair,Fin.sum_univ_two]

def bitEquiv : (Fin 2 × Fin 2) ≃ BitPair where
  toFun z := bit z.1 z.2
  invFun u := (u.1 0,u.2 0)
  left_inv _ := rfl
  right_inv u := by
    ext i <;> have h : i = 0 := Subsingleton.elim _ _ <;> simp [h,bit]

def avg (p : Fin 2 → ℝ) (g : BitPair → ℝ) := ∑ x, wt p p 1 x * g x

theorem expand (p : Fin 2 → ℝ) (g : BitPair → ℝ) :
    avg p g = (p 0 * p 0 * g (bit 0 0) + p 0 * p 1 * g (bit 0 1)) +
      (p 1 * p 0 * g (bit 1 0) + p 1 * p 1 * g (bit 1 1)) := by
  rw [avg, ← bitEquiv.sum_comp, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two,bitEquiv,wt,bit]

theorem avg_const {p : Fin 2 → ℝ} (hp : pmf p) (c : ℝ) : avg p (fun _ => c) = c := by
  rw [avg, ← Finset.sum_mul, Decision.mass (wtLaw hp hp 1), one_mul]

def guess (x s : BitPair) : ℝ :=
  if x.1 0 ≠ x.2 0 ∧ s.1 0 = x.1 0 then 1 else 0

theorem fixed (p : Fin 2 → ℝ) (s : BitPair) :
    avg p (fun x => guess x s) = p 0 * p 1 := by
  have h : s.1 0 = 0 ∨ s.1 0 = 1 := by omega
  rw [expand]
  rcases h with h|h <;> simp [guess,bit,h,mul_comm]

theorem fixed_size {p : Fin 2 → ℝ} (hp : pmf p) : p 0 * p 1 ≤ 1/3 := by
  have h := hp.2
  rw [Fin.sum_univ_two] at h
  nlinarith only [sq_nonneg (p 0 - p 1), congrArg (fun x => x^2) h]

theorem adapt : avg fair (fun x => guess x x) = 1/2 := by
  rw [expand]
  norm_num [guess,bit,fair]

/-- Every fixed report passes, while the legal archive-copy table fails. -/
theorem fixed_not_enough :
    let f := fun z : Triple 2 1 1 1 => guess z.1 z.2.1
    (∀ p, pmf p → ∀ s, nullPay p (fun _ => s) f ≤ 1/3) ∧ nullPay fair id f = 1/2 := by
  intro f
  constructor
  · intro p hp s
    change avg p (fun u => avg p (fun _ => guess u s)) ≤ 1/3
    simp only [avg_const hp, fixed]
    exact fixed_size hp
  · change avg fair (fun u => avg fair (fun _ => guess u u)) = 1/2
    simp only [avg_const fairPmf,adapt]

/-- A valid size bound can fail conditional on a positive-mass archive. -/
theorem no_pointwise_requirement :
    let f := fun z : Triple 2 1 1 1 => guess z.1 (bit 0 0)
    (∀ p, pmf p → ∀ d, nullPay p d f ≤ 1/3) ∧
    wt fair fair 1 (bit 0 1) = 1/4 ∧
    (∀ s, avg fair (fun v => f (bit 0 1,s,v)) = 1) := by
  intro f
  refine ⟨?_, ?_, ?_⟩
  · intro p hp d
    change avg p (fun u => avg p (fun _ => guess u (bit 0 0))) ≤ 1/3
    simp only [avg_const hp, fixed]
    exact fixed_size hp
  · norm_num [wt,fair]
  · intro s
    change avg fair (fun _ => guess (bit 0 1) (bit 0 0)) = 1
    rw [avg_const fairPmf]
    simp [guess,bit]

/-- The illegal blind-copy table attains 1/2, yet every public table passes. -/
theorem blind_oracle_too_strong :
    let f := fun z : Triple 2 1 1 1 => guess z.2.2 z.2.1
    (∀ p, pmf p → ∀ d, nullPay p d f ≤ 1/3) ∧
    avg fair (fun u => avg fair (fun v => f (u,v,v))) = 1/2 := by
  intro f
  constructor
  · intro p hp d
    change avg p (fun u => avg p (fun v => guess v (d u))) ≤ 1/3
    simp only [fixed,avg_const hp]
    exact fixed_size hp
  · change avg fair (fun _ => avg fair (fun v => guess v v)) = 1/2
    rw [avg_const fairPmf,adapt]

end Audit
#print axioms Audit.fixed_not_enough
#print axioms Audit.no_pointwise_requirement
#print axioms Audit.blind_oracle_too_strong
