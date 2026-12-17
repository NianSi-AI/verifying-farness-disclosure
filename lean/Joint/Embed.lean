module

public import Joint.Model

@[expose] public section

/-!
# Exact reduction to a paired alphabet

An injection can leave letters unused. Both laws put zero mass on all unused
letters. In a fixed labelled string, flip the second source coordinates and
then embed every letter. This deterministic transformation preserves the
honest experiment exactly. The null argument extends an arbitrary report
table on the smaller archive space, without giving it access to blind data.
-/

noncomputable section
namespace Joint.Model
open scoped Classical

variable {X : Type*} {n N h m t : ℕ} {ε : ℝ}

/-- The original labelled sample is normalized for every per-source budget. -/
theorem sample_law [Fintype X] {p q : X → ℝ} (hp : Law p) (hq : Law q) (k : ℕ) :
    Law (sample p q k) := by
  let r (j : Fin (2*k)) (a : X) := if j.val < k then p a else q a
  have hr (j : Fin (2*k)) : Law (r j) := by
    by_cases hj : j.val < k
    · simpa only [r, ite_eq_left hj] using hp
    · simpa only [r, ite_eq_right hj] using hq
  refine ⟨fun x => Finset.prod_nonneg fun j _ => (hr j).1 (x j), ?_⟩
  have hm : ∑ x, sample p q k x = 1 := by
    change ∑ x : Sample X k, ∏ j, r j (x j) = 1
    rw [← Fintype.prod_sum r]
    simp only [Decision.mass (hr _), Finset.prod_const_one]
  exact hm ▸ hasSum_fintype _

theorem flip_flip (x : Letter N) : flip (flip x) = x := by
  simp [flip]

theorem flip_law {p : Letter N → ℝ} (hp : Law p) : Law (fun i => p (flip i)) := by
  let e : Letter N ≃ Letter N := ⟨flip, flip, flip_flip, flip_flip⟩
  exact ⟨fun i => hp.1 _, e.hasSum_iff.mpr hp.2⟩

namespace PairEmbedding

/-- Zero extension on unused letters, including the odd leftover letter. -/
def pad (e : Letter N ↪ X) (p : Letter N → ℝ) : X → ℝ :=
  Function.extend e p (fun _ => 0)

theorem pad_apply (e : Letter N ↪ X) (p : Letter N → ℝ) (i : Letter N) :
    pad e p (e i) = p i :=
  e.injective.extend_apply _ _ _

theorem pad_zero (e : Letter N ↪ X) (p : Letter N → ℝ) {y : X}
    (hy : y ∉ Set.range e) : pad e p y = 0 :=
  Function.extend_apply' _ _ _ hy

theorem pad_law [Fintype X] (e : Letter N ↪ X) {p : Letter N → ℝ} (hp : Law p) :
    Law (pad e p) := by
  constructor
  · intro y
    by_cases hy : y ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hy
      rw [pad_apply]
      exact hp.1 _
    · rw [pad_zero _ _ hy]
  · have hm : ∑ y, pad e p y = 1 := by
      rw [← Fintype.sum_of_injective e e.injective p (pad e p)
        (fun _ hy => pad_zero e p hy) (fun _ => (pad_apply e p _).symm)]
      exact Decision.mass hp
    exact hm ▸ hasSum_fintype _

theorem pad_dist [Fintype X] (e : Letter N ↪ X) (p q : Letter N → ℝ) :
    dist (pad e p) (pad e q) = dist p q := by
  unfold dist
  congr 1
  symm
  apply Fintype.sum_of_injective e e.injective
  · intro y hy
    rw [pad_zero _ _ hy, pad_zero _ _ hy, sub_zero, abs_zero]
  · intro i
    rw [pad_apply, pad_apply]

/-- The second half of the input string is flipped before embedding. -/
def encode (e : Letter N ↪ X) (k : ℕ) : Sample (Letter N) k ↪ Sample X k where
  toFun x j := e (if j.val < k then x j else flip (x j))
  inj' := by
    intro x y hxy
    funext j
    have hj := e.injective (congrFun hxy j)
    by_cases h : j.val < k
    · simpa only [ite_eq_left h] using hj
    · simpa only [ite_eq_right h, flip_flip] using congrArg flip hj

theorem encode_apply (e : Letter N ↪ X) (k : ℕ) (x : Sample (Letter N) k)
    (j : Fin (2*k)) :
    encode e k x j = e (if j.val < k then x j else flip (x j)) :=
  rfl

theorem sample_encode (e : Letter N ↪ X) (p : Letter N → ℝ) (k : ℕ)
    (x : Sample (Letter N) k) :
    sample (pad e p) (pad e (fun i => p (flip i))) k (encode e k x) =
      tensor p (2*k) x := by
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j.val < k <;> simp [encode_apply, hj, pad_apply, flip_flip]

/-- Every string of nonzero mass has a preimage. This includes `k = 0`. -/
theorem sample_zero (e : Letter N ↪ X) (p q : Letter N → ℝ) (k : ℕ)
    {y : Sample X k} (hy : y ∉ Set.range (encode e k)) :
    sample (pad e p) (pad e q) k y = 0 := by
  by_contra hn
  have hcoord (j : Fin (2*k)) : ∃ a, e a = y j := by
    by_contra he
    apply hn
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [pad_zero e p he, pad_zero e q he, ite_self]
  choose x hx using hcoord
  apply hy
  refine ⟨fun j => if j.val < k then x j else flip (x j), ?_⟩
  funext j
  by_cases hj : j.val < k <;> simp [encode_apply, hj, flip_flip, hx]

theorem accept_encode [Fintype X] (e : Letter N ↪ X) (p : Letter N → ℝ) (k : ℕ)
    (f : Sample X k → ℝ) :
    accept (sample (pad e p) (pad e (fun i => p (flip i))) k) f =
      accept (tensor p (2*k)) (fun x => f (encode e k x)) := by
  simp only [accept, tsum_fintype]
  symm
  apply Fintype.sum_of_injective (encode e k) (encode e k).injective
  · intro y hy
    rw [sample_zero _ _ _ _ hy, zero_mul]
  · intro x
    rw [sample_encode]

/-- Pull the same test back in all three positions. -/
def pull (e : Letter N ↪ X) (f : Sample X h × Sample X m × Sample X t → ℝ)
    (z : Sample (Letter N) h × Sample (Letter N) m × Sample (Letter N) t) : ℝ :=
  f (encode e h z.1, encode e m z.2.1, encode e t z.2.2)

theorem honest [Fintype X] (e : Letter N ↪ X) (p : Letter N → ℝ)
    (f : Sample X h × Sample X m × Sample X t → ℝ) :
    let r := pad e p
    let s := pad e (fun i => p (flip i))
    accept (outer (sample r s h) (outer (sample r s m) (sample r s t))) f =
      accept (outer (tensor p (2*h)) (outer (tensor p (2*m)) (tensor p (2*t)))) (pull e f) := by
  intro r s
  change accept (Decision.experiment (sample r s h) (fun _ => sample r s m)
      (fun _ => sample r s t)) f =
    accept (Decision.experiment (tensor p (2*h)) (fun _ => tensor p (2*m))
      (fun _ => tensor p (2*t))) (pull e f)
  simp only [Decision.accept_experiment, Decision.payoff, r, s, accept_encode]
  rfl

/-- The report table on embedded archives uses only their preimages. On
other archives the table can return any string; those archives have mass zero. -/
theorem sound [Fintype X] [Nonempty X] (e : Letter N ↪ X) (p : Letter N → ℝ)
    (hsym : ∀ i, p (flip i) = p i)
    (f : Sample X h × Sample X m × Sample X t → ℝ) (α : ℝ)
    (hs : Decision.TableSound (sample (pad e p) (pad e p) h)
      (fun _ => sample (pad e p) (pad e p) t) f α) :
    Decision.TableSound (tensor p (2*h)) (fun _ => tensor p (2*t)) (pull e f) α := by
  intro d
  have h0 (k : ℕ) (g : Sample X k → ℝ) :
      accept (sample (pad e p) (pad e p) k) g =
        accept (tensor p (2*k)) (fun x => g (encode e k x)) := by
    simpa only [hsym] using accept_encode e p k g
  let d' := Function.extend (encode e h) (fun u => encode e m (d u))
    (fun _ _ => Classical.arbitrary X)
  simpa only [Decision.payoff, h0, d', (encode e h).injective.extend_apply, pull] using hs d'

/-- The alphabet can always accommodate its floor number of pairs. -/
theorem exists_embedding (n : ℕ) : Nonempty (Letter (n / 2) ↪ Fin n) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fin, Nat.mul_comm]
  exact Nat.mul_div_le n 2

end PairEmbedding

open PairEmbedding

/-- Restriction to any collection of disjoint pairs without rescaling TV,
the two decision thresholds, or any of the three sample budgets. -/
theorem Feasible.paired_of_embedding (hf : Feasible n h m t ε)
    (e : Letter N ↪ Fin n) (hn : 0 < n) : Paired N h m t ε := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨f,ht,hs,hc⟩ := hf
  refine ⟨pull e f, fun _ => ht _, ?_, ?_⟩
  · intro p hp hsym
    exact sound e p hsym f _ (hs _ (pad_law e hp))
  · intro p hp hd
    have hd' : ε ≤ dist (pad e p) (pad e (fun i => p (flip i))) := by
      rwa [pad_dist]
    exact (hc _ _ (pad_law e hp) (pad_law e (flip_law hp)) hd').trans_eq (honest e p f)

/-- Use all but at most one letter of the original alphabet. -/
theorem Feasible.paired (hf : Feasible n h m t ε) (hn : 2 ≤ n) :
    Paired (n / 2) h m t ε := by
  obtain ⟨e⟩ := exists_embedding n
  exact hf.paired_of_embedding e (by omega)

/-! ## The boundary without blind data -/

/-- Ordinary two-sample testing based on the public archive alone. -/
def ArchiveOnly (n h : ℕ) (ε : ℝ) : Prop :=
  ∃ g : Sample (Fin n) h → ℝ, Test g ∧
    (∀ p : Fin n → ℝ, Law p → accept (sample p p h) g ≤ 1/3) ∧
    (∀ p q : Fin n → ℝ, Law p → Law q → ε ≤ dist p q →
      2/3 ≤ accept (sample p q h) g)

private theorem archive_marginal {U S V : Type*} (p : U → ℝ) {q : S × V → ℝ}
    (hq : Law q) : Decision.publicMarginal (outer p q) = p := by
  funext u
  simp only [Decision.publicMarginal, outer, tsum_mul_left, hq.2.tsum_eq, mul_one]

/-- With no blind samples, even unrestricted histories have no effect on
feasibility. In particular the public test works for all pairs at once. -/
theorem no_blind_iff (hn : 0 < n) : Feasible n h m 0 ε ↔ ArchiveOnly n h ε := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let : Unique (Sample (Fin n) 0) := inferInstanceAs (Unique (Fin 0 → Fin n))
  let I := {p : Fin n → ℝ // Law p}
  let J := {pq : (Fin n → ℝ) × (Fin n → ℝ) //
    Law pq.1 ∧ Law pq.2 ∧ ε ≤ dist pq.1 pq.2}
  let a (j : J) (k : ℕ) := sample j.val.1 j.val.2 k
  have ha (j : J) (k : ℕ) : Law (a j k) := sample_law j.property.1 j.property.2.1 k
  have htail (j : J) := Decision.law_outer (ha j m) (ha j 0)
  have hiff := Decision.no_blind_iff
    (fun i : I => sample_law i.property i.property h)
    (fun i _ => sample_law i.property i.property 0)
    (fun j : J => Decision.law_outer (ha j h) (htail j)) (1/3) (2/3)
  simp only [archive_marginal _ (htail _)] at hiff
  simpa only [Feasible, ArchiveOnly, I, J, a, Subtype.forall, Prod.forall, and_imp] using hiff

/-- Distinct point masses realize the maximal total variation. -/
theorem dist_point [Fintype X] {i j : X} (hij : i ≠ j) :
    dist (Decision.point i) (Decision.point j) = 1 := by
  have h (x : X) :
      |Decision.point i x - Decision.point j x| = Decision.point i x + Decision.point j x := by
    by_cases hi : i = x
    · subst x
      simp [Decision.point, Ne.symm hij]
    · rw [show Decision.point i x = 0 by simp [Decision.point, hi]]
      simp only [zero_sub, abs_neg, abs_of_nonneg ((Decision.law_point j).1 x), zero_add]
  unfold dist
  simp only [h, Finset.sum_add_distrib, Decision.mass (Decision.law_point _)]
  norm_num

/-- With both trusted strings empty, the two thresholds conflict for every
history budget, already on a two-letter subalphabet. -/
theorem no_trusted (hn : 2 ≤ n) (he : ε ≤ 1) : ¬ Feasible n 0 m 0 ε := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, hn⟩
  have hij : i ≠ j := by
    intro h
    exact Nat.zero_ne_one (congrArg Fin.val h)
  intro hf
  obtain ⟨g,_,hs,hc⟩ := (no_blind_iff (by omega)).mp hf
  have hu := hs _ (Decision.law_point i)
  have hl := hc _ _ (Decision.law_point i) (Decision.law_point j)
    (he.trans_eq (dist_point hij).symm)
  have heq (p q : Fin n → ℝ) : sample p q 0 = fun _ => 1 := by
    funext x
    simp [sample]
  rw [heq] at hl hu
  exact (by norm_num : ¬ (2/3 : ℝ) ≤ 1/3) (hl.trans hu)

end Joint.Model

#print axioms Joint.Model.sample_law
#print axioms Joint.Model.Feasible.paired
#print axioms Joint.Model.no_blind_iff
#print axioms Joint.Model.no_trusted
