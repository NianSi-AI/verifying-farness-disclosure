module

public import Joint.Base

@[expose] public section

/-!
Finite public experiments. The input test already averages all coins and the
interaction for each triple of data strings. At a fixed null, a dishonest party
can use a table of simulated honest histories indexed by the public string.
The blind distribution is held fixed when maximizing over this table.

This file uses finite strings but allows countably supported hidden paths.
-/

noncomputable section
namespace Joint.Decision
open scoped Classical

variable {A U S V I J X Y : Type*} {α β : ℝ}

/-! ### Expectations and probability rows -/

theorem mass [Fintype A] {p : A → ℝ} (hp : Law p) : ∑ a, p a = 1 := by
  simpa only [tsum_fintype] using hp.2.tsum_eq

private theorem law_of_mass [Fintype A] {p : A → ℝ} (hn : ∀ a, 0 ≤ p a)
    (hm : ∑ a, p a = 1) : Law p :=
  ⟨hn, hm ▸ hasSum_fintype p⟩

theorem accept_const {p : A → ℝ} (hp : Law p) (c : ℝ) :
    accept p (fun _ => c) = c := by
  simp only [accept, tsum_mul_right, hp.2.tsum_eq, one_mul]

theorem accept_mono [Fintype A] {p f g : A → ℝ} (hp : Law p)
    (h : ∀ a, f a ≤ g a) : accept p f ≤ accept p g := by
  simp only [accept, tsum_fintype]
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (hp.1 a)

theorem test_summable {p f : A → ℝ} (hp : Law p) (hf : Test f) :
    Summable (fun a => p a * f a) :=
  Summable.of_nonneg_of_le (fun a => mul_nonneg (hp.1 a) (hf a).1)
    (fun a => mul_le_of_le_one_right (hp.1 a) (hf a).2) hp.2.summable

theorem accept_range {p f : A → ℝ} (hp : Law p) (hf : Test f) :
    0 ≤ accept p f ∧ accept p f ≤ 1 := by
  refine ⟨tsum_nonneg fun a => mul_nonneg (hp.1 a) (hf a).1, ?_⟩
  exact ((test_summable hp hf).tsum_le_tsum
    (fun a => mul_le_of_le_one_right (hp.1 a) (hf a).2) hp.2.summable).trans_eq hp.2.tsum_eq

/-- Dirac row, including choices made by a deterministic report table. -/
def point (a b : A) : ℝ := if a = b then 1 else 0

theorem law_point [Fintype A] (a : A) : Law (point a) := by
  apply law_of_mass
  · intro b
    simp only [point]
    split <;> norm_num
  · simp [point]

theorem accept_point [Fintype A] (a : A) (f : A → ℝ) : accept (point a) f = f a := by
  simp [accept, tsum_fintype, point, ite_mul]

/-! ### The quantifier order at a fixed null -/

/-- The report row and the real blind row are conditionally independent given
the public string. In particular the third factor cannot depend on the report. -/
def experiment (p : U → ℝ) (k : U → S → ℝ) (q : U → V → ℝ)
    (z : U × S × V) : ℝ :=
  p z.1 * (k z.1 z.2.1 * q z.1 z.2.2)

/-- Conditional acceptance for one report, averaging over the blind data. -/
def payoff (q : U → V → ℝ) (f : U × S × V → ℝ) (u : U) (s : S) : ℝ :=
  accept (q u) fun v => f (u, s, v)

def TableSound (p : U → ℝ) (q : U → V → ℝ) (f : U × S × V → ℝ) (α : ℝ) : Prop :=
  ∀ d : U → S, accept p (fun u => payoff q f u (d u)) ≤ α

def KernelSound (p : U → ℝ) (q : U → V → ℝ) (f : U × S × V → ℝ) (α : ℝ) : Prop :=
  ∀ k : U → S → ℝ, (∀ u, Law (k u)) → accept (experiment p k q) f ≤ α

/-- The maximum is inside the archive expectation and outside the blind one. -/
def best [Fintype S] [Nonempty S] (q : U → V → ℝ) (f : U × S × V → ℝ) (u : U) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (payoff q f u)

section Finite
variable [Fintype U] [Fintype S] [Fintype V]
variable {p : U → ℝ} {k : U → S → ℝ} {q : U → V → ℝ} {f : U × S × V → ℝ}

theorem accept_experiment (p : U → ℝ) (k : U → S → ℝ) (q : U → V → ℝ)
    (f : U × S × V → ℝ) :
    accept (experiment p k q) f = accept p fun u => accept (k u) (payoff q f u) := by
  simp only [accept, payoff, experiment, tsum_fintype, Fintype.sum_prod_type,
    Finset.mul_sum, mul_assoc]

theorem law_experiment (hp : Law p) (hk : ∀ u, Law (k u)) (hq : ∀ u, Law (q u)) :
    Law (experiment p k q) := by
  refine law_of_mass (fun z => mul_nonneg (hp.1 _) (mul_nonneg ((hk _).1 _) ((hq _).1 _))) ?_
  simp only [experiment, Fintype.sum_prod_type, ← Finset.mul_sum, mass (hq _),
    mul_one, mass (hk _), mass hp]

theorem kernel_to_table (h : KernelSound p q f α) : TableSound p q f α := by
  intro d
  have hd := h (fun u => point (d u)) (fun _ => law_point _)
  simpa only [accept_experiment, accept_point] using hd

variable [Nonempty S]

omit [Fintype U] [Fintype V] in
theorem best_attained (q : U → V → ℝ) (f : U × S × V → ℝ) :
    ∃ d : U → S, ∀ u, payoff q f u (d u) = best q f u := by
  have h (u : U) : ∃ s, payoff q f u s = best q f u := by
    obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (payoff q f u)
    exact ⟨s, hs.symm⟩
  exact Classical.axiomOfChoice h

omit [Fintype U] [Fintype V] in
theorem table_to_best (h : TableSound p q f α) : accept p (best q f) ≤ α := by
  obtain ⟨d, hd⟩ := best_attained q f
  simpa only [hd] using h d

theorem randomized_le_best (hp : Law p) (hk : ∀ u, Law (k u)) :
    accept (experiment p k q) f ≤ accept p (best q f) := by
  rw [accept_experiment]
  apply accept_mono hp
  intro u
  calc
    accept (k u) (payoff q f u) ≤ accept (k u) (fun _ => best q f u) :=
      accept_mono (hk u) fun s => Finset.le_sup' _ (Finset.mem_univ s)
    _ = _ := accept_const (hk u) _

/-- A single maximizing table attains the upper bound on every randomized
report. No soundness assumption conditional on each individual archive is used.
The equivalence even holds for arbitrary real scores and arbitrary blind weights. -/
theorem public_minimax (hp : Law p) (q : U → V → ℝ) (f : U × S × V → ℝ) (α : ℝ) :
    (TableSound p q f α ↔ KernelSound p q f α) ∧
      (KernelSound p q f α ↔ accept p (best q f) ≤ α) := by
  have h : accept p (best q f) ≤ α → KernelSound p q f α :=
    fun hb _ hk => (randomized_le_best hp hk).trans hb
  exact ⟨⟨fun ht => h (table_to_best ht), kernel_to_table⟩,
    ⟨fun hr => table_to_best (kernel_to_table hr), h⟩⟩

end Finite

/-! ### No blind samples

Quantify over all null and alternative indices simultaneously. The same public
test works for every index, even if honest histories were correlated with the
archive in an arbitrary manner. -/

def publicMarginal (r : U × S × V → ℝ) (u : U) : ℝ := ∑' sv, r (u, sv)

section ZeroBlind
variable [Fintype U] [Fintype S] [Fintype V]

theorem accept_publicMarginal (r : U × S × V → ℝ) (g : U → ℝ) :
    accept (publicMarginal r) g = accept r (fun z => g z.1) := by
  simp only [accept, publicMarginal, tsum_fintype, Fintype.sum_prod_type, Finset.sum_mul]

theorem law_publicMarginal {r : U × S × V → ℝ} (hr : Law r) : Law (publicMarginal r) := by
  apply law_of_mass (fun _ => tsum_nonneg fun _ => hr.1 _)
  simpa only [publicMarginal, tsum_fintype, Fintype.sum_prod_type] using mass hr

variable [Nonempty S] [Unique V]

def publicEnvelope (f : U × S × V → ℝ) (u : U) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun s => f (u, s, default)

omit [Fintype U] in
theorem best_unique {q : U → V → ℝ} (hq : ∀ u, Law (q u)) (f : U × S × V → ℝ) :
    best q f = publicEnvelope f := by
  funext u
  have h : q u default = 1 := by simpa only [Fintype.sum_unique] using mass (hq u)
  unfold best publicEnvelope payoff
  simp only [accept, tsum_fintype, Fintype.sum_unique, h, one_mul]

/-- With a singleton blind alphabet, the table constraints and all honest
power constraints hold for some test iff one common archive-only test suffices.
There is no loss of either threshold. -/
theorem no_blind_iff {p : I → U → ℝ} {q : I → U → V → ℝ}
    {a : J → U × S × V → ℝ} (hp : ∀ i, Law (p i)) (hq : ∀ i u, Law (q i u))
    (ha : ∀ j, Law (a j)) (α β : ℝ) :
    (∃ f : U × S × V → ℝ, Test f ∧ (∀ i, TableSound (p i) (q i) f α) ∧
      (∀ j, β ≤ accept (a j) f)) ↔
    (∃ g : U → ℝ, Test g ∧ (∀ i, accept (p i) g ≤ α) ∧
      (∀ j, β ≤ accept (publicMarginal (a j)) g)) := by
  constructor
  · rintro ⟨f, hf, hn, hc⟩
    have major (z : U × S × V) : f z ≤ publicEnvelope f z.1 := by
      rcases z with ⟨u,s,v⟩
      rw [Unique.eq_default v]
      exact Finset.le_sup' (fun s => f (u,s,default)) (Finset.mem_univ s)
    refine ⟨publicEnvelope f, ?_, ?_, ?_⟩
    · intro u
      obtain ⟨s⟩ := ‹Nonempty S›
      exact ⟨(hf (u,s,default)).1.trans (major _),
        Finset.sup'_le _ _ fun s _ => (hf (u,s,default)).2⟩
    · intro i
      rw [← best_unique (hq i)]
      obtain ⟨h₁,h₂⟩ := public_minimax (hp i) (q i) f α
      exact h₂.mp (h₁.mp (hn i))
    · intro j
      rw [accept_publicMarginal]
      exact (hc j).trans (accept_mono (ha j) major)
  · rintro ⟨g, hg, hn, hc⟩
    refine ⟨fun z => g z.1, fun z => hg z.1, ?_, ?_⟩
    · intro i d
      simpa only [payoff, accept_const (hq i _)] using hn i
    · intro j
      rw [← accept_publicMarginal]
      exact hc j

end ZeroBlind

/-! ### Mixtures with a possibly countable latent variable -/

def mixture (p : X → ℝ) (k : X → A → ℝ) (a : A) : ℝ :=
  accept p fun x => k x a

theorem law_test {p : A → ℝ} (hp : Law p) : Test p := by
  intro a
  exact ⟨hp.1 a, (hp.2.summable.le_tsum a (fun b _ => hp.1 b)).trans_eq hp.2.tsum_eq⟩

section Mixture
variable [Fintype A] {p : X → ℝ} {k : X → A → ℝ}

theorem accept_mixture (hp : Law p) (hk : ∀ x, Law (k x)) (f : A → ℝ) :
    accept (mixture p k) f = accept p (fun x => accept (k x) f) := by
  have h (a : A) : Summable (fun x => p x * k x a * f a) :=
    (test_summable hp (fun x => law_test (hk x) a)).mul_right _
  simp only [mixture, accept, tsum_fintype, Finset.mul_sum, ← mul_assoc, ← tsum_mul_right]
  exact (Summable.tsum_finsetSum (f := fun a x => p x * k x a * f a)
    (fun a _ => h a)).symm

theorem law_mixture (hp : Law p) (hk : ∀ x, Law (k x)) : Law (mixture p k) := by
  refine law_of_mass (fun a => tsum_nonneg fun x => mul_nonneg (hp.1 x) ((hk x).1 a)) ?_
  have h := accept_mixture hp hk (fun _ => 1)
  simp only [accept_const (hk _), accept_const hp] at h
  simpa only [accept, tsum_fintype, mul_one] using h

end Mixture

/-! ### Independent paths and disintegration at the true prefix -/

theorem law_outer {p : X → ℝ} {q : Y → ℝ} (hp : Law p) (hq : Law q) :
    Law (outer p q) := by
  have hn : 0 ≤ outer p q := fun _ => mul_nonneg (hp.1 _) (hq.1 _)
  have row (x : X) : HasSum (fun y => outer p q (x,y)) (p x) := by
    simpa only [outer, mul_one] using hq.2.mul_left (p x)
  have he : (fun x => ∑' y, outer p q (x,y)) = p := funext fun x => (row x).tsum_eq
  have hs := (summable_prod_of_nonneg hn).mpr
    ⟨fun x => (row x).summable, by rw [he]; exact hp.2.summable⟩
  have hm := hs.tsum_prod
  rw [he, hp.2.tsum_eq] at hm
  exact ⟨hn, hm ▸ hs.hasSum⟩

theorem accept_outer {p f : X → ℝ} {q g : Y → ℝ} (hp : Law p) (hq : Law q)
    (hf : Test f) (hg : Test g) :
    accept (outer p q) (outer f g) = accept p f * accept q g := by
  have ht : Test (outer f g) := fun z =>
    ⟨mul_nonneg (hf _).1 (hg _).1,
      (mul_le_of_le_one_right (hf z.1).1 (hg z.2).2).trans (hf z.1).2⟩
  unfold accept
  rw [(test_summable (law_outer hp hq) ht).tsum_prod]
  calc
    _ = ∑' x, ∑' y, (p x * f x) * (q y * g y) := by
      apply tsum_congr
      intro x
      apply tsum_congr
      intro y
      exact mul_mul_mul_comm (p x) (q y) (f x) (g y)
    _ = _ := by simp only [tsum_mul_left, tsum_mul_right]

/-- Law of a finite extraction from a random path of unrestricted length. -/
def extract (p : X → ℝ) (a : X → U) : U → ℝ := mixture p fun x => point (a x)

/-- Posterior over the full public path from a real prefix. At zero probability
prefixes the prior supplies a total kernel without changing the joint law. -/
def posterior (p : X → ℝ) (a : X → U) (u : U) (x : X) : ℝ :=
  if extract p a u = 0 then p x else p x * point (a x) u / extract p a u

/-- The simulator first extends the public prefix using its posterior and then
runs the prescribed pathwise history generator. It has no blind input. -/
def simulate (p : X → ℝ) (a : X → U) (w : X → S → ℝ) (u : U) : S → ℝ :=
  mixture (posterior p a u) w

section Prefix
variable {p : X → ℝ} {q : Y → ℝ} {w : X → S → ℝ}
variable [Fintype U]

theorem law_extract (hp : Law p) (a : X → U) : Law (extract p a) :=
  law_mixture hp fun _ => law_point _

theorem law_posterior (hp : Law p) (a : X → U) (u : U) :
    Law (posterior p a u) := by
  unfold posterior
  by_cases hz : extract p a u = 0
  · simpa only [ite_eq_left hz] using hp
  have hs : HasSum (fun x => p x * point (a x) u) (extract p a u) :=
    (test_summable hp (fun x => law_test (law_point (a x)) u)).hasSum
  simp only [ite_eq_right hz]
  refine ⟨fun x => div_nonneg (mul_nonneg (hp.1 x) ((law_point _).1 _))
    ((law_extract hp a).1 u), ?_⟩
  simpa only [div_self hz] using hs.div_const (extract p a u)

theorem posterior_recovers (hp : Law p) (a : X → U) (u : U) (x : X) :
    extract p a u * posterior p a u x = p x * point (a x) u := by
  unfold posterior
  by_cases hz : extract p a u = 0
  · have hs := test_summable hp (fun y => law_test (law_point (a y)) u)
    have hn (y : X) : 0 ≤ p y * point (a y) u :=
      mul_nonneg (hp.1 y) ((law_point _).1 _)
    have hle : p x * point (a x) u ≤ extract p a u :=
      hs.le_tsum x (fun y _ => hn y)
    rw [hz, zero_mul]
    exact le_antisymm (hn x) (hle.trans_eq hz)
  · rw [ite_eq_right hz]
    field_simp

theorem law_simulate [Fintype S] (hp : Law p) (hw : ∀ x, Law (w x)) (a : X → U)
    (u : U) : Law (simulate p a w u) :=
  law_mixture (law_posterior hp a u) hw

theorem simulate_recovers (hp : Law p) (a : X → U) (w : X → S → ℝ) (u : U) (s : S) :
    extract p a u * simulate p a w u s =
      accept p (fun x => point (a x) u * w x s) := by
  simp only [simulate, mixture, accept, ← tsum_mul_left, ← mul_assoc, posterior_recovers hp]

end Prefix

/-- Extract public and blind strings from independent paths and generate the
history from the public path alone. Any history ordering or filling belongs in
the row w, hence need not be correct on an event of large probability. -/
def prefixChannel (a : X → U) (b : Y → V) (w : X → S → ℝ) (z : X × Y) :
    U × S × V → ℝ :=
  experiment (point (a z.1)) (fun _ => w z.1) (fun _ => point (b z.2))

section Paths
variable [Fintype U] [Fintype S] [Fintype V]
variable {p : X → ℝ} {q : Y → ℝ} {w : X → S → ℝ}

theorem law_prefixChannel (hw : ∀ x, Law (w x)) (a : X → U) (b : Y → V) (z : X × Y) :
    Law (prefixChannel a b w z) :=
  law_experiment (law_point _) (fun _ => hw z.1) (fun _ => law_point _)

omit [Fintype S] in
/-- Exact equality of the full visible laws. The prefix-only simulation on
the right uses no variable from the blind path, including its length. -/
theorem disintegrate (hp : Law p) (hq : Law q) (hw : ∀ x, Law (w x))
    (a : X → U) (b : Y → V) :
    mixture (outer p q) (prefixChannel a b w) =
      experiment (extract p a) (simulate p a w) (fun _ => extract q b) := by
  funext z
  rcases z with ⟨u,s,v⟩
  have hx : Test (fun x => point (a x) u * w x s) := fun x =>
    ⟨mul_nonneg ((law_point _).1 _) ((hw x).1 _),
     (mul_le_of_le_one_right ((law_point _).1 _) (law_test (hw x) s).2).trans
       (law_test (law_point _) _).2⟩
  have hy : Test (fun y => point (b y) v) := fun _ => law_test (law_point _) _
  have h := accept_outer hp hq hx hy
  change _ = extract p a u * (simulate p a w u s * extract q b v)
  rw [← mul_assoc, simulate_recovers hp]
  unfold outer at h ⊢
  simpa only [mixture, prefixChannel, experiment, mul_assoc, extract] using h

theorem path_sound [Nonempty S] (hp : Law p) (hq : Law q)
    (hw : ∀ x, Law (w x)) {a : X → U} {b : Y → V} {f : U × S × V → ℝ}
    (hn : TableSound (extract p a) (fun _ => extract q b) f α) :
    accept (mixture (outer p q) (prefixChannel a b w)) f ≤ α := by
  rw [disintegrate hp hq hw]
  exact (public_minimax (law_extract hp a) _ _ _).1.mp hn _ (law_simulate hp hw a)

end Paths

/-! ### Conditioning on sufficient lengths

For an ordered path, the extraction may return a fallback on shortage. Only
its conditional distribution given sufficient length needs to be the real
fixed-budget one. A zero-probability conditioning event incurs full unit cost.
-/

/-- The event E need not be observable to either player. -/
def prob (p : X → ℝ) (E : X → Prop) : ℝ :=
  extract p (fun x => decide (E x)) true

def given (p : X → ℝ) (E : X → Prop) : X → ℝ :=
  posterior p (fun x => decide (E x)) true

theorem prob_eq (p : X → ℝ) (E : X → Prop) :
    prob p E = accept p (fun x => if E x then 1 else 0) := by
  simp [prob, extract, mixture, point]

theorem prob_range {p : X → ℝ} (hp : Law p) (E : X → Prop) :
    0 ≤ prob p E ∧ prob p E ≤ 1 :=
  law_test (law_extract hp _) _

theorem law_given {p : X → ℝ} (hp : Law p) (E : X → Prop) : Law (given p E) :=
  law_posterior hp _ _

theorem given_mass {p : X → ℝ} (hp : Law p) (E : X → Prop) (x : X) :
    prob p E * given p E x = if E x then p x else 0 := by
  unfold prob given
  rw [posterior_recovers hp]
  simp [point, mul_ite]

theorem given_le {p : X → ℝ} (hp : Law p) (E : X → Prop) (x : X) :
    prob p E * given p E x ≤ p x := by
  rw [given_mass hp]
  split
  · exact le_rfl
  · exact hp.1 x

section Restriction
variable {p q f : X → ℝ} {r : ℝ}

private theorem complement (hp : Law p) (hf : Test f) :
    accept p (fun x => 1 - f x) = 1 - accept p f := by
  simpa only [accept, mul_sub, mul_one] using
    (hp.2.sub (test_summable hp hf).hasSum).tsum_eq

private theorem accept_domination (hp : Law p) (hq : Law q) (hf : Test f)
    (h : ∀ x, r * q x ≤ p x) : r * accept q f ≤ accept p f := by
  unfold accept
  rw [← tsum_mul_left]
  apply ((test_summable hq hf).mul_left r).tsum_le_tsum _ (test_summable hp hf)
  intro x
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x) (hf x).1

/-- A common subdistribution of mass r loses at most 1-r in either
direction on a randomized test. -/
theorem restrict_error (hp : Law p) (hq : Law q) (hf : Test f)
    (hr : r ≤ 1) (h : ∀ x, r * q x ≤ p x) :
    accept q f - (1-r) ≤ accept p f ∧ accept p f ≤ accept q f + (1-r) := by
  obtain ⟨h₀,h₁⟩ := accept_range hq hf
  constructor
  · exact le_trans (by nlinarith only [hr,h₁]) (accept_domination hp hq hf h)
  · have hc : Test (fun x => 1 - f x) :=
      fun x => ⟨sub_nonneg.mpr (hf x).2, sub_le_self _ (hf x).1⟩
    have ha := accept_domination hp hq hc h
    rw [complement hp hf, complement hq hf] at ha
    nlinarith only [ha, hr, h₀]

theorem mixture_restrict [Fintype A] {k : X → A → ℝ} {t : A → ℝ}
    (hp : Law p) (hq : Law q) (hk : ∀ x, Law (k x)) (ht : Test t)
    (hr : r ≤ 1) (h : ∀ x, r * q x ≤ p x) :
    accept (mixture q k) t - (1-r) ≤ accept (mixture p k) t ∧
      accept (mixture p k) t ≤ accept (mixture q k) t + (1-r) := by
  rw [accept_mixture hp hk, accept_mixture hq hk]
  exact restrict_error hp hq (fun x => accept_range (hk x) ht) hr h

end Restriction

/-- Sufficiency of correctness conditional on good length for an honest
experiment. The latent variable may carry the full aligned collection of paths. -/
theorem complete_on [Fintype A] {p : X → ℝ} {k : X → A → ℝ} {f : A → ℝ}
    (hp : Law p) (hk : ∀ x, Law (k x)) (hf : Test f) (E : X → Prop)
    (hc : β ≤ accept (mixture (given p E) k) f) :
    β - (1 - prob p E) ≤ accept (mixture p k) f :=
  (sub_le_sub_right hc _).trans
    (mixture_restrict hp (law_given hp E) hk hf (prob_range hp E).2 (given_le hp E)).1

section PrefixBound
variable [Fintype U] [Fintype S] [Nonempty S] [Fintype V]
variable {p : X → ℝ} {q : Y → ℝ} {w : X → S → ℝ} {f : U × S × V → ℝ}

/-- At fixed null, good-length archive and blind paths have the true prefix
laws. The two events involve their own paths only. No event about the
simulated history is needed. The first bound keeps the exact joint loss. -/
theorem path_sound_on (hp : Law p) (hq : Law q) (hw : ∀ x, Law (w x)) (hf : Test f)
    {a : X → U} {b : Y → V} (E : X → Prop) (F : Y → Prop)
    (hn : TableSound (extract (given p E) a) (fun _ => extract (given q F) b) f α) :
    accept (mixture (outer p q) (prefixChannel a b w)) f ≤ α + (1 - prob p E * prob q F) ∧
      accept (mixture (outer p q) (prefixChannel a b w)) f ≤
        α + ((1 - prob p E) + (1 - prob q F)) := by
  obtain ⟨he₀,he₁⟩ := prob_range hp E
  obtain ⟨hf₀,hf₁⟩ := prob_range hq F
  have hpe := law_given hp E
  have hqf := law_given hq F
  have hr : prob p E * prob q F ≤ 1 := (mul_le_of_le_one_right he₀ hf₁).trans he₁
  have hdom (z : X × Y) :
      prob p E * prob q F * outer (given p E) (given q F) z ≤ outer p q z := by
    unfold outer
    rw [mul_mul_mul_comm]
    exact mul_le_mul (given_le hp E _) (given_le hq F _)
      (mul_nonneg hf₀ (hqf.1 _)) (hp.1 _)
  have htest := (mixture_restrict (law_outer hp hq) (law_outer hpe hqf)
    (law_prefixChannel hw a b) hf hr hdom).2
  have h := htest.trans (add_le_add_left (path_sound hpe hqf hw hn) _)
  exact ⟨h, h.trans (add_le_add_right (by nlinarith only [he₁, hf₁]) _)⟩

end PrefixBound

/-! ### Mixture separation

Each fixed null can use a different simulation, even when different latent
indices induce the same pair of distributions. The weighting is performed
only after applying the fixed-index guarantees. -/

private theorem accept_add [Fintype A] (p f g : A → ℝ) :
    accept p (fun a => f a + g a) = accept p f + accept p g := by
  simp only [accept, tsum_fintype, mul_add, Finset.sum_add_distrib]

private theorem accept_scale (p f : A → ℝ) (c : ℝ) :
    accept p (fun a => f a * c) = accept p f * c := by
  simp only [accept, ← mul_assoc, tsum_mul_right]

section Separation
variable [Fintype I] [Fintype J] [Fintype A]
variable {π : I → ℝ} {ρ : J → ℝ} {n : I → A → ℝ} {a : J → A → ℝ}
variable {f : A → ℝ} {e : I → ℝ} {d : J → ℝ} {G : J → Prop} {γ η ξ : ℝ}

/-- Averaged loss budgets suffice. Completeness need only hold on the good
alternative indices. Nonnegativity prevents cancellation on the others. -/
theorem mixture_gap (hπ : Law π) (hρ : Law ρ) (hn : ∀ i, Law (n i)) (ha : ∀ j, Law (a j))
    (hf : Test f) (hβ : 0 ≤ β) (hG : γ ≤ prob ρ G)
    (hs : ∀ i, accept (n i) f ≤ α + e i)
    (hc : ∀ j, G j → β - d j ≤ accept (a j) f)
    (hd : ∀ j, 0 ≤ d j) (he : accept π e ≤ η) (hl : accept ρ d ≤ ξ) :
    γ * β - ξ - (α + η) ≤ accept (mixture ρ a) f - accept (mixture π n) f := by
  rw [accept_mixture hπ hn, accept_mixture hρ ha]
  have h₁ : accept π (fun i => accept (n i) f) ≤ α + η := by
    calc
      _ ≤ accept π (fun i => α + e i) := accept_mono hπ hs
      _ = α + accept π e := by rw [accept_add, accept_const hπ]
      _ ≤ _ := add_le_add_right he _
  have h₂ : γ * β ≤ accept ρ (fun j => accept (a j) f) + ξ := by
    calc
      _ ≤ prob ρ G * β := mul_le_mul_of_nonneg_right hG hβ
      _ = accept ρ (fun j => (if G j then 1 else 0) * β) := by
        rw [prob_eq, accept_scale]
      _ ≤ accept ρ (fun j => accept (a j) f + d j) := by
        apply accept_mono hρ
        intro j
        split
        · next hj =>
            rw [one_mul]
            exact sub_le_iff_le_add.mp (hc j hj)
        · rw [zero_mul]
          exact add_nonneg (accept_range (ha j) hf).1 (hd j)
      _ = _ + accept ρ d := by rw [accept_add]
      _ ≤ _ := add_le_add_right hl _
  exact sub_le_sub (sub_le_iff_le_add.mpr h₂) h₁

/-- The constants of the six requested strings. -/
theorem mixture_gap_numeric (hπ : Law π) (hρ : Law ρ)
    (hn : ∀ i, Law (n i)) (ha : ∀ j, Law (a j)) (hf : Test f)
    (hG : 0.94 ≤ prob ρ G)
    (hs : ∀ i, accept (n i) f ≤ 1/3 + e i)
    (hc : ∀ j, G j → 2/3 - d j ≤ accept (a j) f)
    (hd : ∀ j, 0 ≤ d j) (he : accept π e ≤ 0.004) (hl : accept ρ d ≤ 0.006) :
    0.28 < accept (mixture ρ a) f - accept (mixture π n) f :=
  lt_of_lt_of_le (by norm_num) (mixture_gap hπ hρ hn ha hf (by norm_num) hG hs hc hd he hl)

end Separation

/-- End-to-end separation on the abstract ordered paths. The inputs about
the path models are the true fixed-budget guarantees on the good events,
the mass of good alternatives and the average shortage budgets. Hidden path
types need no finiteness instance. The null and alternative index spaces
may be different. -/
theorem ordered_prefix_gap {Z : Type*}
    [Fintype I] [Fintype J] [Fintype U] [Fintype S] [Nonempty S] [Fintype V]
    {π : I → ℝ} {ρ : J → ℝ} {p : I → X → ℝ} {q : I → Y → ℝ} {w : I → X → S → ℝ}
    {a : I → X → U} {b : I → Y → V} {E : I → X → Prop} {F : I → Y → Prop}
    {r : J → Z → ℝ} {k : J → Z → U × S × V → ℝ} {H : J → Z → Prop} {G : J → Prop}
    {f : U × S × V → ℝ}
    (hπ : Law π) (hρ : Law ρ) (hp : ∀ i, Law (p i)) (hq : ∀ i, Law (q i))
    (hw : ∀ i x, Law (w i x)) (hr : ∀ j, Law (r j)) (hk : ∀ j z, Law (k j z))
    (hf : Test f) (hG : 0.94 ≤ prob ρ G)
    (hs : ∀ i, TableSound (extract (given (p i) (E i)) (a i))
      (fun _ => extract (given (q i) (F i)) (b i)) f (1/3))
    (hc : ∀ j, G j → 2/3 ≤ accept (mixture (given (r j) (H j)) (k j)) f)
    (he : accept π (fun i => (1 - prob (p i) (E i)) + (1 - prob (q i) (F i))) ≤ 0.004)
    (hd : accept ρ (fun j => 1 - prob (r j) (H j)) ≤ 0.006) :
    0.28 < accept (mixture ρ (fun j => mixture (r j) (k j))) f -
      accept (mixture π (fun i =>
        mixture (outer (p i) (q i)) (prefixChannel (a i) (b i) (w i)))) f := by
  refine mixture_gap_numeric hπ hρ ?_ ?_ hf hG ?_ ?_ ?_ he hd
  · exact fun i => law_mixture (law_outer (hp i) (hq i)) (law_prefixChannel (hw i) _ _)
  · exact fun j => law_mixture (hr j) (hk j)
  · exact fun i => (path_sound_on (hp i) (hq i) (hw i) hf (E i) (F i) (hs i)).2
  · exact fun j hj => complete_on (hr j) (hk j) hf (H j) (hc j hj)
  · exact fun j => sub_nonneg.mpr (prob_range (hr j) (H j)).2

/-- If both trusted strings are empty, even one null and one complete
alternative with separated thresholds are inconsistent. -/
theorem no_trusted_data [Fintype U] [Unique U] [Fintype V] [Unique V]
    [Fintype S] [Nonempty S] {p : U → ℝ} {q : U → V → ℝ} {a : U × S × V → ℝ}
    (hp : Law p) (hq : ∀ u, Law (q u)) (ha : Law a) (h : α < β) :
    ¬ ∃ f, Test f ∧ TableSound p q f α ∧ β ≤ accept a f := by
  rintro ⟨f,hf,hs,hc⟩
  obtain ⟨g,_,hn,ha'⟩ :=
    (no_blind_iff (fun _ : Unit => hp) (fun _ => hq) (fun _ : Unit => ha) α β).mp
      ⟨f,hf,fun _ => hs,fun _ => hc⟩
  have he : p = publicMarginal a := by
    funext u
    rw [Unique.eq_default u]
    have hp' := mass hp
    have ha'' := mass (law_publicMarginal ha)
    rw [Fintype.sum_unique] at hp' ha''
    exact hp'.trans ha''.symm
  rw [he] at hn
  exact h.not_ge ((ha' ()).trans (hn ()))

/-- A strict witness for both quantifier placements. With a fair archive
and blind bit of bias 2/3 the target report is the archive on a true blind
bit, and the constant true otherwise. Fixed reports attain at most 2/3,
archive tables attain 5/6, and a blind-informed oracle attains 1. On one
positive-mass archive the local maximum also exceeds the sound threshold. -/
theorem strict_order_example :
    ∃ (p : Bool → ℝ) (q : Bool → ℝ) (f : Bool × Bool × Bool → ℝ),
      Law p ∧ Law q ∧ Test f ∧
      (∀ s, accept p (fun u => payoff (fun _ => q) f u s) ≤ 2/3) ∧
      (∃ s, accept p (fun u => payoff (fun _ => q) f u s) = 2/3) ∧
      KernelSound p (fun _ => q) f (5/6) ∧
      (∃ d : Bool → Bool, accept p (fun u => payoff (fun _ => q) f u (d u)) = 5/6) ∧
      (∃ d : Bool → Bool → Bool, accept p (fun u => accept q
        (fun v => f (u,d u v,v))) = 1) ∧
      (∃ u, 0 < p u ∧ 5/6 < best (fun _ => q) f u) := by
  let p : Bool → ℝ := fun _ => 1/2
  let q : Bool → ℝ := fun v => if v then 2/3 else 1/3
  let f : Bool × Bool × Bool → ℝ := fun z =>
    if z.2.1 = (if z.2.2 then z.1 else true) then 1 else 0
  have hp : Law p := by
    apply law_of_mass <;> norm_num [p, Fintype.sum_bool]
  have hq : Law q := by
    apply law_of_mass
    · intro v
      cases v <;> norm_num [q]
    · norm_num [q, Fintype.sum_bool]
  refine ⟨p,q,f,hp,hq,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z
    unfold f
    split <;> split <;> norm_num
  · intro s
    cases s <;> norm_num [payoff, accept, tsum_fintype, Fintype.sum_bool, p, q, f]
  · exact ⟨true, by norm_num [payoff, accept, tsum_fintype, Fintype.sum_bool, p, q, f]⟩
  · apply (public_minimax hp _ _ _).1.mp
    intro d
    cases h₁ : d true <;> cases h₂ : d false <;>
      norm_num [payoff, accept, tsum_fintype, Fintype.sum_bool, p, q, f, h₁, h₂]
  · exact ⟨id, by norm_num [payoff, accept, tsum_fintype, Fintype.sum_bool, p, q, f]⟩
  · exact ⟨fun u v => if v then u else true,
      by norm_num [accept, tsum_fintype, Fintype.sum_bool, p, q, f]⟩
  · refine ⟨true, by norm_num [p], ?_⟩
    apply lt_of_lt_of_le _ (Finset.le_sup' (payoff (fun _ => q) f true) (Finset.mem_univ true))
    norm_num [payoff, accept, tsum_fintype, Fintype.sum_bool, q, f]

end Joint.Decision

#print axioms Joint.Decision.public_minimax
#print axioms Joint.Decision.no_blind_iff
#print axioms Joint.Decision.law_mixture
#print axioms Joint.Decision.law_posterior
#print axioms Joint.Decision.simulate_recovers
#print axioms Joint.Decision.disintegrate
#print axioms Joint.Decision.path_sound
#print axioms Joint.Decision.restrict_error
#print axioms Joint.Decision.complete_on
#print axioms Joint.Decision.path_sound_on
#print axioms Joint.Decision.mixture_gap
#print axioms Joint.Decision.mixture_gap_numeric
#print axioms Joint.Decision.ordered_prefix_gap
#print axioms Joint.Decision.no_trusted_data
#print axioms Joint.Decision.strict_order_example
