module

public import Joint.Decision
public import Joint.Charge

@[expose] public section

/-!
# From randomized observations to fixed-size decisions

The hidden count spaces need no finiteness or support assumptions. At the
null the count report may use the whole public count, but the blind count is
independent of both. A public-string table suffices for the upper bound even
when the extracted public string loses information about the public count.
-/

noncomputable section
namespace Joint.Bridge
open Decision

variable {X Y Z U S V : Type*}

/-- Independently generate the three finite strings, then run the fixed test. -/
def lift (da : X → U → ℝ) (db : Y → S → ℝ) (dc : Z → V → ℝ)
    (f : U × S × V → ℝ) (xyz : X × Y × Z) : ℝ :=
  accept (outer (da xyz.1) (outer (db xyz.2.1) (dc xyz.2.2))) f

/-- Only the public count is available to the count report kernel. -/
def withReport (a : X → ℝ) (W : X → Y → ℝ) (c : Z → ℝ) (xyz : X × Y × Z) : ℝ :=
  a xyz.1 * (W xyz.1 xyz.2.1 * c xyz.2.2)

variable {a : X → ℝ} {b : Y → ℝ} {c : Z → ℝ} {W : X → Y → ℝ}
variable {da : X → U → ℝ} {db : Y → S → ℝ} {dc : Z → V → ℝ}
variable {p : U → ℝ} {q : S → ℝ} {r : V → ℝ} {f : U × S × V → ℝ}

theorem test_lift (hda : ∀ x, Law (da x)) (hdb : ∀ y, Law (db y))
    (hdc : ∀ z, Law (dc z)) (hf : Test f) : Test (lift da db dc f) :=
  fun xyz => accept_range ((hda xyz.1).outer ((hdb xyz.2.1).outer (hdc xyz.2.2))) hf

theorem law_withReport (ha : Law a) (hW : ∀ x, Law (W x)) (hc : Law c) :
    Law (withReport a W c) :=
  ha.cond (s := fun x => outer (W x) c) fun x => (hW x).outer hc

/-- Given the public count, the other two observations factor exactly. -/
private theorem mixture_pair (hb : Law b) (hc : Law c)
    (hdb : ∀ y, Law (db y)) (hdc : ∀ z, Law (dc z)) (p : U → ℝ) :
    mixture (outer b c) (fun yz => outer p (outer (db yz.1) (dc yz.2))) =
      outer p (outer (mixture b db) (mixture c dc)) := by
  funext t
  let g := fun y => db y t.2.1
  let h := fun z => dc z t.2.2
  have hg : Test g := fun y => law_test (hdb y) _
  have hh : Test h := fun z => law_test (hdc z) _
  change (∑' yz, outer b c yz * (p t.1 * outer g h yz)) =
    p t.1 * (accept b g * accept c h)
  rw [← accept_outer hb hc hg hh]
  unfold accept
  rw [← tsum_mul_left]
  exact tsum_congr fun _ => mul_left_comm _ _ _

variable [Fintype U] [Fintype S] [Fintype V]

/-- First integrate the blind count and the simulated report given the public
count. The blind observation has the same law in every resulting finite game. -/
theorem accept_withReport (ha : Law a) (hW : ∀ x, Law (W x)) (hc : Law c)
    (hda : ∀ x, Law (da x)) (hdb : ∀ y, Law (db y)) (hdc : ∀ z, Law (dc z))
    (hf : Test f) :
    accept (withReport a W c) (lift da db dc f) =
      accept a (fun x => accept (outer (da x) (outer (mixture (W x) db) (mixture c dc))) f) := by
  have hs := test_summable (law_withReport ha hW hc) (test_lift hda hdb hdc hf)
  unfold accept
  rw [hs.tsum_prod]
  apply tsum_congr
  intro x
  let k := fun yz : Y × Z => outer (da x) (outer (db yz.1) (dc yz.2))
  have hk : ∀ yz, Law (k yz) := fun yz => (hda x).outer ((hdb yz.1).outer (hdc yz.2))
  change _ = a x * accept (outer (da x) (outer (mixture (W x) db) (mixture c dc))) f
  rw [← mixture_pair (hW x) hc hdb hdc, accept_mixture ((hW x).outer hc) hk]
  change _ = a x * ∑' yz, outer (W x) c yz * accept (k yz) f
  rw [← tsum_mul_left]
  exact tsum_congr fun _ => mul_assoc _ _ _

/-- Independent counts induce independent finite observations. -/
theorem accept_lift (ha : Law a) (hb : Law b) (hc : Law c)
    (hda : ∀ x, Law (da x)) (hdb : ∀ y, Law (db y)) (hdc : ∀ z, Law (dc z))
    (hf : Test f) :
    accept (outer a (outer b c)) (lift da db dc f) =
      accept (outer (mixture a da) (outer (mixture b db) (mixture c dc))) f := by
  refine (accept_withReport ha (W := fun _ => b) (fun _ => hb) hc hda hdb hdc hf).trans ?_
  have he (d : U → ℝ) :
      accept (outer d (outer (mixture b db) (mixture c dc))) f =
        accept d (fun u => accept (mixture b db) (payoff (fun _ => mixture c dc) f u)) :=
    accept_experiment d (fun _ => mixture b db) (fun _ => mixture c dc) f
  simp only [he, accept_mixture ha hda]

/-- The best finite response bounds all hidden report kernels, including those
that use information discarded by the public observation. -/
theorem accept_withReport_le_best [Nonempty S]
    (ha : Law a) (hW : ∀ x, Law (W x)) (hc : Law c)
    (hda : ∀ x, Law (da x)) (hdb : ∀ y, Law (db y)) (hdc : ∀ z, Law (dc z))
    (hf : Test f) :
    accept (withReport a W c) (lift da db dc f) ≤
      accept (mixture a da) (best (fun _ => mixture c dc) f) := by
  rw [accept_withReport ha hW hc hda hdb hdc hf, accept_mixture ha hda]
  have hblind := law_mixture hc hdc
  have hreport (x : X) := law_mixture (hW x) hdb
  have hbest : Test (best (fun _ => mixture c dc) f) := by
    obtain ⟨d, hd⟩ := best_attained (fun _ => mixture c dc) f
    intro u
    rw [← hd u]
    exact accept_range hblind (fun v => hf (u, d u, v))
  exact (test_summable ha (fun x => accept_range
      ((hda x).outer ((hreport x).outer hblind)) hf)).tsum_le_tsum
    (fun x => mul_le_mul_of_nonneg_left
      (randomized_le_best (hda x) (k := fun _ => mixture (W x) db)
        (q := fun _ => mixture c dc) (f := f) (fun _ => hreport x)) (ha.1 x))
    (test_summable ha (fun x => accept_range (hda x) hbest))

omit [Fintype U] [Fintype V] in
private theorem outer_dom {p' : U → ℝ} {r' : V → ℝ} {s t : ℝ}
    (hp' : Law p') (hr : Law r) (ht : 0 ≤ t)
    (h₁ : ∀ u, s * p u ≤ p' u) (h₂ : ∀ v, t * r v ≤ r' v)
    (uv : U × V) : s * t * outer p r uv ≤ outer p' r' uv := by
  unfold outer
  rw [mul_mul_mul_comm]
  exact mul_le_mul (h₁ _) (h₂ _) (mul_nonneg ht (hr.1 _)) (hp'.1 _)

/-- Three independent minorization bounds multiply. -/
theorem lift_complete_bound {i j k β : ℝ}
    (ha : Law a) (hb : Law b) (hc : Law c)
    (hda : ∀ x, Law (da x)) (hdb : ∀ y, Law (db y)) (hdc : ∀ z, Law (dc z))
    (hp : Law p) (hq : Law q) (hr : Law r) (hf : Test f)
    (hi : i ∈ Set.Icc (0 : ℝ) 1) (hj : j ∈ Set.Icc (0 : ℝ) 1) (hk : k ∈ Set.Icc (0 : ℝ) 1)
    (hA : ∀ u, i * p u ≤ mixture a da u)
    (hB : ∀ s, j * q s ≤ mixture b db s)
    (hC : ∀ v, k * r v ≤ mixture c dc v)
    (htrue : β ≤ accept (outer p (outer q r)) f) :
    β - (1 - i * (j * k)) ≤ accept (outer a (outer b c)) (lift da db dc f) := by
  rw [accept_lift ha hb hc hda hdb hdc hf]
  have ht := (mul_le_of_le_one_right hj.1 hk.2).trans hj.2
  have hprod := (mul_le_of_le_one_right hi.1 ht).trans hi.2
  have hm := law_mixture ha hda
  have hn := law_mixture hb hdb
  have hdom := outer_dom hm (hq.outer hr) (mul_nonneg hj.1 hk.1) hA
    (outer_dom hn hr hk.1 hB hC)
  exact (sub_le_sub_right htrue _).trans
    (restrict_error (hm.outer (hn.outer (law_mixture hc hdc))) (hp.outer (hq.outer hr))
      hf hprod hdom).1

/-- Honest fixed-budget completeness, with one unit of loss per thousand
for each extracted string. -/
theorem lift_complete
    (ha : Law a) (hb : Law b) (hc : Law c)
    (hda : ∀ x, Law (da x)) (hdb : ∀ y, Law (db y)) (hdc : ∀ z, Law (dc z))
    (hp : Law p) (hq : Law q) (hr : Law r) (hf : Test f)
    (hA : ∀ u, 0.999 * p u ≤ mixture a da u)
    (hB : ∀ s, 0.999 * q s ≤ mixture b db s)
    (hC : ∀ v, 0.999 * r v ≤ mixture c dc v)
    (htrue : 2/3 ≤ accept (outer p (outer q r)) f) :
    2/3 - 3/1000 ≤ accept (outer a (outer b c)) (lift da db dc f) := by
  have h : (0.999 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  exact le_trans (by norm_num)
    (lift_complete_bound ha hb hc hda hdb hdc hp hq hr hf h h h hA hB hC htrue)

omit [Fintype S] in
private theorem accept_at_table (p : U → ℝ) (r : V → ℝ) (f : U × S × V → ℝ) (d : U → S) :
    accept (outer p r) (fun uv => f (uv.1, d uv.1, uv.2)) =
      accept p (fun u => payoff (fun _ => r) f u (d u)) := by
  simp only [accept, outer, payoff, tsum_fintype, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

variable [Nonempty S]

/-- Choose the table optimal for the *extracted* blind law. For this one
table, the fixed-law guarantee applies and the public and blind lower bounds
multiply. The complementary test controls the upper tail in `restrict_error`. -/
theorem best_sound_bound {p' : U → ℝ} {r' : V → ℝ} {i k α : ℝ}
    (hp' : Law p') (hr' : Law r') (hp : Law p) (hr : Law r) (hf : Test f)
    (hi : i ∈ Set.Icc (0 : ℝ) 1) (hk : k ∈ Set.Icc (0 : ℝ) 1)
    (hA : ∀ u, i * p u ≤ p' u) (hC : ∀ v, k * r v ≤ r' v)
    (hs : TableSound p (fun _ => r) f α) :
    accept p' (best (fun _ => r') f) ≤ α + (1 - i * k) := by
  obtain ⟨d, hd⟩ := best_attained (fun _ => r') f
  have ht : Test (fun uv : U × V => f (uv.1, d uv.1, uv.2)) := fun _ => hf _
  have hprod := (mul_le_of_le_one_right hi.1 hk.2).trans hi.2
  have hm := (restrict_error (hp'.outer hr') (hp.outer hr) ht hprod
    (outer_dom hp' hr hk.1 hA hC)).2
  simp only [accept_at_table, hd] at hm
  exact hm.trans (add_le_add_left (hs d) _)

/-- The report can be arbitrary. There is no extraction loss for that row. -/
theorem lift_sound_bound {i k α : ℝ}
    (ha : Law a) (hW : ∀ x, Law (W x)) (hc : Law c)
    (hda : ∀ x, Law (da x)) (hdb : ∀ y, Law (db y)) (hdc : ∀ z, Law (dc z))
    (hp : Law p) (hr : Law r) (hf : Test f)
    (hi : i ∈ Set.Icc (0 : ℝ) 1) (hk : k ∈ Set.Icc (0 : ℝ) 1)
    (hA : ∀ u, i * p u ≤ mixture a da u) (hC : ∀ v, k * r v ≤ mixture c dc v)
    (hs : TableSound p (fun _ => r) f α) :
    accept (withReport a W c) (lift da db dc f) ≤ α + (1 - i * k) :=
  (accept_withReport_le_best ha hW hc hda hdb hdc hf).trans
    (best_sound_bound (law_mixture ha hda) (law_mixture hc hdc) hp hr hf hi hk hA hC hs)

/-- Fixed-budget soundness, charging only the public and blind strings. -/
theorem lift_sound
    (ha : Law a) (hW : ∀ x, Law (W x)) (hc : Law c)
    (hda : ∀ x, Law (da x)) (hdb : ∀ y, Law (db y)) (hdc : ∀ z, Law (dc z))
    (hp : Law p) (hr : Law r) (hf : Test f)
    (hA : ∀ u, 0.999 * p u ≤ mixture a da u)
    (hC : ∀ v, 0.999 * r v ≤ mixture c dc v)
    (hs : TableSound p (fun _ => r) f (1/3)) :
    accept (withReport a W c) (lift da db dc f) ≤ 1/3 + 2/1000 := by
  have h : (0.999 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  exact (lift_sound_bound ha hW hc hda hdb hdc hp hr hf h h hA hC hs).trans (by norm_num)

end Joint.Bridge

#print axioms Joint.Bridge.test_lift
#print axioms Joint.Bridge.law_withReport
#print axioms Joint.Bridge.accept_withReport
#print axioms Joint.Bridge.accept_lift
#print axioms Joint.Bridge.accept_withReport_le_best
#print axioms Joint.Bridge.lift_complete_bound
#print axioms Joint.Bridge.lift_complete
#print axioms Joint.Bridge.best_sound_bound
#print axioms Joint.Bridge.lift_sound_bound
#print axioms Joint.Bridge.lift_sound
