module

public import Joint.Bilateral
public import Joint.Flat

@[expose] public section

/-!
# Matching restrictions on absolute mass levels
The first two lower bounds still hold when equality nulls are subject to
the very same bound on the number of distinct positive pooled masses.
-/

noncomputable section
namespace Joint
open Model Budget
open scoped Classical

variable {N n h m t k : ℕ} {ε : ℝ}

namespace Budget.Hyp
variable (H : Hyp n N h m t ε)

theorem uniform_bilateral_gap (hk : 1 ≤ k) (hp : PairedBilateral k N h m t ε) :
    ∃ g : (Fin N → Cell) → ℝ, Test g ∧
      28/100 < accept (tensor (H.archive.genuine H.training H.blind) N) g -
        accept (tensor (H.archive.plainFake H.training H.blind) N) g := by
  obtain ⟨W,hW,hw⟩ := H.uniform_sim
  have hs : ({1/(N:ℝ)} : Finset ℝ).card ≤ k := by rwa [Finset.card_singleton]
  have hmem (j : Bool) : H.uniform.u j ∈ ({1/(N:ℝ)} : Finset ℝ) :=
    Finset.mem_singleton_self _
  have hg := H.uniform.bilateral_gap hW hs hmem hp
  change ∃ g : (Fin N → Cell) → ℝ, Test g ∧
    28/100 < accept (tensor (H.uniform.realCell (a h) (y m) (z t)) N) g -
      accept (tensor (H.uniform.simCell (a h) (z t) W) N) g at hg
  rwa [H.uniform_real,hw] at hg

theorem fixed_bilateral_gap (hp : PairedBilateral 3 N h m t ε) :
    ∃ g : (Fin N → Cell) → ℝ, Test g ∧
      28/100 < accept (tensor H.realCounts N) g -
        accept (tensor H.fakeCounts N) g := by
  rw [realCounts,fakeCounts]
  by_cases hs : x h t < (N:ℝ)/10^6
  · rw [dite_eq_left hs,dite_eq_left hs]
    let P := H.sparse hs
    obtain ⟨W,hW,hw⟩ := P.prior_sim H.he
    obtain ⟨s,hk,hu⟩ := P.prior_mass H.he
    have hg := (P.prior H.he).bilateral_gap hW hk hu hp
    change ∃ g : (Fin N → Cell) → ℝ, Test g ∧
      28/100 < accept (tensor ((P.prior H.he).realCell (a h) (y m) (z t)) N) g -
        accept (tensor ((P.prior H.he).simCell (a h) (z t) W) N) g at hg
    rw [P.prior_real H.he,hw] at hg
    exact hg
  · rw [dite_eq_right hs,dite_eq_right hs]
    exact H.uniform_bilateral_gap (by norm_num) hp

end Budget.Hyp

/-- Impossibility even if the alternative is promised to have at most
three different nonzero values of the pooled mass. The null obeys the same promise. -/
theorem three_level_bilateral_lower (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/4)
    (hF : score n h m t ε ≤ 1 / 10^14) : ¬ Bilateral 3 n h m t ε := by
  intro hp
  by_cases hr : 0 < h+t
  · have H := of_budgets (m := m) hn he he' hr
    obtain ⟨g,hg,hgap⟩ := H.fixed_bilateral_gap (hp.paired hn)
    have hsmall := (le_abs_self _).trans_lt (H.count_bound hF hg)
    linarith only [hgap,hsmall]
  · have hh : h = 0 := by omega
    have ht : t = 0 := by omega
    subst h t
    exact no_trusted_bilateral hn (by linarith only [he']) (by norm_num) hp

/-- Impossibility with a single positive pooled mass on the alternative
and on equality nulls, including zero budgets and odd alphabets. -/
theorem one_level_bilateral_lower {n h m t : ℕ} {ε : ℝ} (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/4)
    (hF : Budget.flatScore n h m t ε ≤ 1 / 10^12) : ¬ Model.Bilateral 1 n h m t ε := by
  intro hp
  by_cases hr : 0 < h+t
  · have H := of_budgets (m := m) hn he he' hr
    obtain ⟨g,hg,hgap⟩ := H.uniform_bilateral_gap le_rfl (hp.paired hn)
    have hsmall := (le_abs_self _).trans_lt (H.flat_test hF hg)
    linarith only [hgap,hsmall]
  · have hh : h = 0 := by omega
    have ht : t = 0 := by omega
    subst h t
    exact no_trusted_bilateral hn (by linarith only [he']) le_rfl hp

end Joint
#print axioms Joint.one_level_bilateral_lower
#print axioms Joint.three_level_bilateral_lower
