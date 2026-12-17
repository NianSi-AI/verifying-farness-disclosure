module

public import Joint.ReleaseIndex
public import Joint.DrawPriors

@[expose] public section

/-!
# Converse and two absolute cutoffs for a deterministic schedule

All variables in the comparison, including complete randomized
report tables, live in finite spaces. The original table is required
to be sound only on equality laws that themselves meet the cap.
-/
noncomputable section
namespace Joint.Stage
open Rows Rows.Grid Rows.Grid.Build
variable {R M n s : ℕ} {ε : ℝ} {S : Plan R M}

theorem atomic_lower (hn : 2 ≤ n) (hs : 1 ≤ s) (he : 0 < ε) (he' : ε ≤ 1/4)
    (ν : Design s) (hl : priceSum S ν n ε ≤ 2/10^16) :
    ¬Draw.Works S s n ε := by
  intro hw
  let N := n/2
  have hp : Pairs n N := by unfold N; constructor <;> omega
  let D := layout n N ν S
  by_cases ha : ∃ i, D.early i = true
  · have h₁ := big_N ha
    have hb : 0 < 2*ε := by positivity
    have hs' := line_small hp hb (by linarith only [he']) ha
    have hg := Draw.sparse_gap h₁ hp.fit he he' S D rfl (Build.legal ν hp S) hs'
      (fun j => le_max_left _ _) (share_mass ν hp.posN) (share_total ν hp.posN)
      (share_levels ν N) hw
    exact sparse_exclude ν hp hs' (collect_fees S ν hp he he' hb le_rfl) hl hg
  · have ht : ∀ i, D.early i = false := fun i => Bool.eq_false_iff.mpr (not_exists.mp ha i)
    exact dense_exclude ν hp hs he he' hl ht hw

theorem deterministic_lower (hn : 2 ≤ n) (hs : 1 ≤ s)
    (he : 0 < ε) (he' : ε ≤ 1/4) (hl : releaseIndex S s n ε ≤ 1/10^16) :
    ¬ Draw.Works S s n ε := by
  intro hw
  have hi : 2/10^16 ≤ releaseIndex S s n ε := by
    apply index_below hs
    intro ν
    exact le_of_not_gt fun h => atomic_lower hn hs he he' ν h.le hw
  linarith only [hl,hi]

theorem deterministic_boundary (S : Plan R M) (hn : 2 ≤ n) (hs : 1 ≤ s)
    (he : 0 < ε) (he' : ε ≤ 1/4) :
    (releaseIndex S s n ε ≤ 1/10^16 → ¬ Draw.Works S s n ε) ∧
    (5*10^15 ≤ releaseIndex S s n ε → Draw.Works S s n ε) :=
  ⟨deterministic_lower hn hs he he',deterministic_exists hn he he'⟩

end Joint.Stage
#print axioms Joint.Stage.deterministic_boundary

