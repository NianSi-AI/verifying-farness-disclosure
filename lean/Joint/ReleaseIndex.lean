module

public import Joint.RowExclusion

@[expose] public section

/-!
# The infimum over finite atomic designs

No minimizing design is assumed. The same table works simultaneously
above the cutoff for every number of levels and every separation.
-/
noncomputable section
namespace Joint.Stage
open Rows.Grid

variable {R M n s : ℕ} {ε : ℝ} {S : Plan R M}

/-- The order of quantifiers is infimum outside the time sum. Each
finite atomic design has fewer than s distinct positive locations
with positive weight. Repeated locations and zero weights are allowed. -/
def releaseIndex (S : Plan R M) (s n : ℕ) (ε : ℝ) :=
  sInf (Set.range (fun ν : Design s => priceSum S ν n ε))

theorem empty_design (hs : 1 ≤ s) : Nonempty (Design s) :=
  ⟨⟨0,fun _ => 0,fun _ => 0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    by simp,∅,by simp; omega,fun i => Fin.elim0 i⟩⟩

theorem index_le (S : Plan R M) (ν : Design s) (hn : 2 ≤ n) (ε : ℝ) :
    releaseIndex S s n ε ≤ priceSum S ν n ε := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine csInf_le ?_ (Set.mem_range_self ν)
  refine ⟨0,?_⟩
  rintro _ ⟨μ,rfl⟩
  exact Finset.sum_nonneg fun i _ =>
    (μ.price_bounds hp ε (zero_lt_one.trans_le (length_bounds S i).1)).1

theorem index_above (hn : 2 ≤ n) {C : ℝ} (h : C ≤ releaseIndex S s n ε) :
    AboveCutoff s n ε S.H C :=
  fun ν => h.trans (index_le S ν hn ε)

theorem index_below (hs : 1 ≤ s) {C : ℝ}
    (h : ∀ ν : Design s, C ≤ priceSum S ν n ε) :
    C ≤ releaseIndex S s n ε := by
  obtain ⟨ν⟩ := empty_design hs
  refine le_csInf ⟨_,Set.mem_range_self ν⟩ ?_
  rintro _ ⟨μ,rfl⟩
  exact h μ

theorem deterministic_exists (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/4)
    (h : 5*10^15 ≤ releaseIndex S s n ε) : Draw.Works S s n ε := by
  obtain ⟨f,hf,_,hs,hp⟩ := deterministic_upper n hn S
  refine ⟨f,hf,?_,?_⟩
  · intro p h₁ _ a ha
    exact (hs p h₁ a ha).trans (by norm_num)
  · intro p q h₁ h₂ h₃ h₄
    exact le_trans (by norm_num : (2:ℝ)/3 ≤ 19/20)
      (hp s ε he he' (index_above hn h) p q h₁ h₂ h₄ h₃)

end Joint.Stage
#print axioms Joint.Stage.deterministic_exists
