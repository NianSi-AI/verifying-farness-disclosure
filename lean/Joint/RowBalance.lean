module

public import Joint.RowNull

@[expose] public section

/-!
# Exact splitting by the latent subtype

The posterior weight has a product identity even on impossible paths.
Each event of positive posterior mass is implemented using the true
trusted law of its subtype and a private predictive rule.
-/
noncomputable section
namespace Joint.Stage.Rows.Line
variable {T : ℕ} {c b : ℝ} (D : Line T)

theorem live_next (c b : ℝ) {i : Fin T} (hw : D.watch i = true) {x : Trace T}
    (hk : watched D.watch i.val x = 0) :
    D.live c b (i.val+1) x = if x i = none then D.emptyWeight c b (i.val+1) else 1 := by
  unfold live
  rw [watched_step,hk,ite_eq_left hw]
  cases x i <;> simp [hits]

theorem live_skip (c b : ℝ) {i : Fin T} (ht : D.auth i = false) (he : D.early i = false)
    (x : Trace T) : D.live c b (i.val+1) x = D.live c b i.val x := by
  simp [live,watched_step,watch,emptyWeight,empty_next,remain,ht,he]

namespace Small
variable {D} (h : D.Small c b)
include h

theorem balanced_step (i : Fin T) (x : Trace T) :
    Balanced (D.live c b i.val x) (D.live c b (i.val+1) x)
      (D.original c b true i x (x i)) (D.original c b false i x (x i))
      (D.incoming c b i x (x i)) := by
  cases ht : D.auth i
  · cases he : D.early i
    · rw [D.live_skip _ _ ht he]
      simp only [original,incoming,ht,he,Bool.false_eq_true,Bool.false_and,ite_false]
      exact balanced_same _ _
    · rw [D.live_early c b i he x]
      by_cases hk : seen i.val x = 0
      · have hw : D.watch i = true := by simp [watch,he]
        have hw' : watched D.watch i.val x = 0 := by rwa [D.watch_initial i he]
        have hm := (post_initial h.weak i.isLt.le x).1 hk
        rw [D.live_next c b hw hw',ite_eq_left hk]
        simp only [original,incoming,ht,he,hk,honest,hm,mul_zero,Bool.false_eq_true,
          ite_false,beq_self_eq_true,Bool.and_self,ite_true]
        have hs : D.emptyWeight c b i.val * (c/D.emptyWeight c b i.val) = c :=
          mul_div_cancel₀ _ (h.weight_pos i.isLt.le).ne'
        have heq : D.emptyMass c b (i.val+1) = D.emptyMass c b i.val -
            (D.emptyMass c b i.val - missing b) * (c/D.emptyWeight c b i.val) := by
          rw [empty_next]
          simp only [remain,ht,he,Bool.false_eq_true,ite_false,ite_true]
          have ha : 0 < D.emptyMass c b i.val - missing b := by
            linarith only [h.empty_large i.isLt.le,(missing_range h.hb' h.hb.le).2]
          have hg := h.empty_pos i.isLt.le
          unfold emptyWeight
          field_simp
        have e := balanced_trial (h.empty_pos i.isLt.le) (h.empty_pos i.isLt) heq (x i)
        unfold emptyWeight at hs e
        rw [hs] at e
        exact e
      · have hw : watched D.watch i.val x ≠ 0 := by rwa [D.watch_initial i he]
        rw [D.live_after c b hw,ite_eq_right hk]
        simp [original,incoming,ht,he,hk,Balanced]
  · have hw : D.watch i = true := by simp [watch,ht]
    by_cases hk : watched D.watch i.val x = 0
    · have heq : D.emptyMass c b (i.val+1) = D.emptyMass c b i.val -
          (D.emptyMass c b i.val - missing b) * inflated c b := by
        rw [empty_next,remain,ite_eq_left ht]
      rw [D.live_next c b hw hk]
      simp only [live,hk,ite_true,original,incoming,ht,reality,Bool.false_eq_true,ite_false]
      exact balanced_trial (h.empty_pos i.isLt.le) (h.empty_pos i.isLt) heq (x i)
    · rw [D.live_after c b hk]
      simp [live,hk,original,incoming,ht,reality,Balanced]

theorem split_run {r : ℕ} (hr : r ≤ T) (x : Trace T) :
    (1-missing b) * run (D.original c b true) r x =
        run (D.incoming c b) r x * D.live c b r x ∧
    missing b * run (D.original c b false) r x =
        run (D.incoming c b) r x * (1-D.live c b r x) := by
  induction r with
  | zero => simp [live_start]
  | succ r ih =>
    let i : Fin T := ⟨r,hr⟩
    obtain ⟨hp,hm⟩ := ih (Nat.le_of_succ_le hr)
    obtain ⟨hp',hm'⟩ := h.balanced_step i x
    rw [show r+1=i.val+1 from rfl,run_step,run_step,run_step]
    constructor
    · rw [← mul_assoc,hp,mul_assoc,hp',mul_assoc]
    · rw [← mul_assoc,hm,mul_assoc,hm',mul_assoc]

theorem split_original (x : Trace T) :
    (1-missing b) * product (D.original c b true) x +
      missing b * product (D.original c b false) x =
      product (D.incoming c b) x := by
  have he := h.split_run le_rfl x
  simp only [run_end] at he
  rw [he.1,he.2]
  ring

end Small
end Joint.Stage.Rows.Line
#print axioms Joint.Stage.Rows.Line.Small.split_run
