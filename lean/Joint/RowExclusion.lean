module

public import Joint.RowAccount
public import Joint.DrawDense

@[expose] public section

/-!
# Incompatibility of a gap and a small total price

Both references are genuine laws. All costs are computed on the
original unconditioned mixtures, before selection of singleton columns.
-/
noncomputable section
namespace Joint.Stage.Rows.Grid
open Draw Build
variable {s n N T R M : ℕ} {ε b : ℝ} {S : Plan R M}

theorem exclude {p q w : Trace T → ℝ} (hw : Law w)
    (hp : N*roots p w ≤ (1/100:ℝ)^2) (hq : N*roots q w ≤ (9/50:ℝ)^2)
    (h : Gap N p q) : False := by
  obtain ⟨hp',hq',G,hG,hgap⟩ := h
  have h₁ := (test_roots hp' hw N hG).trans hp
  have h₂ := (test_roots hq' hw N hG).trans hq
  have h₃ := (abs_le.mp (le_of_sq_le_sq (by rwa [sq_abs] : |accept (tensor p N) G -
    accept (tensor w N) G|^2 ≤ (1/100:ℝ)^2) (by norm_num : (0:ℝ) ≤ 1/100))).2
  have h₄ := (abs_le.mp (le_of_sq_le_sq (by rwa [sq_abs] : |accept (tensor q N) G -
    accept (tensor w N) G|^2 ≤ (9/50:ℝ)^2) (by norm_num : (0:ℝ) ≤ 9/50))).1
  linarith only [hgap,h₃,h₄]

theorem direct_total (ν : Design s) (hp : Pairs n N) (hb : |b| < 1)
    (hf : Fees S ν n N ε b) (hl : priceSum S ν n ε ≤ 2/10^16) :
    N*roots (actual (Draw.size R M) (baseRate N) b)
      (product ((layout n N ν S).reference (baseRate N) b)) ≤ (1/100:ℝ)^2 := by
  have hh := (layout n N ν S).reference_error hp.rate.1 hp.rate.2 hb
  apply (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg N)).trans
  linarith only [hl,hf.direct]

theorem sparse_exclude (ν : Design s) (hp : Pairs n N)
    (h : (layout n N ν S).Small (baseRate N) b)
    (hf : Fees S ν n N ε b) (hl : priceSum S ν n ε ≤ 2/10^16)
    (hg : Gap N (Line.blend (odds N ν) (share N ν)
      (actual (Draw.size R M) (baseRate N) b))
      (Line.blend (odds N ν) (share N ν)
      ((layout n N ν S).simulated (baseRate N) b (odds N ν) (send N ν S)))) : False := by
  have ha := Build.legal ν hp S
  have hw := ((layout n N ν S).reference_valid hp.rate.1.le hp.rate.2.le h.weak).law
  have hw' := ha.blend_law hw
  have hp' := actual_law (Draw.size R M) hp.rate.1.le hp.rate.2.le h.weak
  have hd := (mul_le_mul_of_nonneg_left (ha.blend_roots hp' hw) (Nat.cast_nonneg N)).trans
    (direct_total ν hp h.weak hf hl)
  refine exclude hw' hd ?_ hg
  have hh := roots_charge hg.2.1 hw' (h.blend_charge ha)
  apply (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg N)).trans
  linarith only [hl,hf.survive,hf.masks]

theorem dense_exclude (ν : Design s) (hp : Pairs n N) (hs : 1 ≤ s)
    (he : 0 < ε) (he' : ε ≤ 1/4)
    (hl : priceSum S ν n ε ≤ 2/10^16)
    (ha : ∀ i, (layout n N ν S).early i = false)
    (hw : Works S s n ε) : False := by
  have hg := dense_gap hp.pos hp.fit hs he he' S _ rfl ha hw
  have hd := direct_total ν hp
    (show |ε| < 1 by rw [abs_of_pos he]; linarith only [he'])
    (collect_fees S ν hp he he' he (by linarith only [he])) hl
  refine exclude hg.2.1 hd ?_ hg
  norm_num [roots]

end Joint.Stage.Rows.Grid
#print axioms Joint.Stage.Rows.Grid.sparse_exclude
#print axioms Joint.Stage.Rows.Grid.dense_exclude
