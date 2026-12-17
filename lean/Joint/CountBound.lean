module

public import Joint.Sparse
public import Joint.Budget

@[expose] public section

/-!
## Product comparison for the specified experiments, with no moment assumptions

The terminal theorem is about the full random count records for every pair.
It does not assume the charge bounds, the posterior coupling, the Poisson
identities, or the product inequality. All these are applied below.
-/
noncomputable section
namespace Joint.Budget
open Estimate
namespace Hyp
variable {n h m t ε N : ℝ} (H : Hyp n N h m t ε)
include H

theorem a_nonneg : 0 ≤ a h := mul_nonneg (by norm_num) H.hh
theorem y_nonneg : 0 ≤ y m := mul_nonneg (by norm_num) H.hm
theorem small_tilt : |ε| < 1 := by
  rw [abs_of_pos H.he]
  linarith only [H.he4]
theorem double_tilt : |2*ε| < 1 := by
  rw [abs_of_pos (mul_pos (by norm_num) H.he)]
  linarith only [H.he4]

theorem sparse (hs : x h t < N/10^6) :
    Sparse (a h) (y m) (z t) N (d N h m t) (q N h m t) (2*ε) :=
  ⟨H.a_nonneg,H.y_nonneg,H.z_nonneg,H.N_pos,H.x_pos.trans_le (x_le_d _ _ _ _),
    x_le_d _ _ _ _,H.d_le_q hs,q_le_N _ _ _ _,zq_le_d_sq _ _ _ _,H.double_tilt⟩

def archive : Signal Counts := lit H.a_nonneg H.N_pos H.small_tilt
def training : Signal Counts := lit H.y_nonneg H.N_pos H.small_tilt
def blind : Signal Counts := lit H.z_nonneg H.N_pos H.small_tilt

/-- The genuine mixture, prior to ordering and extraction of fixed sample prefixes. -/
def realCounts : Cell → ℝ :=
  if hs : x h t < N/10^6 then (H.sparse hs).pop.genuine
  else H.archive.genuine H.training H.blind

/-- Simulated observations. Only the training is changed conditionally on the
archive and the true null type. -/
def fakeCounts : Cell → ℝ :=
  if hs : x h t < N/10^6 then (H.sparse hs).pop.model.fake
  else H.archive.plainFake H.training H.blind

theorem count_laws : Law H.realCounts ∧ Law H.fakeCounts := by
  unfold realCounts fakeCounts
  split
  · rename_i hs
    exact ⟨(H.sparse hs).pop.genuine_law,(H.sparse hs).pop.valid.fake_law⟩
  · exact ⟨H.archive.genuine_law H.training H.blind,H.archive.plainFake_law H.training H.blind⟩

theorem false_cost (hs : x h t < N/10^6) :
    Charge (fun i => H.fakeCounts i - (H.sparse hs).pop.model.hybrid i)
      (H.sparse hs).pop.model.hybrid (5*10^11 * score n h m t ε/N) := by
  have mode : y m ≤ q N h m t ∨ q N h m t = N := by
    unfold q
    rcases le_total (w h m t) N with h₁|h₁
    · rw [min_eq_left h₁]
      exact Or.inl (le_add_of_nonneg_left H.x_pos.le)
    · exact Or.inr (min_eq_right h₁)
  rw [fakeCounts,dite_eq_left hs]
  apply ((H.sparse hs).fake_charge mode).mono
  have hN := H.N_pos
  have hd := (H.sparse hs).hd
  have had := (H.sparse hs).had
  have hc : (a h)^2*d N h m t ≤ (x h t)^3 + z t * (q N h m t)^2 := by
    apply le_trans _ (H.d_cube hs)
    rw [pow_succ (d N h m t) 2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ H.a_nonneg had _) hd.le
  apply le_trans _ (div_le_div_of_nonneg_right (H.sparse4 hs) hN.le)
  rw [← div_mul_eq_div_div,← pow_succ N 2]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hc]

theorem real_cost (hs : x h t < N/10^6) :
    Charge (fun i => H.realCounts i - (H.sparse hs).pop.model.hybrid i)
      (H.sparse hs).pop.model.hybrid (12*10^9 * score n h m t ε/N) := by
  rw [realCounts,dite_eq_left hs]
  have hN := H.N_pos
  rcases le_or_gt (w h m t) N with hw|hw
  · have he : a h+y m+z t = q N h m t := by
      rw [q,min_eq_left hw]
      unfold w x
      ring
    apply ((H.sparse hs).short_charge he).mono
    convert div_le_div_of_nonneg_right (H.small_history_expr hs) hN.le using 1
    ring
  · apply ((H.sparse hs).long_charge (H.sparse_arg hs)).mono
    have hk := (H.sparse7 hs hw).trans (mul_le_mul_of_nonneg_right
      (by norm_num : (17:ℝ)*10^7 ≤ 12*10^9) H.score_nonneg)
    convert div_le_div_of_nonneg_right hk hN.le using 1
    ring

end Hyp

namespace Hyp
variable {n h m t ε : ℝ} {N : ℕ} (H : Hyp n N h m t ε)
include H

theorem sparse_test (hs : x h t < (N:ℝ)/10^6) (hF : score n h m t ε ≤ 1 / 10^14)
    {f : (Fin N → Cell) → ℝ} (hf : Test f) :
    |accept (tensor H.realCounts N) f - accept (tensor H.fakeCounts N) f| < 82/1000 := by
  have hJ := (H.sparse hs).pop.valid.hybrid_law
  have h₁ := tensor_test_bound H.count_laws.1 hJ (H.real_cost hs) N hf
  have h₂ := tensor_test_bound H.count_laws.2 hJ (H.false_cost hs) N hf
  rw [mul_div_cancel₀ _ H.N_pos.ne'] at h₁
  rw [mul_div_cancel₀ _ H.N_pos.ne',abs_sub_comm] at h₂
  apply lt_of_le_of_lt ((abs_sub_le _ _ _).trans (add_le_add h₁ h₂))
  rw [add_comm]
  exact sparse_total le_rfl le_rfl hF

theorem dense_test (hd : (N:ℝ)/10^6 ≤ x h t) (hF : score n h m t ε ≤ 1 / 10^14)
    {f : (Fin N → Cell) → ℝ} (hf : Test f) :
    |accept (tensor H.realCounts N) f - accept (tensor H.fakeCounts N) f| < 279/1000 := by
  have hN := H.N_pos
  have ha := H.a_nonneg
  have hy := H.y_nonneg
  have hz := H.z_nonneg
  have hU := same ha hN H.small_tilt
  have hS := same hy hN H.small_tilt
  have hV := same hz hN H.small_tilt
  have hA := H.archive.plainFake_charge H.training H.blind hU
    (by positivity) (H.dense_archive_arg hd hF)
  have hB := H.archive.blind_long H.training H.blind hU hS hV
    (by positivity) (by positivity) (H.dense_arg hd hF)
  rw [realCounts,fakeCounts,dite_eq_right (not_lt.mpr hd),dite_eq_right (not_lt.mpr hd)]
  have hJ := H.archive.hybrid_law H.training H.blind
  have h₁ := tensor_test_bound (H.archive.genuine_law H.training H.blind) hJ hB N hf
  have h₂ := tensor_test_bound hJ (H.archive.plainFake_law H.training H.blind) hA N hf
  apply lt_of_le_of_lt ((abs_sub_le _ _ _).trans (add_le_add h₁ h₂))
  rw [add_comm]
  apply dense_total _ _ hF
  · convert H.dense_archive hd using 1
    field_simp
  · rw [show 4*(ε^2*a h/N+ε^2*y m/N)=4*ε^2*(a h+y m)/N by ring]
    convert H.dense7 hd using 1
    field_simp

/-- At the proposed threshold, every randomized decision on the complete
count records has too small an acceptance gap for the prefix experiment. -/
theorem count_bound (hF : score n h m t ε ≤ 1 / 10^14)
    {f : (Fin N → Cell) → ℝ} (hf : Test f) :
    |accept (tensor H.realCounts N) f - accept (tensor H.fakeCounts N) f| < 279/1000 := by
  rcases lt_or_ge (x h t) ((N:ℝ)/10^6) with hs|hd
  · exact (H.sparse_test hs hF hf).trans (by norm_num)
  · exact H.dense_test hd hF hf

end Hyp

theorem of_budgets {n h m t : ℕ} {ε : ℝ}
    (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/4) (hr : 0 < h+t) :
    Hyp n ((n/2 : ℕ) : ℝ) h m t ε := by
  refine ⟨?_,?_,?_,he,he',by positivity,by positivity,by positivity,?_⟩
  · exact_mod_cast (show 1 ≤ n/2 by omega)
  · exact_mod_cast (show n/2 ≤ n by omega)
  · exact_mod_cast (show n ≤ 3*(n/2) by omega)
  · exact_mod_cast hr

/-- Concrete product experiments, including zero single-block budgets and
odd alphabets. No externally supplied probability or moment bounds. -/
theorem poissonized_indistinguishability {n h m t : ℕ} {ε : ℝ}
    (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/4) (hr : 0 < h+t)
    (hF : score n h m t ε ≤ 1 / 10^14) :
    let H := of_budgets (m := m) hn he he' hr
    Law (tensor H.realCounts (n/2)) ∧ Law (tensor H.fakeCounts (n/2)) ∧
    ∀ f : (Fin (n/2) → Cell) → ℝ, Test f →
      |accept (tensor H.realCounts (n/2)) f - accept (tensor H.fakeCounts (n/2)) f| < 279/1000 := by
  let H := of_budgets (m := m) hn he he' hr
  exact ⟨tensor_law H.count_laws.1 _,tensor_law H.count_laws.2 _,
    fun _ hf => H.count_bound hF hf⟩

end Joint.Budget

#print axioms Joint.Budget.Hyp.sparse_test
#print axioms Joint.Budget.Hyp.dense_test
#print axioms Joint.Budget.poissonized_indistinguishability
