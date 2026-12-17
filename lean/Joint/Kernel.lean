module

public import Joint.Transfer
public import Joint.Tensor

@[expose] public section

/-!
A simulation witness is an archive-indexed family of **report** laws.
Its input type has no blind argument. The actual per-type blind laws are
the same on both sides of the factorization. This file also proves a
test-level consequence of the two comparisons on the product experiment.
-/
noncomputable section
namespace Joint
variable {U S V : Type*}

private def redirect (p q : S → ℝ) (r : ℝ) (s : S) : ℝ :=
  (1-r)*p s + r*q s

private theorem redirect_mass (p q : S → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hle : b ≤ a) (s : S) :
    a * redirect p q (b/a) s = (a-b)*p s + b*q s := by
  rcases ha.eq_or_lt with h|h
  · have h' := le_antisymm (hle.trans h.ge) hb
    simp [← h,h']
  · unfold redirect
    field_simp

private theorem redirect_law {p q : S → ℝ} (hp : Law p) (hq : Law q)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : b ≤ a) :
    Law (redirect p q (b/a)) := by
  have he : b/a ≤ 1 := by
    rcases ha.eq_or_lt with h|h
    · simp [← h]
    · exact (div_le_one h).mpr hle
  exact hp.mix hq (sub_nonneg.mpr he) (div_nonneg hb ha) (sub_add_cancel _ _)

namespace Channels
variable {C : Channels U S V}

/-- Heavy and light fake report kernels exist simultaneously and preserve the
original archive and blind experiment. The middle report is unchanged. -/
theorem Valid.implementable (h : C.Valid) :
    ∃ fH fL : U → S → ℝ, (∀ i, Law (fH i)) ∧ (∀ i, Law (fL i)) ∧
      ∀ i s v, C.fake (i, s, v) =
        C.a i * (fH i s * C.hv v) +
        C.m i * (C.ms s * C.mv v) +
        C.l i * (fL i s * C.lv v) := by
  refine ⟨fun i => redirect C.hs (C.ls i) (C.up i / C.a i),
    fun i => redirect (C.ls i) C.hs (C.down i / C.l i), ?_, ?_, ?_⟩
  · intro i
    obtain ⟨⟨hu,ua⟩,_⟩ := h.transfer i
    exact redirect_law h.hhs (h.hls i) (h.ha i) hu ua
  · intro i
    obtain ⟨_,⟨hd,dl⟩,_⟩ := h.transfer i
    exact redirect_law (h.hls i) h.hhs (h.hl i) hd dl
  · intro i s v
    obtain ⟨⟨hu,ua⟩,⟨hd,dl⟩,_⟩ := h.transfer i
    simp only [fake,outer]
    rw [← mul_assoc (C.a i) (redirect _ _ _ _),
        ← mul_assoc (C.l i) (redirect _ _ _ _),
        redirect_mass _ _ (h.ha i) hu ua,redirect_mass _ _ (h.hl i) hd dl]
    ring

/-- Countable Hellinger comparison with all nonnegative archive, history
and blind kernels as inputs. No joint probability approximation is assumed. -/
theorem Valid.test_bound {p : U × S × V → ℝ} (h : C.Valid)
    (hp : Law p) {c e r b : ℝ} (hc : Charge C.gap C.a c)
    (he : Charge (fun v => C.lv v - C.hv v) C.hv e)
    (hr : Charge C.riseDiff C.hybrid r)
    (hb : Charge (fun x => p x - C.hybrid x) C.hybrid b)
    (n : ℕ) {f : (Fin n → U × S × V) → ℝ} (hf : Test f) :
    |accept (tensor p n) f - accept (tensor C.fake n) f| ≤
      Real.sqrt ((n : ℝ)*b) + Real.sqrt ((n : ℝ)*(3*(c+r+c*e))) := by
  have h₁ := tensor_test_bound hp h.hybrid_law hb n hf
  have h₂ := tensor_test_bound h.fake_law h.hybrid_law (h.transport hc he hr) n hf
  rw [abs_sub_comm] at h₂
  exact (abs_sub_le _ (accept (tensor C.hybrid n) f) _).trans (add_le_add h₁ h₂)

end Channels
end Joint

#print axioms Joint.Channels.Valid.implementable
#print axioms Joint.Channels.Valid.test_bound
