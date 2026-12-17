module

public import Joint.Online
public import Joint.Budget

@[expose] public section

/-!
# Allocating fixed training and evaluation lengths

Split the trusted pairs in half whenever their contribution suffices.
Otherwise the history must be longer than the entire trusted sample, and
one can train on the history and evaluate on all blind pairs.
-/

namespace Joint.Online

private theorem trusted_threshold {n r ε : ℝ} (hn : 0 < n) :
    10^8 ≤ ε^4 * min (r^3 / n^2) (r^2 / n) ↔
      10^8 * n^2 ≤ ε^4 * r^3 ∧ 10^8 * n ≤ ε^4 * r^2 := by
  rw [mul_min_of_nonneg _ _ (by positivity), le_min_iff, ← mul_div_assoc,
    ← mul_div_assoc, le_div_iff₀ (by positivity), le_div_iff₀ hn]

/-- It suffices to bound all three terms using the shorter length u.
The quadratic term handles k ≤ n and the linear term handles n ≤ k. -/
private theorem sufficient {n k v u ε : ℝ} (hn : 0 < n) (hu : 0 ≤ u)
    (huk : u ≤ k) (huv : u ≤ v) (he2 : ε^2 ≤ 1)
    (hc : 2000 ≤ u * ε^2) (hq : 40000 * n^2 ≤ u * ε^4 * k^2)
    (hl : 40000 * n ≤ u * ε^4 * k) :
    ∀ J : ℝ, (ε^2 / 2) * min 1 (k / n) ≤ J →
      1000 ≤ k * J ∧ 1000 ≤ v * J ∧ 10000 * min 1 (n / k) ≤ v * J^2 := by
  have hk := hu.trans huk
  have hv := hu.trans huv
  let a := (ε^2 / 2) * min 1 (k / n)
  have ha : 0 ≤ a := by unfold a; positivity
  have hua : 1000 ≤ u * a := by
    unfold a
    rw [← mul_assoc, mul_min_of_nonneg _ _ (by positivity), le_min_iff, mul_one]
    constructor
    · linarith only [hc]
    · rw [← mul_div_assoc, le_div_iff₀ hn]
      have he4 : ε^4 ≤ ε^2 := by
        convert mul_le_of_le_one_right (sq_nonneg ε) he2 using 1
        ring
      have h : 40000 * n ≤ u * ε^2 * k := hl.trans (by gcongr)
      linarith only [h, hn]
  have hD : 10000 * min 1 (n / k) ≤ u * a^2 := by
    unfold a
    rcases le_total k n with h | h
    · rw [min_eq_right ((div_le_one hn).mpr h)]
      refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) ?_
      field_simp
      linarith only [hq]
    · have hk' := hn.trans_le h
      rw [min_eq_left ((one_le_div hn).mpr h), mul_one]
      refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) ?_
      rw [← mul_div_assoc, div_le_iff₀ hk']
      linarith only [hl]
  intro J hJ
  exact ⟨hua.trans (mul_le_mul huk hJ ha hk), hua.trans (mul_le_mul huv hJ ha hv),
    hD.trans (mul_le_mul huv (pow_le_pow_left₀ ha hJ 2) (sq_nonneg _) hv)⟩

/-- A score of at least 10^8 supplies the three hypotheses of the honest
power bound for one of the two permitted choices of data. -/
theorem precise_allocation {n h m t : ℕ} {ε : ℝ} (hn : 2 ≤ n) (he : 0 < ε)
    (he' : ε ≤ 1/4) (hF : 10^8 ≤ Budget.score n h m t ε) :
    ∃ k v : ℕ, 0 < k ∧ 0 < v ∧ ((k = m ∧ v = t) ∨ (k = (h+t)/2 ∧ v = h+t-k)) ∧
      ∀ J : ℝ, (ε^2 / 2) * min (1 : ℝ) ((k : ℝ) / n) ≤ J →
        1000 ≤ (k : ℝ) * J ∧ 1000 ≤ (v : ℝ) * J ∧
          10000 * scale n k ≤ (v : ℝ) * J^2 := by
  let r := h + t
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 := zero_lt_one.trans_le hn1
  have he2 : ε^2 ≤ 1 :=
    (pow_le_pow_left₀ he.le (show ε ≤ 1 by linarith only [he']) 2).trans_eq (by norm_num)
  rw [Budget.score, ← Nat.cast_add] at hF
  by_cases hA : 10^8 ≤ ε^4 * min ((r : ℝ)^3 / (n : ℝ)^2) ((r : ℝ)^2 / n)
  · obtain ⟨hcub, hsq⟩ := (trusted_threshold hn0).mp hA
    have hrε : 10000 ≤ (r : ℝ) * ε^2 := by
      apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
      linarith only [hsq, hn1]
    have hr : 2 ≤ r := by
      have hr' := hrε.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) he2)
      exact_mod_cast (show 2 ≤ (r : ℝ) by linarith only [hr'])
    let k := r / 2
    let v := r - k
    have hk : 0 < k := by unfold k; omega
    have hkv : k ≤ v := by unfold v k; omega
    have hrk : (r : ℝ) ≤ 3 * k := by
      exact_mod_cast (show r ≤ 3 * k by unfold k; omega)
    refine ⟨k, v, hk, hk.trans_le hkv, Or.inr ⟨rfl,rfl⟩, ?_⟩
    apply sufficient hn0 (Nat.cast_nonneg k) le_rfl (by exact_mod_cast hkv) he2
    · have h' := mul_le_mul_of_nonneg_right hrk (sq_nonneg ε)
      linarith only [hrε, h']
    · have h' : 10^8 * (n : ℝ)^2 ≤ ε^4 * (3 * (k : ℝ))^3 := hcub.trans (by gcongr)
      linarith only [h', sq_nonneg (n : ℝ)]
    · have h' : 10^8 * (n : ℝ) ≤ ε^4 * (3 * (k : ℝ))^2 := hsq.trans (by gcongr)
      linarith only [h', hn0]
  · have hB := (le_max_iff.mp hF).resolve_left hA
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg t), mul_min_of_nonneg _ _ (Nat.cast_nonneg t),
      le_min_iff, le_min_iff, ← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ (by positivity),
      le_div_iff₀ hn0] at hB
    obtain ⟨hc, hq, hl⟩ := hB
    have htr : t ≤ r := by unfold r; omega
    have hrm : r < m := by
      by_contra! hm
      apply hA
      apply (trusted_threshold hn0).mpr
      constructor
      · refine hq.trans ?_
        calc
          _ ≤ (r : ℝ) * (ε^4 * (r : ℝ)^2) := by gcongr
          _ = _ := by ring
      · refine hl.trans ?_
        calc
          _ ≤ (r : ℝ) * (ε^4 * r) := by gcongr
          _ = _ := by ring
    have ht : 0 < t := by
      by_contra! ht
      have hzero := Nat.eq_zero_of_le_zero ht
      norm_num [hzero] at hc
    refine ⟨m, t, ht.trans_le (htr.trans hrm.le), ht, Or.inl ⟨rfl, rfl⟩, ?_⟩
    apply sufficient hn0 (Nat.cast_nonneg t) (by exact_mod_cast htr.trans hrm.le) le_rfl he2
    · linarith only [hc]
    · linarith only [hq, sq_nonneg (n : ℝ)]
    · linarith only [hl, hn0]

/-- Forget the exact trusted split when only the total is used. -/
theorem allocation {n h m t : ℕ} {ε : ℝ} (hn : 2 ≤ n) (he : 0 < ε)
    (he' : ε ≤ 1/4) (hF : 10^8 ≤ Budget.score n h m t ε) :
    ∃ k v : ℕ, 0 < k ∧ 0 < v ∧ ((k = m ∧ v = t) ∨ k + v = h + t) ∧
      ∀ J : ℝ, (ε^2 / 2) * min (1 : ℝ) ((k : ℝ) / n) ≤ J →
        1000 ≤ (k : ℝ) * J ∧ 1000 ≤ (v : ℝ) * J ∧
          10000 * scale n k ≤ (v : ℝ) * J^2 := by
  obtain ⟨k,v,hk,hv,hb,hw⟩ := precise_allocation hn he he' hF
  refine ⟨k,v,hk,hv,hb.imp_right ?_,hw⟩
  rintro ⟨rfl,rfl⟩
  omega

end Joint.Online

#print axioms Joint.Online.allocation
