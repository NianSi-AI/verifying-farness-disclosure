module

public import Joint.RowMixture
public import Joint.DrawSlots

@[expose] public section

/-!
# Deterministic column positions and the price scale

The row span through a trusted position includes the prefix and
all subsequent trusted positions. Later private positions cost zero.
A slightly larger length also controls the number of informative
columns for the binary subtype.
-/
noncomputable section
namespace Joint.Stage.Rows
open Draw
variable {N n R M : ℕ}

def baseRate (N : ℕ) := 1/((N:ℝ)+1)

structure Pairs (n N : ℕ) : Prop where
  pos : 0 < N
  fit : 2*N ≤ n
  ceil : n ≤ 2*N+1

namespace Pairs
variable (h : Pairs n N)
include h

theorem posN : 0 < (N:ℝ) := by exact_mod_cast h.pos
theorem posn : 0 < (n:ℝ) := by
  have := h.fit
  have := h.pos
  exact_mod_cast (show 0 < n by omega)

theorem rate : 0 < baseRate N ∧ baseRate N < 1 := by
  have := h.posN
  unfold baseRate
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem lower : 1/(n:ℝ) ≤ baseRate N := by
  have h₁ := h.fit
  have h₂ := h.pos
  exact one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast (show N+1 ≤ n by omega))

theorem upper : baseRate N ≤ 2/(n:ℝ) := by
  have hi : (n:ℝ) ≤ 2*N+1 := by exact_mod_cast h.ceil
  rw [baseRate,div_le_div_iff₀ (by positivity) h.posn]
  linarith only [hi]

theorem per_pair : (N:ℝ)*baseRate N ≤ 1 := by
  have hp := h.posN
  rw [baseRate,← mul_div_assoc,div_le_one (by positivity)]
  linarith only [hp]

theorem rate_sq :
    (n:ℝ)^2*(N:ℝ)^2*(baseRate N)^4 ≤ 4 := by
  have hh := mul_le_mul_of_nonneg_left h.upper h.posn.le
  rw [mul_div_cancel₀ _ h.posn.ne'] at hh
  have ht := h.rate.1
  have hsq := mul_le_mul
    (pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)*baseRate N) hh 2)
    (pow_le_pow_left₀ (by positivity) h.per_pair 2) (sq_nonneg _) (sq_nonneg _)
  linarith only [hsq]

theorem light_odds : chance (1/(N:ℝ)) = baseRate N := by
  have hp := h.posN
  unfold chance baseRate
  field_simp
end Pairs

namespace Grid

def length (S : Plan R M) (i : Fin R) := (lengthAt S.H i : ℝ)
def first (R N : ℕ) {T : ℕ} (j : Fin T) :=
  decide (((j.val:ℝ)+1+64*R)*baseRate N ≤ 1/100)

def locate (S : Plan R M) (j : Fin (Draw.size R M)) :=
  if h : ∃ i, ∃ z, slot S i z = j then length S h.choose else 0

theorem locate_slot (S : Plan R M) (i : Fin R) (z : Fin 64) :
    locate S (slot S i z) = length S i := by
  have h : ∃ i', ∃ z', slot S i' z' = slot S i z := ⟨i,z,rfl⟩
  rw [locate,dite_eq_left h]
  obtain ⟨z',hz'⟩ := h.choose_spec
  exact congrArg _ (congrArg Prod.fst (slot_injective S (a₁ := (h.choose,z')) (a₂ := (i,z)) hz'))

theorem length_bounds (S : Plan R M) (i : Fin R) :
    1 ≤ length S i ∧ (R:ℝ) ≤ length S i ∧ (S.H i:ℝ) ≤ length S i := by
  unfold length lengthAt
  have hi := i.isLt
  exact ⟨by exact_mod_cast (show 1 ≤ max R (S.H i) by omega),
    by exact_mod_cast le_max_left R (S.H i),by exact_mod_cast le_max_right R (S.H i)⟩

theorem position_bounds (S : Plan R M) (i : Fin R) (z : Fin 64) :
    let j := slot S i z
    ((j.val:ℝ)+1) ≤ 128*length S i ∧
      64*length S i ≤ ((j.val:ℝ)+1+64*R) ∧
      ((j.val:ℝ)+1+64*R) ≤ 192*length S i := by
  dsimp only [slot,length,lengthAt]
  have hi := i.isLt
  have hz := z.isLt
  constructor
  · exact_mod_cast (show 64*(i.val+S.H i)+z.val+1 ≤ 128*max R (S.H i) by omega)
  constructor
  · exact_mod_cast (show 64*max R (S.H i) ≤ 64*(i.val+S.H i)+z.val+1+64*R by omega)
  · exact_mod_cast (show 64*(i.val+S.H i)+z.val+1+64*R ≤ 192*max R (S.H i) by omega)

theorem width_limit {n N : ℕ} (h : Pairs n N) (S : Plan R M) (i : Fin R) (z : Fin 64) :
    Line.width (baseRate N) (slot S i z) ≤ 256*(length S i/n) := by
  have hk : 0 ≤ length S i := zero_le_one.trans (length_bounds S i).1
  apply (mul_le_mul (position_bounds S i z).1 h.upper h.rate.1.le (by positivity)).trans_eq
  ring

theorem first_iff (R N : ℕ) {T : ℕ} (j : Fin T) :
    first R N j = true ↔ ((j.val:ℝ)+1+64*R)*baseRate N ≤ 1/100 := by simp [first]

theorem certified_count (S : Plan R M) :
    ∑ j, (if certified S j then (1:ℝ) else 0) = 64*R := by
  rw [sum_auth S (fun _ => 1)]
  simp [mul_comm]

theorem prefix_count {T : ℕ} (j : Fin T) : ∑ k, (if k ≤ j then (1:ℝ) else 0) = (j.val:ℝ)+1 := by
    have he (k : Fin T) :
        (if k ≤ j then (1:ℝ) else 0) = if k ∈ past _ (j.val+1) then 1 else 0 := by
      simp only [mem_past,Nat.lt_succ_iff,Fin.le_def]
    simp_rw [he]
    rw [← Finset.sum_filter]
    have e : Finset.univ.filter (fun k => k ∈ past T (j.val+1)) =
        past T (j.val+1) := by ext; simp
    rw [e,Finset.sum_const,past_succ,Finset.card_insert_of_notMem (past_free _),past_card]
    simp

theorem length_span (S : Plan R M) (D : Line (Draw.size R M)) (hd : D.auth = certified S)
    (i : Fin R) (z : Fin 64) :
    D.span (slot S i z) ≤ 192*length S i := by
  let j := slot S i z
  have hcard := prefix_count j
  have hh : D.span j ≤ ∑ k,
      ((if k ≤ j then (1:ℝ) else 0) + (if certified S k then (1:ℝ) else 0)) := by
    refine Finset.sum_le_sum fun k _ => ?_
    unfold Line.exposure
    rw [hd]
    split_ifs <;> norm_num
    tauto
  rw [Finset.sum_add_distrib,certified_count,hcard] at hh
  exact hh.trans (position_bounds S i z).2.2

end Grid
end Joint.Stage.Rows
