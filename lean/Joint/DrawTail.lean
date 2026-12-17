module

public import Joint.DrawRank

@[expose] public section

/-!
# Unconditional shortage bounds

A shortage among the first q blocks is dominated by four to the power q
times two to the negative number of successes. The expectations form
a summable geometric series uniform in the total number of blocks.
Reversal gives exactly the same estimate on all suffixes.
-/

noncomputable section
namespace Joint.Stage.Draw
open Online Decision
open scoped Classical

variable {t q : ℕ} {w : Bool → ℝ}

private def score (z : Bool) : ℝ := if z then 1/2 else 1

private theorem score_bound (hw : Law w) (hp : 1/5 ≤ w true) :
    0 ≤ accept w score ∧ accept w score ≤ 9/10 := by
  have hm := mass hw
  rw [Fintype.sum_bool] at hm
  simp only [score,accept,tsum_fintype,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false]
  constructor
  · linarith only [hw.1 true,hw.1 false]
  · linarith only [hp,hm]

private theorem count_transform (hw : Law w) (hq : q ≤ t) :
    accept (tensor w (64*t)) (fun b => (1/2)^(hits b q).card) =
      (accept w score)^(64*q) := by
  let g (i : Fin (64*t)) (c : Bool) := if i ∈ front t q then score c else 1
  have hb (b : Tape Bool t) : ∏ i, g i (b i) = (1/2:ℝ)^(hits b q).card := by
    simp only [g,← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
      score,Finset.prod_const,hits]
  have hg (i : Fin (64*t)) :
      accept w (g i) = if i ∈ front t q then accept w score else 1 := by
    by_cases h : i ∈ front t q
    · simp only [g,ite_eq_left h]
    · simp only [g,ite_eq_right h,accept_const hw]
  have he := product_expect (fun _ => w) g
  rw [show (fun a => ∏ i, g i (a i)) = (fun b => (1/2:ℝ)^(hits b q).card) from funext hb] at he
  simpa only [hg,← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.prod_const,card_front hq] using! he

private def expense (b : Tape Bool t) (i : Fin t) : ℝ :=
  4^(i.val+1) * (1/2)^(hits b (i.val+1)).card

private theorem expense_expect (hw : Law w) (hp : 1/5 ≤ w true) (i : Fin t) :
    accept (tensor w (64*t)) (fun b => expense b i) ≤ (1/201)^(i.val+1) := by
  obtain ⟨h₀,h₁⟩ := score_bound hw hp
  unfold expense
  rw [avg_scale,count_transform hw (show i.val+1 ≤ t from i.isLt),pow_mul,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ 4 * (9/10:ℝ)^64 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₁ 64) (by norm_num)
    _ ≤ 1/201 := by norm_num

private theorem series (t : ℕ) : (∑ i : Fin t, (1/201:ℝ)^(i.val+1)) ≤ 1/200 := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, zero_add, pow_one, Fin.val_succ]
    have h (i : Fin t) : (1/201:ℝ)^(i.val+1+1) = (1/201:ℝ)^(i.val+1) * (1/201) :=
      pow_succ _ _
    simp only [h,← Finset.sum_mul]
    linarith only [ih]

def Short (b : Tape Bool t) := ¬Enough b

private theorem dominates (b : Tape Bool t) :
    (if Short b then (1:ℝ) else 0) ≤ ∑ i, expense b i := by
  have hn (i : Fin t) : 0 ≤ expense b i := by unfold expense; positivity
  split
  next h =>
    unfold Short Enough at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    refine le_trans ?_ (Finset.single_le_sum (f := expense b) (fun j _ => hn j) (Finset.mem_univ i))
    have he : (4:ℝ)^(i.val+1) * (1/2)^(2*(i.val+1)) = 1 := by
      rw [pow_mul,← mul_pow]
      norm_num
    rw [← he]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hi.le) (by positivity)
  · exact Finset.sum_nonneg fun i _ => hn i

/-- Any prefix shortage, simultaneously over all positive lengths. -/
theorem forward_tail (hw : Law w) (hp : 1/5 ≤ w true) (t : ℕ) :
    prob (tensor w (64*t)) Short ≤ 1/200 := by
  rw [prob_eq]
  refine (accept_mono (tensor_law hw (64*t)) (dominates (t := t))).trans ?_
  have h : accept (tensor w (64*t)) (fun b => ∑ i, expense b i) =
      ∑ i : Fin t, accept (tensor w (64*t)) (fun b => expense b i) := by
    simp only [accept,tsum_fintype,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [h]
  exact (Finset.sum_le_sum fun i _ => expense_expect hw hp i).trans (series t)

/-- Any suffix shortage, with no conditioning on a reported string. -/
theorem backward_tail (hw : Law w) (hp : 1/5 ≤ w true) (t : ℕ) :
    prob (tensor w (64*t)) (fun b => Short (backwards b)) ≤ 1/200 := by
  have hi (b : Tape Bool t) : backwards (backwards b) = b := by
    funext j
    simp only [backwards,Fin.rev_rev]
  let e : Tape Bool t ≃ Tape Bool t := ⟨backwards,backwards,hi,hi⟩
  have h (b : Tape Bool t) : tensor w (64*t) (e b) = tensor w (64*t) b :=
    Fintype.prod_equiv Fin.revPerm _ _ (fun _ => rfl)
  refine le_trans (le_of_eq ?_) (forward_tail hw hp t)
  rw [prob_eq,prob_eq,accept,accept,← e.tsum_eq (fun b =>
    tensor w (64*t) b * (if Short b then (1:ℝ) else 0))]
  simp only [h]
  rfl

end Joint.Stage.Draw

#print axioms Joint.Stage.Draw.forward_tail
#print axioms Joint.Stage.Draw.backward_tail
