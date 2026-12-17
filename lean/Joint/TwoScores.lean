module

public import Joint.Prices
public import Joint.Schedule

@[expose] public section

/-!
# Preparing two bounded scores from each available training prefix

Average over the fair source choices at each evaluation, as well as
over the two score families. This deterministic calculation avoids
measurability and sampling issues concerning a growing supply of coins.
The verifier is not constrained in computation.
-/
noncomputable section
namespace Joint.Stage
open Online Online.Training
open Online.Protocol (coin coin_law select avg_select)

variable {X : Type} {k : ℕ}

def evaluator (k : ℕ) (x : Draws X (k+k)) (y : Trials X (k+k)) (b : Bool) : Arm X :=
  Arm.learn (choice_bound b x) y

def both (k : ℕ) (x : Draws X (k+k)) (y : Trials X (k+k)) :=
  panel coin (fun b => (evaluator k x y b).play)

def wager (k : ℕ) (x y : Trials X (k+k)) :=
  panel (tensor coin (k+k)) (fun a => both k (select x a) y)

theorem wager_safe (k : ℕ) (x y : Trials X (k+k)) (z : X × X) :
    |wager k x y z| ≤ 1 :=
  panel_range (tensor_law coin_law _) (fun _ =>
    panel_range coin_law fun _ => Arm.play_bound _) z

variable [Fintype X] {p q : X → ℝ}

theorem wager_fair (hp : Law p) (k : ℕ) (x y : Trials X (k+k)) :
    accept (outer p p) (wager k x y) = 0 := by
  have h (u : Draws X (k+k)) : accept (outer p p) (both k u y) = 0 := by
    unfold both panel
    rw [avg_comm]
    simp_rw [Arm.fair hp]
    exact Decision.accept_const coin_law _
  unfold wager panel
  rw [avg_comm]
  simp_rw [h]
  exact Decision.accept_const (tensor_law coin_law _) _

def regretAt (p q : X → ℝ) (t : ℝ) (a : X × X → ℝ) :=
  max (t - credit (outer p q) a) 0

omit [Fintype X] in
theorem regretAt_nn (p q : X → ℝ) (t : ℝ) (a : X × X → ℝ) :
    0 ≤ regretAt p q t a := le_max_right _ _

theorem panel_loss {I : Type} [Fintype I] {π : I → ℝ}
    (hp : Law p) (hq : Law q) (hπ : Law π) (t : I → ℝ) (a : I → X × X → ℝ) :
    regretAt p q (accept π t) (panel π a) ≤
      accept π (fun i => regretAt p q (t i) (a i)) := by
  refine max_le ?_ (tsum_nonneg fun i => mul_nonneg (hπ.1 i) (regretAt_nn ..))
  refine (sub_le_sub_left (panel_credit hπ (Decision.law_outer hp hq) a) _).trans ?_
  rw [← avg_sub]
  exact Decision.accept_mono hπ fun i => le_max_left _ _

theorem both_loss (hp : Law p) (hq : Law q) (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t)
    (h : ∃ b, Cert p q (row p q (k+k)) (choice k b) (k+k) t) :
    accept (row p q (k+k)) (fun x => accept (tensor (outer p q) (k+k))
      (fun y => regretAt p q (t/2) (both k x y))) ≤ 10/(↑(k+k):ℝ) + (t/2)/1000 := by
  obtain ⟨b,hb⟩ := h
  let T (i : Bool) := if i=b then t else (0:ℝ)
  have hT : accept coin T = t/2 := by
    cases b <;> simp [accept,tsum_fintype,T,coin] <;> ring
  have h₁ (i : Bool) : 0 ≤ T i := by unfold T; split <;> first | exact ht | exact le_rfl
  have h₂ (i : Bool) : T i = 0 ∨ Cert p q (row p q (k+k)) (choice k i) (k+k) (T i) := by
    by_cases hi : i=b
    · subst i
      exact Or.inr (by simpa [T] using hb)
    · exact Or.inl (by simp [T,hi])
  have haux (x : Draws X (k+k)) (y : Trials X (k+k)) :
      regretAt p q (t/2) (both k x y) ≤
        accept coin (fun i => Arm.loss p q (T i) (evaluator k x y i)) := by
    rw [←hT]
    exact panel_loss hp hq coin_law T (fun i => (evaluator k x y i).play)
  have hw := row_law hp hq (k+k)
  have hv := tensor_law (Decision.law_outer hp hq) (k+k)
  refine (Decision.accept_mono hw fun x =>
    Decision.accept_mono hv (haux x)).trans ?_
  simp_rw [avg_comm (tensor (outer p q) (k+k)) coin]
  rw [avg_comm _ coin]
  refine (Decision.accept_mono coin_law fun i =>
    prepared_loss hp hq hw (show 0 < k+k by omega) (choice_bound i) (h₁ i) (h₂ i)).trans_eq ?_
  simp only [avg_add,Decision.accept_const coin_law,div_eq_inv_mul,avg_scale]
  rw [hT]
  ring

theorem wager_loss (hp : Law p) (hq : Law q) (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t)
    (h : ∃ b, Cert p q (row p q (k+k)) (choice k b) (k+k) t) :
    accept (tensor (outer p q) (k+k)) (fun x => accept (tensor (outer p q) (k+k))
      (fun y => regretAt p q (t/2) (wager k x y))) ≤ 10/(↑(k+k):ℝ) + (t/2)/1000 := by
  have hw := tensor_law (Decision.law_outer hp hq) (k+k)
  have hc := tensor_law coin_law (k+k)
  have haux (x y : Trials X (k+k)) :
      regretAt p q (t/2) (wager k x y) ≤
        accept (tensor coin (k+k)) (fun a => regretAt p q (t/2) (both k (select x a) y)) := by
    have hs := panel_loss hp hq hc (fun _ => t/2) (fun a => both k (select x a) y)
    rw [Decision.accept_const hc] at hs
    exact hs
  refine (Decision.accept_mono hw fun x =>
    Decision.accept_mono hw (haux x)).trans ?_
  simp_rw [avg_comm (tensor (outer p q) (k+k)) (tensor coin (k+k))]
  rw [avg_comm (tensor coin (k+k)) (tensor (outer p q) (k+k)),avg_select hp hq (fun x => accept (tensor (outer p q) (k+k))
    (fun y => regretAt p q (t/2) (both k x y)))]
  exact both_loss hp hq hk ht h

end Joint.Stage
#print axioms Joint.Stage.wager_loss
