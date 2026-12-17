module

public import Joint.Opportunity

@[expose] public section

/-!
# Reuse and selection over finite menus of training prefixes

A menu is indexed by all potential preparations, including the idle
score if needed. Only the chosen scores have to obey predictability.
This permits the candidates themselves to depend arbitrarily on the
full path, for example when trusted data supply the first training
block. The costs are charged before conditioning on any selected row.
-/

noncomputable section
namespace Joint.Stage
open Online
variable {X I B Ω : Type} {n : ℕ}

abbrev Trials (X : Type) (n : ℕ) := Fin n → X × X
abbrev Menu (X B : Type) (n : ℕ) := Trials X n → B → Arm X
abbrev Picks (X I B : Type) (n : ℕ) := Rule (X × X) (I → B) n

def used (z : Menu X B n) (s : Picks X I B n) :
    Rule (X × X) (I → Arm X) n := fun j x i => z x (s j x i)

def target (π : I → ℝ) (t : B → ℝ) (s : Picks X I B n) (x : Trials X n) :=
  ∑ j, accept π (fun i => t (s j x i))

def chosen (π : I → ℝ) (z : Menu X B n) (s : Picks X I B n) :=
  playAll π (used z s)

variable [Fintype B]

def debt (p q : X → ℝ) (z : Menu X B n) (t : B → ℝ) (x : Trials X n) :=
  (n : ℝ) * ∑ b, Arm.loss p q (t b) (z x b)

theorem debt_nn (p q : X → ℝ) (z : Menu X B n) (t : B → ℝ) (x : Trials X n) :
    0 ≤ debt p q z t x :=
  mul_nonneg (Nat.cast_nonneg n) (Finset.sum_nonneg fun _ _ => Arm.loss_nn ..)

variable [Fintype I] [Fintype X] {p q : X → ℝ} {π : I → ℝ}

theorem used_price (hπ : Law π) (hp : Law p) (hq : Law q)
    (z : Menu X B n) (s : Picks X I B n) (t : B → ℝ) (x : Trials X n) :
    target π t s x ≤ earned (outer p q) (chosen π z s) x + debt p q z t x := by
  let A := ∑ b, Arm.loss p q (t b) (z x b)
  have h (j : Fin n) :
      accept π (fun i => t (s j x i)) ≤ credit (outer p q) (chosen π z s j x) + A := by
    have hm := panel_credit hπ (Decision.law_outer hp hq) (fun i => (z x (s j x i)).play)
    have he (i : I) : t (s j x i) ≤ credit (outer p q) (z x (s j x i)).play + A := by
      have hb : Arm.loss p q (t (s j x i)) (z x (s j x i)) ≤ A :=
        Finset.single_le_sum (f := fun b => Arm.loss p q (t b) (z x b))
          (fun _ _ => Arm.loss_nn ..) (Finset.mem_univ _)
      exact le_trans (Arm.loss_price p q _ _) (add_le_add le_rfl hb)
    have hu := Decision.accept_mono hπ he
    rw [avg_add,Decision.accept_const hπ] at hu
    exact hu.trans (add_le_add hm le_rfl)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hs
  exact hs

omit [Fintype I] in
theorem debt_cost (p q : X → ℝ) (z : Menu X B n) (t : B → ℝ) :
    accept (tensor (outer p q) n) (debt p q z t) =
      (n:ℝ) * ∑ b, accept (tensor (outer p q) n)
        (fun x => Arm.loss p q (t b) (z x b)) := by
  unfold debt
  rw [avg_scale]
  simp only [accept,tsum_fintype,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem chosen_risk (hπ : Law π) (hp : Law p) (hq : Law q)
    {z : Menu X B n} {s : Picks X I B n} (hs : Predictable (used z s))
    (t : B → ℝ) {H : ℝ} (hH : 0 < H) :
    accept (tensor (outer p q) n) (fail (chosen π z s) (target π t s) H) ≤
      (2/H) * ((n:ℝ) * ∑ b, accept (tensor (outer p q) n)
        (fun x => Arm.loss p q (t b) (z x b))) + 16 * Real.exp (-(H/8)) := by
  rw [←debt_cost]
  exact joint_risk (Decision.law_outer hp hq) (play_pred π hs) (play_safe hπ _)
    (debt_nn p q z t) (used_price hπ hp hq z s t) hH

variable [Fintype Ω] {ρ : Ω → ℝ}

theorem cost_menu (hρ : Law ρ) (hπ : Law π) (hp : Law p) (hq : Law q)
    {z : Ω → Menu X B n} {s : Ω → Picks X I B n} (hs : ∀ u, Predictable (used (z u) (s u)))
    (t : B → ℝ) {H : ℝ} (hH : 0 < H) {c : B → ℝ}
    (hc : ∀ b, accept ρ (fun u => accept (tensor (outer p q) n)
      (fun x => Arm.loss p q (t b) (z u x b))) ≤ c b) :
    accept ρ (fun u => accept (tensor (outer p q) n)
      (fail (chosen π (z u) (s u)) (target π t (s u)) H)) ≤
      (2/H) * ((n:ℝ) * ∑ b, c b) + 16 * Real.exp (-(H/8)) := by
  have h := Decision.accept_mono hρ (fun u => chosen_risk hπ hp hq (hs u) t hH)
  rw [avg_add,Decision.accept_const hρ,avg_scale,avg_scale] at h
  refine h.trans (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
      (by positivity)) le_rfl)
  let g := fun u b => accept (tensor (outer p q) n)
    (fun x => Arm.loss p q (t b) (z u x b))
  have swap : accept ρ (fun u => ∑ b, g u b) = ∑ b, accept ρ (fun u => g u b) := by
    simp only [accept,tsum_fintype,Finset.mul_sum]
    rw [Finset.sum_comm]
  exact swap.le.trans (Finset.sum_le_sum fun b _ => hc b)

end Joint.Stage
#print axioms Joint.Stage.cost_menu
