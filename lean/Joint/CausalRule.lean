module

public import Joint.Retain

@[expose] public section

/-!
# Direct verification by successive irrevocable reports

H j is the number of reported pairs committed before trusted pair j.
A deterministic report table for a fixed equality law may depend on the
whole released prefix. Its value on an unavailable position is ignored.
-/
noncomputable section
namespace Joint.Stage
open Online

variable {X : Type} {R M : ℕ}

structure Plan (R M : ℕ) where
  H : Fin R → ℕ
  order : Monotone H
  limit : ∀ j, H j ≤ M

def Causal (S : Plan R M) (a : Trials X R → Trials X M) :=
  ∀ (i : Fin R) (x y : Trials X R), (∀ j, j < i → x j = y j) →
    ∀ j : Fin M, j.val < S.H i → a x j = a y j

theorem fixed_causal (S : Plan R M) (u : Trials X M) : Causal S (fun _ => u) :=
  fun _ _ _ _ _ _ => rfl

def step (S : Plan R M) (i : Fin R) (x : Trials X R) (u : Trials X M) : X × X → ℝ :=
  if R/2 ≤ i.val then
    if R ≤ S.H i then
      prep (S.H i) ((width_limit _).trans
        ((Nat.div_le_self _ _).trans (S.limit i))) u
    else prep R ((width_limit R).trans (Nat.div_le_self _ _)) x
  else fun _ => 0

def policy (S : Plan R M) (a : Trials X R → Trials X M) :
    Rule (X × X) (X × X → ℝ) R := fun i x => step S i x (a x)

theorem predictable {S : Plan R M} {a : Trials X R → Trials X M}
    (ha : Causal S a) : Predictable (policy S a) := by
  intro i x y he
  unfold policy step
  split
  next hi =>
    split
    · apply prep_prefix
      exact fun j hj => ha i x y he j (hj.trans_le ((width_limit _).trans (Nat.div_le_self _ _)))
    · apply prep_prefix
      exact fun j hj => he j (hj.trans_le ((width_limit R).trans hi))
  · rfl

theorem policy_bound (S : Plan R M) (a : Trials X R → Trials X M) (i : Fin R)
    (x : Trials X R) (z : X × X) :
    |policy S a i x z| ≤ 1 := by
  unfold policy step
  split
  · split <;> exact prep_safe _ _ _ _
  · norm_num

def check (S : Plan R M) (u : Trials X M) (x : Trials X R) :=
  confirm (policy S (fun _ => u)) x

theorem check_test (S : Plan R M) (u : Trials X M) : Test (check S u) := confirm_test _

theorem play_table (S : Plan R M) (a : Trials X R → Trials X M) (x : Trials X R) :
    check S (a x) x = confirm (policy S a) x := by
  have h : wealth (policy S (fun _ => a x)) x = wealth (policy S a) x := rfl
  unfold check confirm
  rw [h]

theorem check_sound [Fintype X] {p : X → ℝ} (hp : Law p)
    {S : Plan R M} {a : Trials X R → Trials X M} (ha : Causal S a) :
    accept (tensor (outer p p) R) (fun x => check S (a x) x) ≤ 1/16 := by
  simp_rw [play_table]
  refine sound (Decision.law_outer hp hp) (predictable ha) (policy_bound S a) ?_
  intro i x
  unfold policy step
  split
  · split <;> exact prep_fair hp _ _ _
  · exact Decision.accept_const (Decision.law_outer hp hp) _

variable {s n : ℕ} {p q : Fin n → ℝ} {ε : ℝ}

abbrev data (p q : Fin n → ℝ) (R : ℕ) := tensor (outer p q) R

theorem data_law (hp : Law p) (hq : Law q) (R : ℕ) : Law (data p q R) :=
  tensor_law (Decision.law_outer hp hq) R

theorem step_loss (hp : Law p) (hq : Law q) (hn : 0 < (n:ℝ)) (he : 0 < ε)
    (he' : ε ≤ 1/4) (hd : ε ≤ Model.dist p q) {ν : Design s}
    (hc : Controls ν p q) (S : Plan R M) (hR : 8 ≤ R) (i : Fin R) :
    accept (data p q M) (fun u => accept (data p q R)
        (fun x => regretAt p q (targetAt ν n ε S.H i) (step S i x u))) ≤
      80/(R:ℝ) + targetAt ν n ε S.H i / 1000 := by
  have hw := data_law hp hq R
  have hv := data_law hp hq M
  have hr : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  by_cases hi : R/2 ≤ i.val
  · by_cases hk : R ≤ S.H i
    · simp only [targetAt,tail,ite_eq_left hi,step,ite_eq_left hk,
        lengthAt,max_eq_right hk,Decision.accept_const hw]
      have hm : width (S.H i) ≤ M := (width_limit _).trans
        ((Nat.div_le_self _ _).trans (S.limit i))
      refine (prep_loss hp hq hn he he' hd hc (hR.trans hk) hm).trans
        (add_le_add_left ?_ _)
      exact div_le_div_of_nonneg_left (by norm_num) hr (by exact_mod_cast hk)
    · simp only [targetAt,tail,ite_eq_left hi,step,ite_eq_right hk,
        lengthAt,max_eq_left (le_of_not_ge hk),Decision.accept_const hv]
      exact prep_loss hp hq hn he he' hd hc hR _
  · have hz : regretAt p q 0 (fun _ => 0) = 0 := by
      unfold regretAt credit growth
      simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,sub_zero,
        Decision.accept_const (Decision.law_outer hp hq),max_self]
    simp only [targetAt,tail,ite_eq_right hi,step,hz,Decision.accept_const hw,
      Decision.accept_const hv,zero_div,add_zero]
    positivity

end Joint.Stage
#print axioms Joint.Stage.check_sound
#print axioms Joint.Stage.step_loss
