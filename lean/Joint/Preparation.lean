module

public import Joint.TwoScores

@[expose] public section

/-!
# Two disjoint slices of an actual available prefix

Both the score and its stake use the same announced prefix length K.
They consume at most K/2 pairs. The first 2 floor(K/8) pairs are for
learning and the next 2 floor(K/8) pairs are for fitting.
-/

noncomputable section
namespace Joint.Stage
open Online Online.Training

variable {X A : Type} {k l m K : ℕ}

def cut (h : k ≤ m) (x : Fin m → A) : Fin k → A :=
  fun j => x (Fin.castLE h j)

theorem cut_congr (h : k ≤ m) {x y : Fin m → A}
    (he : ∀ j : Fin m, j.val < k → x j = y j) : cut h x = cut h y :=
  funext fun j => he _ j.isLt

theorem avg_split [Fintype A] (w : A → ℝ) (f : (Fin (k+l) → A) → ℝ) :
    accept (tensor w (k+l)) f =
      accept (tensor w k) (fun x => accept (tensor w l) (fun y =>
        f (Fin.appendEquiv k l (x,y)))) := by
  have hw (x : Fin k → A) (y : Fin l → A) :
      tensor w (k+l) (Fin.appendEquiv k l (x,y)) = tensor w k x * tensor w l y := by
    unfold tensor
    rw [Fin.prod_univ_add]
    simp only [Fin.appendEquiv_apply,Fin.append_left,Fin.append_right]
  simp only [accept,tsum_fintype]
  rw [← (Fin.appendEquiv k l).sum_comp,Fintype.sum_prod_type]
  simp only [hw,Finset.mul_sum,mul_assoc]

theorem avg_cut [Fintype A] {w : A → ℝ} (hw : Law w) (h : k ≤ m)
    (f : (Fin k → A) → ℝ) :
    accept (tensor w m) (fun x => f (cut h x)) = accept (tensor w k) f := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  have e (x : Fin k → A) (y : Fin l → A) : cut h (Fin.appendEquiv k l (x,y)) = x := by
    funext i
    exact Fin.append_left x y i
  rw [avg_split]
  simp only [e,Decision.accept_const (tensor_law hw _)]

def size (K : ℕ) := K/8 + K/8
def width (K : ℕ) := size K + size K

theorem width_limit (K : ℕ) : width K ≤ K/2 := by unfold width size; omega

def joinWager (K : ℕ) (x : Trials X (width K)) :=
  let u := (Fin.appendEquiv (size K) (size K)).symm x
  wager (K/8) u.1 u.2

def prep (K : ℕ) (h : width K ≤ m) (x : Trials X m) := joinWager K (cut h x)

theorem prep_safe (K : ℕ) (h : width K ≤ m) (x : Trials X m) (y : X × X) :
    |prep K h x y| ≤ 1 := wager_safe _ _ _ _

theorem prep_fair [Fintype X] {p : X → ℝ} (hp : Law p)
    (K : ℕ) (h : width K ≤ m) (x : Trials X m) :
    accept (outer p p) (prep K h x) = 0 := wager_fair hp _ _ _

theorem prep_prefix {x y : Trials X m} (h : width K ≤ m)
    (he : ∀ j : Fin m, j.val < width K → x j = y j) :
    prep K h x = prep K h y := congrArg (joinWager K) (cut_congr h he)

variable {s n : ℕ} {p q : Fin n → ℝ} {ε : ℝ}

def Design.charge (ν : Design s) (n : ℕ) (ε : ℝ) (K : ℕ) :=
  rate (ν.price n ε K) / 2

def Controls (ν : Design s) (p q : Fin n → ℝ) :=
  ∀ (K k : ℕ), k ≤ K → K ≤ 8*k →
    ((smallSet p q k).card:ℝ)^2 * nuisance p q k ≤
      64 * ((n:ℝ)^2 * ν.denom n K)

theorem prep_loss (hp : Law p) (hq : Law q) (hn : 0 < (n:ℝ)) (he : 0 < ε)
    (he' : ε ≤ 1/4) (hd : ε ≤ Model.dist p q) {ν : Design s}
    (hc : Controls ν p q) (hK : 8 ≤ K) (h : width K ≤ m) :
    accept (tensor (outer p q) m)
        (fun x => regretAt p q (ν.charge n ε K) (prep K h x)) ≤
      80/(K:ℝ) + ν.charge n ε K / 1000 := by
  have hk : 0 < K/8 := by omega
  have hx : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have h1 : size K ≤ K := by unfold size; omega
  have h2 : K ≤ 8*(K/8+K/8) := by omega
  have hr := one_choice hp hq hn he he' hd hk hx h2 ν (hc _ _ h1 h2)
  have hz : 0 ≤ rate (ν.price n ε K) := div_nonneg (ν.price_bounds hn ε hx).1 (by norm_num)
  unfold prep
  rw [avg_cut (Decision.law_outer hp hq) h (fun x =>
    regretAt p q (ν.charge n ε K) (joinWager K x))]
  unfold width
  rw [avg_split]
  simp only [joinWager,Equiv.symm_apply_apply]
  refine (wager_loss hp hq hk hz hr).trans (add_le_add_left ?_ _)
  rw [div_le_div_iff₀ (by positivity) hx]
  linarith only [show (K:ℝ) ≤ 8*(↑(K/8+K/8):ℝ) by exact_mod_cast h2]

end Joint.Stage
#print axioms Joint.Stage.prep_loss
