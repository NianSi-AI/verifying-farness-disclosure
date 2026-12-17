module

public import Joint.Model
public import Joint.Tensor

@[expose] public section

/-!
# Finite training and evaluation

From every training pair choose one source fairly, retaining its label.
For a symbol i remember the latest sign seen so far and use zero before
the first hit. Average this register over all training steps. The score
needs neither an accuracy parameter nor a model of the pooled masses.
-/
noncomputable section
namespace Joint.Online
open scoped Classical

variable {X : Type} [Fintype X] {k : ℕ}

abbrev Obs (X : Type) := X × Bool

def tag (z : Bool) : ℝ := if z then 1 else -1

def signed (p q : X → ℝ) (z : Obs X) := if z.2 then p z.1 / 2 else q z.1 / 2

/-- The first index is the most recent draw. -/
def last (i : X) : {k : ℕ} → (Fin k → Obs X) → ℝ
  | 0, _ => 0
  | _+1, x => if (x 0).1 = i then tag (x 0).2 else last i (Fin.tail x)

def total (i : X) : {k : ℕ} → (Fin k → Obs X) → ℝ
  | 0, _ => 0
  | k+1, x => last (k := k+1) i x + total i (Fin.tail x)

def learn (x : Fin k → Obs X) (i : X) := total i x / k

def signal (p q Z : X → ℝ) := ∑ i, (p i-q i)*Z i
def noise (p q Z : X → ℝ) := ∑ i, (p i+q i)*(Z i)^2

def energy (p q : X → ℝ) (k : ℕ) :=
  ∑ i, (p i-q i)^2 / (2*(p i+q i+2/(k:ℝ)))

def scale (n k : ℕ) := min (1:ℝ) ((n:ℝ)/k)

def variance {Y : Type} (w f : Y → ℝ) :=
  accept w (fun x => (f x - accept w f)^2)

theorem signed_law {p q : X → ℝ} (hp : Law p) (hq : Law q) : Law (signed p q) := by
  refine ⟨fun z => ?_,?_⟩
  · unfold signed
    split
    · exact div_nonneg (hp.1 _) (by norm_num)
    · exact div_nonneg (hq.1 _) (by norm_num)
  · convert hasSum_fintype (signed p q) using 1
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, signed, Bool.false_eq_true,ite_false,ite_true,
      Finset.sum_add_distrib, div_eq_mul_inv,← Finset.sum_mul, Decision.mass hp,Decision.mass hq]
    norm_num

end Joint.Online
