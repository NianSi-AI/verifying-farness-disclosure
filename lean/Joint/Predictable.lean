module

public import Joint.Capital

@[expose] public section

/-!
# Finite-horizon predictable decisions

A rule is a function of a whole string with an explicit extensional
prefix requirement. In particular two strings need not agree at the
current position. Integrating one step at a time allows arbitrary
dependence on earlier strings, including the public releases.
-/

noncomputable section
namespace Joint.Stage
open Online
variable {Y Z : Type} {n : ℕ}

abbrev Rule (Y Z : Type) (n : ℕ) := Fin n → (Fin n → Y) → Z

def Predictable (a : Rule Y Z n) :=
  ∀ i x y, (∀ j, j < i → x j = y j) → a i x = a i y

def advance (a : Rule Y Z (n+1)) (y : Y) : Rule Y Z n :=
  fun i x => a i.succ (Fin.cons y x)

theorem Predictable.advance_rule {a : Rule Y Z (n+1)} (h : Predictable a) (y : Y) :
    Predictable (advance a y) := by
  intro i x z hx
  apply h
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simpa using (show j < i → x j = z j from hx j)

theorem Predictable.at_head {a : Rule Y Z (n+1)} (h : Predictable a) (x z : Fin (n+1) → Y) :
    a 0 x = a 0 z := h _ _ _ (by simp)

def product (a : Rule Y (Y → ℝ) n) (x : Fin n → Y) :=
  ∏ i, a i x (x i)

theorem product_cons {a : Rule Y (Y → ℝ) (n+1)} (h : Predictable a)
    (z : Fin (n+1) → Y) (y : Y) (x : Fin n → Y) :
    product a (Fin.cons y x) = a 0 z y * product (advance a y) x := by
  simp only [product, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,advance,
    h.at_head (Fin.cons y x) z]

variable [Fintype Y] {w : Y → ℝ}

theorem avg_head (w : Y → ℝ) (f : (Fin (n+1) → Y) → ℝ) :
    accept (tensor w (n+1)) f =
      accept w (fun y => accept (tensor w n) (fun x => f (Fin.cons y x))) := by
  rw [avg_cons, avg_comm]

theorem product_bound (hw : Law w) {a : Rule Y (Y → ℝ) n} (ha : Predictable a)
    (hn : ∀ i x y, 0 ≤ a i x y) (h : ∀ i x, accept w (a i x) ≤ 1) :
    accept (tensor w n) (product a) ≤ 1 := by
  induction n with
  | zero => simp [product,accept,tensor]
  | succ n ih =>
    have he : Nonempty Y := by
      by_contra hempty
      have := not_nonempty_iff.mp hempty
      simpa using Decision.mass hw
    let z : Fin (n+1) → Y := fun _ => Classical.choice he
    rw [avg_head]
    refine le_trans ?_ (h 0 z)
    apply Decision.accept_mono hw
    intro y
    have hr := ih (ha.advance_rule y)
      (fun i x t => hn i.succ (Fin.cons y x) t) (fun i x => h i.succ (Fin.cons y x))
    simp_rw [product_cons ha z]
    rw [avg_scale]
    exact mul_le_of_le_one_right (hn _ _ _) hr

def wealth (a : Rule Y (Y → ℝ) n) (x : Fin n → Y) :=
  ∏ i, capital (a i x (x i))

def earned (w : Y → ℝ) (a : Rule Y (Y → ℝ) n) (x : Fin n → Y) :=
  ∑ i, credit w (a i x)

omit [Fintype Y] in
theorem wealth_pos {a : Rule Y (Y → ℝ) n}
    (hn : ∀ i x y, |a i x y| ≤ 1) (x : Fin n → Y) :
    0 < wealth a x :=
  Finset.prod_pos fun _ _ => capital_pos (hn _ _ _)

theorem wealth_null (hw : Law w) {a : Rule Y (Y → ℝ) n} (ha : Predictable a)
    (hn : ∀ i x y, |a i x y| ≤ 1) (h : ∀ i x, accept w (a i x) = 0) :
    accept (tensor w n) (wealth a) ≤ 1 := by
  let b : Rule Y (Y → ℝ) n := fun i x y => capital (a i x y)
  have hb : Predictable b := by
    intro i x y he
    unfold b
    rw [ha i x y he]
  exact product_bound hw hb (fun i x y => (capital_pos (hn i x y)).le)
    (fun i x => (fair_step hw (h i x)).le)

theorem wealth_alt (hw : Law w) {a : Rule Y (Y → ℝ) n} (ha : Predictable a)
    (hn : ∀ i x y, |a i x y| ≤ 1) :
    accept (tensor w n) (fun x => Real.exp (earned w a x/4) / wealth a x) ≤ 1 := by
  let b : Rule Y (Y → ℝ) n := fun i x y =>
    Real.exp (credit w (a i x)/4)*(capital (a i x y))⁻¹
  have hb : Predictable b := by
    intro i x y he
    unfold b
    rw [ha i x y he]
  have hm := product_bound hw hb
    (fun i x y => mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (capital_pos (hn i x y)).le))
    (fun i x => compensated_step hw (hn i x) le_rfl)
  have he (x : Fin n → Y) :
      Real.exp (earned w a x/4) / wealth a x = product b x := by
    rw [earned, div_eq_mul_inv _ (4:ℝ), Finset.sum_mul, Real.exp_sum]
    simp only [product, b, Finset.prod_mul_distrib, Finset.prod_inv_distrib, wealth,div_eq_mul_inv]
  simp_rw [he]
  exact hm

end Joint.Stage
#print axioms Joint.Stage.wealth_null
#print axioms Joint.Stage.wealth_alt
