module

public import Joint.RowWeighted

@[expose] public section

/-!
# One row, including the common mask population

The mask weights are prior probabilities. A routed path can only
choose a destination of positive weight. The reserve for the squared
density is computed before mixing with the light population.
-/
noncomputable section
namespace Joint.Stage.Rows.Line
open scoped Classical
variable {T : ℕ} {c b : ℝ} {J : Type} [Fintype J] (D : Line T)

def reserve (T : ℕ) (y β : J → ℝ) (x : Trace T) :=
  ∑ j, β j * maskPath T (y j) x

def blend (y β : J → ℝ) (p : Trace T → ℝ) (x : Trace T) :=
  (1-∑ j, β j)*p x + reserve T y β x

def paid (c b : ℝ) (y β : J → ℝ) (ρ : Fin T → J → ℝ) (i : Fin T) :=
  if D.enabled i then ∑ j, D.packetCost c b y ρ i j / β j else 0

def switchedAll (c b : ℝ) (y : J → ℝ) (ρ : Fin T → J → ℝ) (x : Trace T) :=
  ∑ i, ∑ j, D.switched c b y ρ i j x

structure Allowed (c : ℝ) (y β : J → ℝ) (ρ : Fin T → J → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ β j
  mass : ∑ j, β j ≤ 1
  odds : ∀ j, 0 < y j
  cap : ∀ j, y j ≤ 1
  cover : ∀ j, c ≤ chance (y j)
  routing : D.Routing ρ
  supported : ∀ i j, β j = 0 → ρ i j = 0

variable {D} {y β : J → ℝ} {ρ : Fin T → J → ℝ}

namespace Allowed
variable (a : D.Allowed c y β ρ)
include a

theorem weight_range : 0 ≤ 1-∑ j, β j ∧ 1-∑ j, β j ≤ 1 :=
  ⟨sub_nonneg.mpr a.mass,sub_le_self _ (Finset.sum_nonneg fun j _ => a.nonneg j)⟩

theorem cells_nonneg (j : J) (x : Trace T) : 0 ≤ β j * maskPath T (y j) x :=
  mul_nonneg (a.nonneg j) (mask_path_pos (a.odds j) x).le

theorem reserve_nonneg (x : Trace T) : 0 ≤ reserve T y β x :=
  Finset.sum_nonneg fun j _ => a.cells_nonneg j x

theorem blend_law {p : Trace T → ℝ} (hp : Law p) : Law (blend y β p) := by
  refine ⟨fun x => add_nonneg (mul_nonneg a.weight_range.1 (hp.1 x)) (a.reserve_nonneg x),?_⟩
  convert hasSum_fintype (blend y β p) using 1
  unfold blend reserve
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Decision.mass hp,Finset.sum_comm]
  simp only [← Finset.mul_sum,Decision.mass (mask_path_law (a.odds _).le),mul_one]
  ring

theorem blend_roots {p q : Trace T → ℝ} (hp : Law p) (hq : Law q) :
    roots (blend y β p) (blend y β q) ≤ roots p q :=
  (roots_mix hp hq a.reserve_nonneg a.weight_range.1).trans
    (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) a.weight_range.2)

end Allowed

namespace Small
variable (h : D.Small c b) (a : D.Allowed c y β ρ)
include h a

theorem packet_scaled (i : Fin T) (j : J) :
    Charge (D.switched c b y ρ i j) (fun x => β j * maskPath T (y j) x)
      (D.packetCost c b y ρ i j / β j) := by
  rcases (a.nonneg j).eq_or_lt with he|hp
  · have hh : D.switched c b y ρ i j = fun _ => 0 := by
      funext x
      simp [switched,packets,a.supported i j he.symm]
    rw [hh,← he,div_zero]
    exact zero_charge _
  exact (h.packet_charge ρ i j (a.odds j) (a.cap j) (a.cover j)).scale_ref hp

theorem packet_paid (i : Fin T) :
    Charge (fun x => ∑ j, D.switched c b y ρ i j x) (reserve T y β)
      (D.paid c b y β ρ i) := by
  unfold paid
  split
  · exact charge_ref_sum a.cells_nonneg (h.packet_scaled a i)
  next hn =>
    simp only [fun (j : J) x => D.switched_off (c := c) (b := b) y ρ j hn x,
      Finset.sum_const_zero]
    exact zero_charge _

theorem switches_charge :
    Charge (D.switchedAll c b y ρ) (reserve T y β) (∑ i, D.paid c b y β ρ i) := by
  refine charge_disjoint (h.packet_paid a) ?_
  intro x i j hi hj
  have hh (l : Fin T) (hn : (∑ k, D.switched c b y ρ l k x) ≠ 0) : D.pivot b l x := by
    by_contra hp
    apply hn
    simp only [fun k => D.switched_zero (c := c) y ρ k hp,Finset.sum_const_zero]
  exact D.pivot_unique (hh i hi) (hh j hj)

theorem blend_charge :
    Charge (fun x => blend y β (D.simulated c b y ρ) x - blend y β (product (D.reference c b)) x)
      (blend y β (product (D.reference c b)))
      (2*(2*(∑ i, D.survivalCost c b i)+(∑ i, D.paid c b y β ρ i))) := by
  let p := 1-∑ j, β j
  let w := product (D.reference c b)
  have hp : 0 ≤ p := a.weight_range.1
  have hp' : p ≤ 1 := a.weight_range.2
  have hw : Law w := (D.reference_valid h.hc.le h.low.le h.weak).law
  have hl := (density_scale h.survivor_charge hp).ref
    (r := blend y β w) (fun x => le_add_of_nonneg_right (a.reserve_nonneg x))
  have hs := ((h.switches_charge a).scale p).ref
    (r := blend y β w) (fun x => le_add_of_nonneg_left (mul_nonneg hp (hw.1 x)))
  have ho := (hl.add2 hs).mono (d := 2*(2*(∑ i, D.survivalCost c b i)+
      (∑ i, D.paid c b y β ρ i))) (by
    have h₁ := mul_le_of_le_one_left h.survivor_charge.nonneg hp'
    have h₂ := mul_le_of_le_one_left (h.switches_charge a).nonneg
      (show p^2 ≤ 1 by nlinarith only [hp,hp'])
    linarith only [h₁,h₂])
  apply ho.compare _ (fun _ => le_rfl)
  intro x
  unfold blend switchedAll
  rw [h.exact_split a.routing]
  unfold p
  exact le_of_eq (by ring)

end Small
end Joint.Stage.Rows.Line
#print axioms Joint.Stage.Rows.Line.Small.blend_charge
