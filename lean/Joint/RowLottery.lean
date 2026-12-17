module

public import Joint.RowRoute

@[expose] public section

/-!
# Marginalizing the routing selectors

A routing distribution is required only at an enabled time.
Consequently the mask type can be empty. The null light law is
implemented as an independent selector table and a binary subtype.
-/
noncomputable section
namespace Joint.Stage.Rows.Line
open Draw
open scoped Classical
variable {T : ℕ} {c b : ℝ} {J : Type} [Fintype J] (D : Line T)

def Routing (ρ : Fin T → J → ℝ) := ∀ i, D.enabled i = true → Law (ρ i)
def selector (b : ℝ) (ρ : Fin T → J → ℝ) (i : Fin T) : Option J → ℝ
  | none => if D.enabled i then 1-switchProb b else 1
  | some j => if D.enabled i then switchProb b*ρ i j else 0

def lottery (b : ℝ) (ρ : Fin T → J → ℝ) := independent (D.selector b ρ)

def subtype (b : ℝ) (v : Bool) := if v then 1-missing b else missing b

def implement (c b : ℝ) (y : J → ℝ) (ρ : Fin T → J → ℝ) (v : Bool) (x : Trace T) :=
  accept (D.lottery b ρ) (fun s => product (D.policyAt c b y v s) x)

def simulated (c b : ℝ) (y : J → ℝ) (ρ : Fin T → J → ℝ) (x : Trace T) :=
  accept (subtype b) (fun v => D.implement c b y ρ v x)

def packets (c b : ℝ) (y : J → ℝ) (ρ : Fin T → J → ℝ)
    (v : Bool) (l : Fin T) (j : J) (x : Trace T) :=
  if D.pivot b l x then switchProb b*ρ l j*product (D.changed c b (y j) v l) x else 0

def switched (c b : ℝ) (y : J → ℝ) (ρ : Fin T → J → ℝ) (l : Fin T)
    (j : J) (x : Trace T) :=
  (1-missing b)*D.packets c b y ρ true l j x

theorem keep_total (b : ℝ) (x : Trace T) (hn : ∀ l, ¬D.pivot b l x) :
    product (D.keep b) x = 1 := by
  unfold product keep
  exact Finset.prod_eq_one (fun i _ => ite_eq_right (hn i))

theorem keep_pivot {l : Fin T} {x : Trace T} (hp : D.pivot b l x) :
    product (D.keep b) x = 1-switchProb b := by
  unfold product
  rw [Finset.prod_eq_single l]
  · exact ite_eq_left hp
  · exact fun i _ hi => ite_eq_right (fun h => hi (D.pivot_unique h hp))
  · simp

omit [Fintype J] in
theorem true_only (c b : ℝ) (y : J → ℝ) (ρ : Fin T → J → ℝ) (l : Fin T)
    (j : J) (x : Trace T) : D.packets c b y ρ false l j x = 0 := by
  unfold packets
  split
  next hp =>
    obtain ⟨ht,_,_,_⟩ := (D.selected_iff _ _).mp hp.1
    suffices hz : product (D.changed c b (y j) false l) x = 0 by rw [hz,mul_zero]
    apply Finset.prod_eq_zero (Finset.mem_univ l)
    simp only [changed,lt_self_iff_false,ite_false,original,ht,ite_true,reality,
      Bool.false_eq_true]
    cases e : x l with
    | none => exact (hp.2.1 e).elim
    | some v => rw [fair_hit]; norm_num
  · rfl

namespace Small
variable {D} (h : D.Small c b) {ρ : Fin T → J → ℝ}
include h

theorem selector_law (hr : D.Routing ρ) (i : Fin T) : Law (D.selector b ρ i) := by
  have h₁ := switch_range h.hb' h.hb.le
  by_cases he : D.enabled i = true
  · refine ⟨?_,?_⟩
    · rintro (_|j)
      · simpa only [selector,ite_eq_left he] using sub_nonneg.mpr h₁.2
      · simpa only [selector,ite_eq_left he] using mul_nonneg h₁.1 ((hr i he).1 j)
    · convert hasSum_fintype (D.selector b ρ i) using 1
      rw [Fintype.sum_option]
      simp only [selector,ite_eq_left he,← Finset.mul_sum,Decision.mass (hr i he)]
      ring
  · refine ⟨?_,?_⟩
    · rintro (_|j) <;> simp [selector,he]
    · convert hasSum_fintype (D.selector b ρ i) using 1
      simp [Fintype.sum_option,selector,he]

omit [Fintype J] in
theorem subtype_law : Law (subtype b) := by
  have hh := missing_range h.hb' h.hb.le
  refine ⟨?_,?_⟩
  · intro v
    cases v <;> simp [subtype] <;> linarith only [hh.1,hh.2]
  · convert hasSum_fintype (subtype b) using 1
    simp [subtype]

theorem lottery_law (hr : D.Routing ρ) : Law (D.lottery b ρ) :=
  law_independent (h.selector_law hr)

theorem implemented (hr : D.Routing ρ) (y : J → ℝ) (v : Bool) (x : Trace T) :
    D.implement c b y ρ v x = product (D.original c b v) x * product (D.keep b) x +
      ∑ l, ∑ j, D.packets c b y ρ v l j x := by
  by_cases hex : ∃ l, D.pivot b l x
  · obtain ⟨l,hp⟩ := hex
    have ha := (D.pivot_hits hp).1
    let f : Option J → ℝ
      | none => product (D.original c b v) x
      | some j => product (D.changed c b (y j) v l) x
    have he : D.implement c b y ρ v x = accept (D.selector b ρ l) f := by
      unfold implement lottery
      rw [← coordinate_expect (h.selector_law hr) l f]
      apply congrArg (accept _)
      funext s
      rw [D.policy_change c y v s hp]
      cases s l <;> rfl
    rw [he,D.keep_pivot hp,Finset.sum_eq_single l]
    · rw [accept,tsum_fintype,Fintype.sum_option]
      simp only [selector,ite_eq_left ha,f,packets,ite_eq_left hp]
      rw [mul_comm (1-switchProb b)]
    · intro i _ hne
      have hn : ¬D.pivot b i x := fun h' => hne (D.pivot_unique h' hp)
      simp [packets,hn]
    · simp
  · have hn := not_exists.mp hex
    unfold implement
    simp only [fun s => D.policy_no_change c b y v s hn,D.keep_total b x hn,mul_one,
      Decision.accept_const (h.lottery_law hr),packets,hn,ite_false,
      Finset.sum_const_zero,add_zero]

theorem exact_split (hr : D.Routing ρ) (y : J → ℝ) (x : Trace T) :
    D.simulated c b y ρ x = D.survivor c b x + ∑ l, ∑ j, D.switched c b y ρ l j x := by
  rw [simulated,accept,tsum_fintype,Fintype.sum_bool]
  simp only [subtype,Bool.false_eq_true,ite_false,ite_true,h.implemented hr,
    D.true_only,Finset.sum_const_zero,add_zero,switched,← Finset.mul_sum,survivor]
  rw [← h.split_original x]
  ring

end Small
end Joint.Stage.Rows.Line
#print axioms Joint.Stage.Rows.Line.Small.exact_split
