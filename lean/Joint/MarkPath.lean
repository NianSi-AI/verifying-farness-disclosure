module

public import Joint.MarkStep

@[expose] public section

/-!
# Exact density of the entire unswitched law in the active range

The latent rate is constant for the whole path. A report depends on
that rate and the observed past, an incoming trusted observation has
its unchanged count law, and the survival probability is a function
only of the observed path. This proof covers paths of every finite
length, including impossible sign sequences.
-/

noncomputable section
namespace Joint.Stage.Marks

def effort (d : List Arrival) : ℝ := (d.map Arrival.exposure).sum

def tests (d : List Arrival) : ℝ :=
  (d.map (fun v => if v.trusted then v.exposure else 0)).sum

def seen (d : List Arrival) := d.flatMap Arrival.marks

def base (d : List Arrival) :=
  (d.map (fun v => poi v.exposure v.marks.length)).prod

def path (b r : ℝ) : ℝ → List ℝ → List Arrival → ℝ
  | _, _, [] => 1
  | e, x, d::ds => d.price b e x r *
      path b r (e*d.delta b e x) (x ++ d.marks) ds

def density (b : ℝ) : ℝ → List ℝ → List Arrival → ℝ
  | _, _, [] => 1
  | e, x, d::ds => d.loss b e x *
      density b (e*d.delta b e x) (x ++ d.marks) ds

def Valid (b : ℝ) (ds : List Arrival) := ∀ d ∈ ds, d.good b

variable {b w e : ℝ} {x : List ℝ} {ds : List Arrival}

theorem effort_nonneg (hd : Valid b ds) : 0 ≤ effort ds := by
  induction ds with
  | nil => simp [effort]
  | cons d ds ih =>
    have ha := hd d (by simp)
    have ht : Valid b ds := fun a h => hd a (List.mem_cons_of_mem _ h)
    rw [effort,List.map_cons,List.sum_cons]
    exact add_nonneg ha.1 (ih ht)

theorem tests_le (hd : Valid b ds) : tests ds ≤ effort ds := by
  induction ds with
  | nil => simp [tests,effort]
  | cons d ds ih =>
    have ha := hd d (by simp)
    have ht : Valid b ds := fun a h => hd a (List.mem_cons_of_mem _ h)
    rw [tests,List.map_cons,List.sum_cons,effort,List.map_cons,List.sum_cons]
    exact add_le_add (by split <;> first | exact ha.1 | exact le_rfl) (ih ht)

theorem product_avg {p p' a c : ℝ} (h : p*a=p'*avg p a c) (u v : ℝ) :
    avg p (a*u) (c*v) = avg p a c * avg p' u v := by
  unfold avg at h ⊢
  linear_combination (u-v)*h

namespace Active
variable (z : Active b w e)
include z

theorem product_bounds (hd : Valid b ds) (hw : w + effort ds ≤ 1/100) (x : List ℝ) :
    0 ≤ density b e x ds ∧ density b e x ds ≤ Real.exp (tests ds) := by
  induction ds generalizing w e x with
  | nil => norm_num [density,tests]
  | cons d ds ih =>
    have ha := hd d (by simp)
    have ht : Valid b ds := fun a h => hd a (List.mem_cons_of_mem _ h)
    have hu : w+d.exposure+effort ds ≤ 1/100 := by
      rw [add_assoc]
      exact hw
    have hs : w+d.exposure ≤ 1/100 :=
      (le_add_of_nonneg_right (effort_nonneg ht)).trans hu
    obtain ⟨hr,hr'⟩ := ih (z.next ha hs x) ht hu (x++d.marks)
    have hm : d.loss b e x ≤ Real.exp (if d.trusted then d.exposure else 0) := by
      by_cases he : d.trusted = true
      · rw [ite_eq_left he]
        exact (z.loss_range ha x).2
      · simp only [Arrival.loss,ite_eq_right he,Real.exp_zero,le_refl]
    have hl := (z.loss_range ha x).1
    rw [density,tests,List.map_cons,List.sum_cons,Real.exp_add]
    exact ⟨mul_nonneg hl hr,mul_le_mul hm hr' hr (Real.exp_pos _).le⟩

theorem path_exact (hd : Valid b ds) (hw : w+effort ds ≤ 1/100) (hx : Allowed b x) :
    even x * avg (post b e x.length) (path b (1+b) e x ds) (path b (1-b) e x ds) =
      even (x ++ seen ds) * base ds * density b e x ds := by
  induction ds generalizing w e x with
  | nil => simp [path,avg,seen,base,density]
  | cons d ds ih =>
    have ha := hd d (by simp)
    have ht : Valid b ds := fun a h => hd a (List.mem_cons_of_mem _ h)
    have hu : w+d.exposure+effort ds ≤ 1/100 := by
      rw [add_assoc]
      exact hw
    have hs : w+d.exposure ≤ 1/100 :=
      (le_add_of_nonneg_right (effort_nonneg ht)).trans hu
    have rr := ih (z.next ha hs x) ht hu (append_allowed hx ha.2)
    rw [path,path,product_avg (z.bayes_price ha hs x),←mul_assoc,z.price_exact ha hs hx]
    rw [mul_comm (even (x++d.marks)),mul_assoc,mul_assoc,
      mul_left_comm (even (x++d.marks)),rr]
    simp only [density,seen,List.flatMap_cons,List.append_assoc,base,
      List.map_cons,List.prod_cons]
    ring

end Active

theorem survival_formula (h : 0 ≤ b) (h' : b ≤ 1)
    (hd : Valid b ds) (hw : effort ds ≤ 1/100) :
    (path b (1+b) 1 [] ds + path b (1-b) 1 [] ds) / 2 =
      even (seen ds) * base ds * density b 1 [] ds ∧
    0 ≤ density b 1 [] ds ∧ density b 1 [] ds ≤ 2 := by
  have z := Active.initial h h'
  have hu : 0 + effort ds ≤ 1/100 := by rwa [zero_add]
  have hr := z.path_exact hd hu (show Allowed b [] by simp [Allowed])
  rw [show even [] = 1 by norm_num [even,pos,neg],
    one_mul, List.length_nil, List.nil_append,show post b 1 0 = 1/2 by norm_num [post,total]] at hr
  obtain ⟨hl,hb⟩ := z.product_bounds hd hu []
  have he := Real.exp_le_exp.mpr ((tests_le hd).trans hw)
  have hg := exp_small (show (0:ℝ) ≤ 1/100 by norm_num) (by norm_num)
  refine ⟨?_,hl,by linarith only [hb,he,hg]⟩
  rw [←hr,avg]
  ring

end Joint.Stage.Marks
#print axioms Joint.Stage.Marks.survival_formula
