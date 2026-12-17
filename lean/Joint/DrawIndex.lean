module

public import Joint.DrawDecode

@[expose] public section

/-!
# Local queries for a selected pair sample

A selected column asks for just one coordinate of one pair. An unused
column asks for nothing. Conditioning on these queries will reconstruct
the full column tape while consuming exactly the prescribed pair law.
-/

noncomputable section
namespace Joint.Stage.Draw
open Decision
open scoped Classical

variable {A X Y : Type} {t : ℕ} {e : Request t → Fin (64*t)}
  {b : Tape Bool t}

/-- The only information about the target sample that column j can see. -/
def query (e : Request t → Fin (64*t)) (j : Fin (64*t)) (x : Trials X t) : Option X :=
  Function.extend e (fun z => some (if z.2 then (x z.1).1 else (x z.1).2)) (fun _ => none) j

theorem query_injective (he : Function.Injective e) :
    Function.Injective (fun (x : Trials X t) j => query e j x) := by
  intro x y h
  funext i
  apply Prod.ext
  · simpa [query,he.extend_apply] using congrFun h (e (i,true))
  · simpa [query,he.extend_apply] using congrFun h (e (i,false))

/-- For a trusted tape, earlier blocks only query earlier pairs. -/
theorem query_prefix (hb : Enough (backwards b)) {i : Fin t} {x y : Trials X t}
    (hxy : ∀ k, k < i → x k = y k) (j : Fin (64*t)) (hj : j.val < 64*i.val) :
    query (late hb) j x = query (late hb) j y := by
  by_cases h : j ∈ Set.range (late hb)
  · obtain ⟨z,rfl⟩ := h
    have hz := (late_valid hb z).1
    have hu : z.1 < i := by omega
    simp only [query,(late_injective hb).extend_apply,hxy _ hu]
  · simp only [query,Function.extend_apply' _ _ _ h]

variable [Nonempty Y]

/-- Label of a column in the selected experiment. The label takes values
in the visible alphabet, so no inverse of the reading maps is needed. -/
def label (read : A → Option Y) (g h : Y → X) (e : Request t → Fin (64*t)) (j : Fin (64*t))
    (a : A) : Option X :=
  Function.extend e (fun z => some (if z.2 then g (value read a) else h (value read a)))
    (fun _ => none) j

theorem query_collect (read : A → Option Y) (g h : Y → X) (he : Function.Injective e)
    (a : Tape A t) (j : Fin (64*t)) :
    query e j (collect read g h e a) = label read g h e j (a j) := by
  by_cases h' : j ∈ Set.range e
  · obtain ⟨⟨i,c⟩,rfl⟩ := h'
    cases c <;> simp [query,label,he.extend_apply,collect]
  · simp only [query,label,Function.extend_apply' _ _ _ h']

/-- Conditional column law given the full string of success indicators. -/
def column (read : A → Option Y) (w : A → ℝ) (b : Tape Bool t) (j : Fin (64*t)) : A → ℝ :=
  posterior w (mark read) (b j)

omit [Nonempty Y] in
theorem flag_column_law {w : A → ℝ} (hw : Law w) (read : A → Option Y)
    (b : Tape Bool t) (j : Fin (64*t)) : Law (column read w b j) :=
  law_posterior hw _ _

variable [Fintype A] [Fintype X] [Fintype Y]
  {w : A → ℝ} {r : Y → ℝ} {p q : X → ℝ} {read : A → Option Y} {g h : Y → X}

/-- The product of local query probabilities is the target sample mass.
The injection accounts for each source of each pair once. Unselected
columns contribute exactly one, regardless of their flags. -/
theorem query_mass (hw : Law w) (hr : Law r) (hs : Reads read w r)
    (hg : Sends g r p) (hh : Sends h r q)
    (he : Function.Injective e) (hb : ∀ z, b (e z) = true) (x : Trials X t) :
    tensor (outer p q) t x =
      ∏ j, extract (column read w b j) (label read g h e j) (query e j x) := by
  let d (z : Request t) := if z.2 then p (x z.1).1 else q (x z.1).2
  have hv : tensor (outer p q) t x = ∏ z, d z := by
    rw [Fintype.prod_prod_type]
    simp only [Fintype.prod_bool,d,ite_true,Bool.false_eq_true,ite_false,tensor,outer]
  rw [hv]
  apply Fintype.prod_of_injective e he
  · intro j hj
    have hu : label read g h e j = (fun _ => none) := by
      funext a
      rw [label,Function.extend_apply' _ _ _ hj]
    rw [hu,query,Function.extend_apply' _ _ _ hj]
    simp only [extract,mixture,point,ite_true,accept_const (flag_column_law hw read b j)]
  · rintro ⟨i,c⟩
    cases c
    · have hl : label read g h e (e (i,false)) =
          (fun a => some (h (value read a))) := by
        funext a
        simp [label,he.extend_apply]
      simpa only [d,hl,query,he.extend_apply,column,hb,Bool.false_eq_true,ite_false]
        using! (hs.project hw hr hh (x i).2).symm
    · have hl : label read g h e (e (i,true)) =
          (fun a => some (g (value read a))) := by
        funext a
        simp [label,he.extend_apply]
      simpa only [d,hl,query,he.extend_apply,column,hb,ite_true]
        using! (hs.project hw hr hg (x i).1).symm

end Joint.Stage.Draw

#print axioms Joint.Stage.Draw.query_prefix
#print axioms Joint.Stage.Draw.query_mass
