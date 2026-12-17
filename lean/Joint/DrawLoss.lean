module

public import Joint.DrawSim
public import Joint.DrawTail

@[expose] public section

/-!
# Unconditional loss of the two decoders

The same deterministic test applies to every law. For honesty both
independent tapes can fail, each at cost at most 1/200. For soundness
only the trusted failure probability is charged.
-/

noncomputable section
namespace Joint.Stage.Draw
open Online Decision
open scoped Classical

private theorem on_good {B : Type} [Fintype B] {w : B → ℝ} (hw : Law w)
    {bad : B → Prop} {d : ℝ} (hb : prob w bad ≤ d)
    {u v : B → ℝ} (hu : ∀ b, u b ≤ 1) (hv : ∀ b, 0 ≤ v b)
    (he : ∀ b, ¬bad b → u b ≤ v b) : accept w u ≤ accept w v + d := by
  have h (b : B) : u b ≤ v b + if bad b then 1 else 0 := by
    split
    · exact (hu b).trans (le_add_of_nonneg_left (hv b))
    next hg => rw [add_zero]; exact he b hg
  have h' := accept_mono hw h
  rw [avg_add,← prob_eq] at h'
  exact h'.trans (add_le_add le_rfl hb)

variable {A X Y : Type} [Nonempty Y] {R M t : ℕ}

/-- The lifted test uses only the input table and the deterministic decoders. -/
def lifted (read : A → Option Y) (g h : Y → X)
    (f : Trials X M → Trials X R → ℝ) (u : Tape A M) (x : Tape A R) : ℝ :=
  f (privatePairs read g h u) (trustedPairs read g h x)

theorem lifted_test (read : A → Option Y) (g h : Y → X)
    {f : Trials X M → Trials X R → ℝ} (hf : ∀ u, Test (f u)) :
    ∀ u, Test (lifted read g h f u) := fun _ _ => hf _ _

variable [Fintype A] [Fintype X] [Fintype Y]
  {w : A → ℝ} {r : Y → ℝ} {p q : X → ℝ} {read : A → Option Y} {g h : Y → X}

private theorem one_loss (hw : Law w) (hr : Law r) (hp : Law p) (hq : Law q)
    (hs : Reads read w r) (hg : Sends g r p) (hh : Sends h r q)
    {bad : Tape Bool t → Prop}
    (hb : prob (tensor (extract w (mark read)) (64*t)) bad ≤ 1/200)
    (decode : Tape Bool t → Tape A t → Trials X t)
    (he : ∀ b, ¬bad b → ∃ e : Request t → Fin (64*t),
      Function.Injective e ∧ (∀ z, b (e z) = true) ∧ decode b = collect read g h e)
    {f : Trials X t → ℝ} (hf : Test f) :
    accept (tensor (outer p q) t) f - 1/200 ≤
      accept (tensor w (64*t)) (fun a => f (decode (marks read a) a)) := by
  rw [split_flags hw read (fun b a => f (decode b a)), sub_le_iff_le_add]
  have hflags := tensor_law (law_extract hw (mark read)) (64*t)
  have h₁ := (accept_range (tensor_law (law_outer hp hq) t) hf).2
  have h₀ (b : Tape Bool t) : 0 ≤ accept (independent (column read w b))
      (fun a => f (decode b a)) :=
    (accept_range (law_independent (flag_column_law hw read b)) (fun _ => hf _)).1
  refine (accept_const hflags _).symm.le.trans (on_good hflags hb (fun _ => h₁) h₀ ?_)
  intro b hgood
  obtain ⟨e,hi,hu,hd⟩ := he b hgood
  rw [hd]
  exact (exact_collect hw hr hs hg hh hi hu f).symm.le

/-- The private decoder only consults the prefix available to each pair. -/
theorem private_loss (hw : Law w) (hr : Law r) (hp : Law p) (hq : Law q)
    (hs : Reads read w r) (hg : Sends g r p) (hh : Sends h r q)
    {f : Trials X t → ℝ} (hf : Test f) :
    accept (tensor (outer p q) t) f - 1/200 ≤
      accept (tensor w (64*t)) (fun a => f (privatePairs read g h a)) := by
  refine one_loss hw hr hp hq hs hg hh
    (forward_tail (law_extract hw (mark read)) (hs.weighted hr).1 t)
    (report read g h) ?_ hf
  intro b hgood
  have hb : Enough b := not_not.mp hgood
  exact ⟨early hb,early_injective hb,fun z => (early_valid hb z).2,report_collect _ _ _ hb⟩

/-- The trusted decoder looks backwards and uses the suffix bound. -/
theorem trusted_loss (hw : Law w) (hr : Law r) (hp : Law p) (hq : Law q)
    (hs : Reads read w r) (hg : Sends g r p) (hh : Sends h r q)
    {f : Trials X t → ℝ} (hf : Test f) :
    accept (tensor (outer p q) t) f - 1/200 ≤
      accept (tensor w (64*t)) (fun a => f (trustedPairs read g h a)) := by
  refine one_loss hw hr hp hq hs hg hh
    (backward_tail (law_extract hw (mark read)) (hs.weighted hr).1 t)
    (trusted read g h) ?_ hf
  intro b hgood
  have hb : Enough (backwards b) := not_not.mp hgood
  exact ⟨late hb,late_injective hb,fun z => (late_valid hb z).2,trusted_collect _ _ _ hb⟩

/-- Power comparison without rounding the target threshold. -/
theorem honest_loss (hw : Law w) (hr : Law r) (hp : Law p) (hq : Law q)
    (hs : Reads read w r) (hg : Sends g r p) (hh : Sends h r q)
    {f : Trials X M → Trials X R → ℝ} (hf : ∀ u, Test (f u)) :
    accept (tensor (outer p q) M) (fun u => accept (tensor (outer p q) R) (f u)) - 1/100 ≤
      accept (tensor w (64*M)) (fun u => accept (tensor w (64*R)) (lifted read g h f u)) := by
  have h₁ := private_loss hw hr hp hq hs hg hh
    (f := fun u => accept (tensor (outer p q) R) (f u))
    (fun u => accept_range (tensor_law (law_outer hp hq) R) (hf u))
  have h₂ := accept_mono (tensor_law hw (64*M)) (fun a =>
    trusted_loss hw hr hp hq hs hg hh (hf (privatePairs read g h a)))
  rw [avg_sub,accept_const (tensor_law hw (64*M))] at h₂
  exact le_trans (by linarith only [h₁]) h₂

/-- Soundness comparison. The potential private shortage is free because
the fixed-table null guarantee already covers all private strings. -/
theorem sound_loss (hw : Law w) (hr : Law r) (hs : Reads read w r)
    (hg : Sends g r p) (hh : Sends h r q)
    {S : Plan R M} {f : Trials X M → Trials X R → ℝ} (hf : ∀ u, Test (f u))
    {c : ℝ} (hc : 0 ≤ c)
    (hn : ∀ d, Causal S d → accept (tensor (outer p q) R) (fun x => f (d x) x) ≤ c)
    {a : Tape A R → Tape A M} (ha : CausalTape S a) :
    accept (tensor w (64*R)) (fun x => lifted read g h f (a x) x) ≤ c + 1/200 := by
  let T (b : Tape Bool R) (v : Tape A R) :=
    f (privatePairs read g h (a v)) (trusted read g h b v)
  have hflags := tensor_law (law_extract hw (mark read)) (64*R)
  have hδ := backward_tail (law_extract hw (mark read)) (hs.weighted hr).1 R
  have h₁ (b : Tape Bool R) : accept (independent (column read w b)) (T b) ≤ 1 :=
    (accept_range (law_independent (flag_column_law hw read b)) (fun _ => hf _ _)).2
  refine (split_flags hw read T).le.trans ?_
  refine (on_good hflags hδ h₁ (v := fun _ => c) (fun _ => hc) ?_).trans_eq ?_
  · intro b hgood
    have hb : Enough (backwards b) := not_not.mp hgood
    exact exact_sound hw hr hs hg hh ha hb hn
  · rw [accept_const hflags]

end Joint.Stage.Draw

#print axioms Joint.Stage.Draw.honest_loss
#print axioms Joint.Stage.Draw.sound_loss
