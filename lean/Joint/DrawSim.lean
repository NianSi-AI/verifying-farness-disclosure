module

public import Joint.DrawIndex

@[expose] public section

/-!
# Exact simulation at fixed flags

Each entry of a random table is drawn in advance from the conditional
column law for its own flag and possible output. The whole table is
independent of the target sample. Once it is fixed, the earlier trusted
columns and hence every committed report can be recovered on time.
-/

noncomputable section
namespace Joint.Stage.Draw
open Online Decision
open scoped Classical

variable {A X Y : Type} {R M t : ℕ}

/-- One local lookup table per column. -/
abbrev Seed (A X : Type) (t : ℕ) := Tape (Option X → A) t

def rebuild (e : Request t → Fin (64*t)) (s : Seed A X t) (x : Trials X t) : Tape A t :=
  fun j => s j (query e j x)

variable [Nonempty Y]

/-- Fixing the table yields a deterministic strategy. Its validity is
pointwise in the entire sample, including probability-zero inputs. -/
theorem replay_causal (read : A → Option Y) (g h : Y → X)
    {S : Plan R M} {a : Tape A R → Tape A M} (ha : CausalTape S a)
    {b : Tape Bool R} (hb : Enough (backwards b)) (s : Seed A X R) :
    Causal S (fun x => privatePairs read g h (a (rebuild (late hb) s x))) := by
  intro i x y he j hj
  apply private_prefix read g h (q := S.H i) _ j hj
  apply ha i
  intro k hk
  exact congrArg (s k) (query_prefix hb he k hk)

variable [Fintype X]

/-- Distribution of the table conditional on the flags. -/
def seedLaw (read : A → Option Y) (g h : Y → X) (w : A → ℝ)
    (b : Tape Bool t) (e : Request t → Fin (64*t)) : Seed A X t → ℝ :=
  independent fun j => independent (posterior (column read w b j) (label read g h e j))

variable [Fintype A] {w : A → ℝ}

theorem seed_law (read : A → Option Y) (g h : Y → X) (hw : Law w)
    (b : Tape Bool t) (e : Request t → Fin (64*t)) : Law (seedLaw read g h w b e) :=
  law_independent fun j => law_independent fun _ => law_posterior (flag_column_law hw read b j) _ _

variable [Fintype Y] {r : Y → ℝ} {p q : X → ℝ} {read : A → Option Y} {g h : Y → X}
  {b : Tape Bool t} {e : Request t → Fin (64*t)}

/-- Joint identity for the selected pairs and the *whole* underlying tape.
This keeps the discarded columns and all the information within a success
column, including information lost under non-injective maps. -/
theorem exact_simulation (hw : Law w) (hr : Law r) (hs : Reads read w r)
    (hg : Sends g r p) (hh : Sends h r q)
    (he : Function.Injective e) (hb : ∀ z, b (e z) = true)
    (T : Trials X t → Tape A t → ℝ) :
    accept (independent (column read w b)) (fun a => T (collect read g h e a) a) =
      accept (seedLaw read g h w b e) (fun s =>
        accept (tensor (outer p q) t) (fun x => T x (rebuild e s x))) := by
  rw [split_labels (flag_column_law hw read b) (label read g h e) (query e)
    (collect read g h e) (query_injective he) (query_collect read g h he)
    (query_mass hw hr hs hg hh he hb) T]
  rw [avg_comm (seedLaw read g h w b e) (tensor (outer p q) t)
    (fun s x => T x (rebuild e s x))]
  apply congrArg (accept (tensor (outer p q) t))
  funext x
  exact (sample_table
    (u := fun j => posterior (column read w b j) (label read g h e j))
    (fun j _ => law_posterior (flag_column_law hw read b j) _ _)
    (fun j => query e j x) (T x)).symm

/-- Extraction of the target pair sample, conditional on *any* fixed set
of flags permitting the chosen injection. -/
theorem exact_collect (hw : Law w) (hr : Law r) (hs : Reads read w r)
    (hg : Sends g r p) (hh : Sends h r q)
    (he : Function.Injective e) (hb : ∀ z, b (e z) = true)
    (f : Trials X t → ℝ) :
    accept (independent (column read w b)) (fun a => f (collect read g h e a)) =
      accept (tensor (outer p q) t) f := by
  simpa only [accept_const (seed_law read g h hw b e)] using
    exact_simulation hw hr hs hg hh he hb (fun x _ => f x)

/-- Exact upper bound on each good trusted flag string. There is no
restriction on the private flags and no conditioning on private success. -/
theorem exact_sound (hw : Law w) (hr : Law r) (hs : Reads read w r)
    (hg : Sends g r p) (hh : Sends h r q)
    {S : Plan R M} {a : Tape A R → Tape A M} (ha : CausalTape S a)
    {u : Tape Bool R} (hu : Enough (backwards u))
    {f : Trials X M → Trials X R → ℝ} {c : ℝ}
    (hn : ∀ d, Causal S d → accept (tensor (outer p q) R) (fun x => f (d x) x) ≤ c) :
    accept (independent (column read w u)) (fun v =>
      f (privatePairs read g h (a v)) (trusted read g h u v)) ≤ c := by
  rw [trusted_collect read g h hu,
    exact_simulation hw hr hs hg hh (late_injective hu) (fun z => (late_valid hu z).2)
      (fun x v => f (privatePairs read g h (a v)) x)]
  exact (accept_mono (seed_law read g h hw u (late hu)) (fun s =>
    hn _ (replay_causal read g h ha hu s))).trans_eq (accept_const (seed_law read g h hw u _) c)

end Joint.Stage.Draw

#print axioms Joint.Stage.Draw.replay_causal
#print axioms Joint.Stage.Draw.exact_simulation
#print axioms Joint.Stage.Draw.exact_collect
#print axioms Joint.Stage.Draw.exact_sound
