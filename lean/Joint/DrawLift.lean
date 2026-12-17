module

public import Joint.DrawTranspose
public import Joint.DrawRows

@[expose] public section

/-!
# A single test on the array

At fixed scripts and fixed private filler, the reconstructed trusted
tape is unchanged. Every committed private column has been determined
before the corresponding trusted block. The filler is then integrated
out along with the independent scripts.
-/

noncomputable section
namespace Joint.Stage.Draw
open Online Rows Decision
open scoped Classical
variable {N R M : ℕ}

def runGrid (S : Plan R M) (D : Line (size R M)) (s : Fin N → Script (size R M))
    (u : Tape (Column N) M) (x : Tape (Column N) R) : Grid N (size R M) :=
  fun d => replay D (s d) (merge S u x d)

theorem run_truth (S : Plan R M) {D : Line (size R M)} (hD : D.auth = certified S)
    (s : Fin N → Script (size R M)) (u : Tape (Column N) M) (x : Tape (Column N) R) :
    trustedView S (runGrid S D s u x) = x := by
  funext j i
  have hj : D.auth (trustedAt S j) = true := by rw [hD,trusted_certified]
  rw [trustedView,runGrid,replay_auth D _ _ hj,merge_trusted]

/-- Every fixed script and filler gives a deterministic, admissible tape
strategy. No restriction is imposed on an uncommitted private tail. -/
theorem run_causal (S : Plan R M) (D : Line (size R M))
    (s : Fin N → Script (size R M)) (u : Tape (Column N) M) :
    CausalTape S (fun x => privateView S (runGrid S D s u x)) := by
  intro i x y he j hj
  funext d
  exact replay_prefix D (s d) (slot S i 0).val (merge_prefix S u i he d)
    (privateAt S j) (private_before S i j hj 0)

def gridTest (S : Plan R M) (F : Tape (Column N) M → Tape (Column N) R → ℝ)
    (y : Grid N (size R M)) : ℝ :=
  F (privateView S y) (trustedView S y)

theorem grid_honest (S : Plan R M) (p : Fin N → Entry → ℝ)
    (F : Tape (Column N) M → Tape (Column N) R → ℝ) :
    accept (independent fun i => tensor (p i) (size R M)) (gridTest S F) =
      accept (tensor (independent p) (64*M)) (fun u =>
        accept (tensor (independent p) (64*R)) (F u)) := by
  rw [grid_expect S p]
  simp only [gridTest,view_private,view_trusted]

/-- The null bound holds exactly for products of independently randomized
row strategies. The threshold does not incur a second extraction loss. -/
theorem grid_sound (S : Plan R M) {D : Line (size R M)} (hD : D.auth = certified S)
    {p : Fin N → Entry → ℝ} (hp : ∀ i, Law (p i))
    {a : Fin N → Kernel Entry (size R M)} (ha : ∀ i, D.Authentic (p i) (a i))
    {F : Tape (Column N) M → Tape (Column N) R → ℝ} {c : ℝ}
    (hs : ∀ d, CausalTape S d →
      accept (tensor (independent p) (64*R)) (fun x => F (d x) x) ≤ c) :
    accept (independent fun i => product (a i)) (gridTest S F) ≤ c := by
  rw [grid_replay hp ha]
  have hseed := law_independent (fun i => script_law (ha i).1)
  have hfill := tensor_law (law_independent hp) (64*M)
  refine (accept_mono hseed (g := fun _ => c) ?_).trans_eq (accept_const hseed c)
  intro s
  rw [grid_expect S p]
  refine (accept_mono hfill (g := fun _ => c) ?_).trans_eq (accept_const hfill c)
  intro u
  change accept (tensor (independent p) (64*R)) (fun x =>
    F (privateView S (runGrid S D s u x)) (trustedView S (runGrid S D s u x))) ≤ c
  simp only [run_truth S hD]
  exact hs _ (run_causal S D s u)

end Joint.Stage.Draw

#print axioms Joint.Stage.Draw.run_causal
#print axioms Joint.Stage.Draw.run_truth
#print axioms Joint.Stage.Draw.grid_honest
#print axioms Joint.Stage.Draw.grid_sound
