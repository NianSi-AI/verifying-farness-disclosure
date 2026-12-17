module

public import Joint.PanelRisk

@[expose] public section

/-!
# Candidate scores and adaptive reuse

Each candidate consists of a bounded score and a legal stake.
There can be many candidates per run, including unused ones. The
oracle price assigned to each of them enters the analysis alone.
-/

noncomputable section
namespace Joint.Stage
open Online

variable {X : Type}

structure Arm (X : Type) where
  Z : X → ℝ
  bound : ∀ x, |Z x| ≤ 1
  b : ℝ
  safe : legal b

namespace Arm

def idle : Arm X where
  Z := fun _ => 0
  bound := fun _ => by norm_num
  b := 0
  safe := by norm_num [legal]

def diff (Z : X → ℝ) (y : X × X) := Z y.1 - Z y.2

def play (a : Arm X) (y : X × X) := a.b * diff a.Z y

def learn {k : ℕ} {Z : X → ℝ} (hz : ∀ x, |Z x| ≤ 1) (x : Fin k → X × X) : Arm X :=
  ⟨Z,hz,fitted (diff Z) x,fitted_legal _ x⟩

theorem diff_bound {Z : X → ℝ} (hz : ∀ x, |Z x| ≤ 1) (y : X × X) :
    |diff Z y| ≤ 2 :=
  (abs_sub _ _).trans (by linarith only [hz y.1,hz y.2])

theorem play_bound (a : Arm X) (y : X × X) : |a.play y| ≤ 1 :=
  legal_product a.safe (diff_bound a.bound y)

variable [Fintype X] {p q : X → ℝ}

theorem fair (hp : Law p) (a : Arm X) : accept (outer p p) a.play = 0 := by
  unfold play diff
  rw [avg_scale,pair_mean hp hp]
  simp [signal]

def loss (p q : X → ℝ) (t : ℝ) (a : Arm X) :=
  max (t - credit (outer p q) a.play) 0

omit [Fintype X] in
theorem loss_nn (p q : X → ℝ) (t : ℝ) (a : Arm X) : 0 ≤ loss p q t a :=
  le_max_right _ _

omit [Fintype X] in
theorem loss_price (p q : X → ℝ) (t : ℝ) (a : Arm X) :
    t ≤ credit (outer p q) a.play + loss p q t a := by
  unfold loss
  linarith only [le_max_left (t-credit (outer p q) a.play) 0]

def miss (p q : X → ℝ) (t : ℝ) (Z : X → ℝ) :=
  max (t - oracle (accept (outer p q) (diff Z)) (raw (outer p q) (diff Z))) 0

omit [Fintype X] in
theorem miss_nn (p q : X → ℝ) (t : ℝ) (Z : X → ℝ) : 0 ≤ miss p q t Z :=
  le_max_right _ _

theorem after_fit (hp : Law p) (hq : Law q) {k : ℕ} (hk : 0 < k)
    {Z : X → ℝ} (hz : ∀ x, |Z x| ≤ 1) (t : ℝ) :
    accept (tensor (outer p q) k) (fun x => loss p q t (learn hz x)) ≤
      miss p q t Z + 9 / k := by
  have hw := Decision.law_outer hp hq
  let f := diff Z
  let w := outer p q
  have h (x : Fin k → X × X) :
      loss p q t (learn hz x) ≤ miss p q t Z + regret w f (fitted f x) := by
    have hr := regret_nonneg hw f (fitted_legal f x)
    unfold loss play learn
    simp only [gain_credit]
    apply max_le
    · have hu : t-oracle (accept w f) (raw w f) ≤ miss p q t Z := le_max_left _ _
      change t - gain (accept w f) (raw w f) (fitted f x) ≤ _
      unfold regret
      linarith only [hu]
    · exact add_nonneg (miss_nn ..) hr
  have hu := Decision.accept_mono (tensor_law hw k) h
  rw [avg_add, Decision.accept_const (tensor_law hw k)] at hu
  exact hu.trans (add_le_add le_rfl (pilot_regret hw (diff_bound hz) hk))

end Arm

variable {I : Type} [Fintype I] {n : ℕ} [Fintype X]

def playAll (π : I → ℝ) (z : Rule (X × X) (I → Arm X) n) :
    Rule (X × X) (X × X → ℝ) n :=
  fun j x => panel π (fun i => (z j x i).play)

omit [Fintype I] [Fintype X] in
theorem play_pred (π : I → ℝ) {z : Rule (X × X) (I → Arm X) n} (hz : Predictable z) :
    Predictable (playAll π z) := by
  intro i x y he
  unfold playAll
  rw [hz i x y he]

omit [Fintype X] in
theorem play_safe {π : I → ℝ} (hπ : Law π) (z : Rule (X × X) (I → Arm X) n) :
    ∀ i x y, |playAll π z i x y| ≤ 1 :=
  fun i x y => panel_range hπ (fun j t => (z i x j).play_bound t) y

theorem panel_sound {π : I → ℝ} (hπ : Law π) {p : X → ℝ} (hp : Law p)
    {z : Rule (X × X) (I → Arm X) n} (hz : Predictable z) :
    accept (tensor (outer p p) n) (confirm (playAll π z)) ≤ 1/16 := by
  refine sound (Decision.law_outer hp hp) (play_pred π hz) (play_safe hπ z) ?_
  intro i x
  exact panel_fair hπ hp (fun j => (z i x j).Z) (fun j => (z i x j).b)

end Joint.Stage
#print axioms Joint.Stage.panel_sound
#print axioms Joint.Stage.Arm.after_fit
