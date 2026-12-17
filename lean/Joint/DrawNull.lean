module

public import Joint.DrawSubtype

@[expose] public section

/-!
# The sparse equality prior

The pre-sampled mark is a binary subtype together with the entire
selector table. Light rows use the corresponding authentic policy.
Masks ignore this mark and draw the same fair trial at every time.
-/

noncomputable section
namespace Joint.Stage.Draw
open Online Rows Decision
open scoped Classical
variable {T N s : ℕ} {J : Type} {D : Line T} {b c ε : ℝ}
  {y β : J → ℝ} {ρ : Fin T → J → ℝ}

/-- One independently marked row type. -/
abbrev NullKind (J : Type) (T : ℕ) := Kind J (Bool × (Fin T → Option J))

def nullPolicy (D : Line T) (c b : ℝ) (y : J → ℝ) (z : NullKind J T) : Kernel Entry T :=
  match z.1 with
  | none => D.policyAt c b y z.2.1 z.2.2
  | some j => repeated T (fair (chance (y j)))

theorem null_auth (hN : 1000 ≤ N) (hs : D.Small (1/((N:ℝ)+1)) b)
    (hy : ∀ j, 0 ≤ y j) (z : NullKind J T) :
    D.Authentic (fair (chance (assign y (lightNull N b) z)))
      (nullPolicy D (1/((N:ℝ)+1)) b y z) := by
  rcases z with ⟨_|j,k⟩
  · simp only [assign,nullPolicy,lightNull_rate hN hs.bound]
    exact hs.policy_auth hy k.1 k.2
  · exact ⟨repeated_valid
      (fair_law (chance_bounds (hy j)).1 (chance_bounds (hy j)).2.le) T,fun _ _ _ => rfl⟩

variable [Fintype J]

def marked (D : Line T) (b : ℝ) (ρ : Fin T → J → ℝ) :=
  outer (Line.subtype b) (D.lottery b ρ)

theorem marked_law (hs : D.Small c b) (hr : D.Routing ρ) : Law (marked D b ρ) :=
  law_outer hs.subtype_law (hs.lottery_law hr)

/-- Marginalizing the extra mask marks leaves exactly the row mixture
of the comparison theorem. The light population is unconditioned. -/
theorem null_mixture (hs : D.Small c b) (hr : D.Routing ρ) (y β : J → ℝ) :
    mixture (outer (maskLaw β) (marked D b ρ)) (fun z => product (nullPolicy D c b y z)) =
      Line.blend y β (D.simulated c b y ρ) := by
  have hf (j : J) (k : Bool × (Fin T → Option J)) :
      product (nullPolicy D c b y (some j,k)) = Line.maskPath T (y j) := rfl
  rw [kind_blend (marked_law hs hr) (f := fun z => product (nullPolicy D c b y z)) hf]
  apply congrArg (Line.blend y β)
  funext x
  rw [mixture,marked,avg_prod]
  rfl

theorem rejected_bound (hN : 0 < N) (hs : D.Small c b) (ha : D.Allowed c y β ρ)
    (hpay : (N:ℝ) * (∑ j, β j*y j) ≤ 1/100) :
    prob (tensor (outer (maskLaw β) (marked D b ρ)) N)
      (fun θ => costly y θ ∨ fewBits θ) ≤ 1/50 + 4/(N:ℝ) := by
  have hm := mask_law ha.nonneg ha.mass
  have hp := marked_law hs ha.routing
  exact (union_cost (tensor_law (law_outer hm hp) N) (costly y) fewBits).trans
    (add_le_add (costly_bound hp (fun j => (ha.odds j).le) ha.nonneg ha.mass hpay)
      (few_bits_bound hN hs hm (hs.lottery_law ha.routing)))

variable {G : Grid N T → ℝ}

theorem Handles.sparse_sound (hG : Handles D s ε G)
    (hN : 1000 ≤ N) (hs : D.Small (1/((N:ℝ)+1)) b)
    (ha : D.Allowed (1/((N:ℝ)+1)) y β ρ)
    (hy : ∀ j, 1/(N:ℝ) ≤ y j)
    (hpay : (N:ℝ) * (∑ j, β j*y j) ≤ 1/100)
    (hlev : ∃ A : Finset ℝ, A.card < s ∧ ∀ j, 0 < β j → y j ∈ A) :
    accept (tensor (Line.blend y β (D.simulated (1/((N:ℝ)+1)) b y ρ)) N) G ≤
      7/20 + (1/50 + 4/(N:ℝ)) := by
  have hm := mask_law ha.nonneg ha.mass
  have hp := marked_law hs ha.routing
  have hy₀ (j) := (ha.odds j).le
  have hpol (z : NullKind J T) := null_auth hN hs hy₀ z
  have hn : 0 < N := by omega
  rw [← null_mixture hs ha.routing]
  refine upper_average (law_outer hm hp) (fun z => (hpol z).1.law)
    hG.bounded (rejected_bound hn hs ha hpay) ?_
  intro θ hθ he
  obtain ⟨hc,hk⟩ := not_or.mp he
  obtain ⟨h₁,h₂⟩ := boosted_range hN hs.bound
  have hr : 0 ≤ boosted N b := le_trans (by positivity) h₁
  have hcap : (N:ℝ) * boosted N b ≤ 3/2 := h₂.trans (by norm_num)
  have hl (k : Bool × (Fin T → Option J)) :
      lightNull N b k = 0 ∨ lightNull N b k = boosted N b := by
    unfold lightNull
    split <;> simp
  have hgood := assignment_good hy₀ ha.nonneg hlev hr hcap hl hθ hc
    (bit_total hN hs.bound hy hk)
  exact hG.sound _ hgood _ (fun i => hpol (θ i))

end Joint.Stage.Draw

#print axioms Joint.Stage.Draw.null_auth
#print axioms Joint.Stage.Draw.null_mixture
#print axioms Joint.Stage.Draw.rejected_bound
#print axioms Joint.Stage.Draw.Handles.sparse_sound
