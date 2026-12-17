module

public import Joint.Model
public import Joint.Tensor

@[expose] public section

/-!
# From a random collection of pairs to fixed probability vectors

The mass of a collection is random and is at least one pointwise. We
keep the original product prior. A deterministic loss on a bad draw is
paid for by an additive mask mass whose expectation is at most 1/50.
-/
noncomputable section
namespace Joint
open Model

variable {C : Type} [Fintype C] {N : ℕ} {ε : ℝ}

theorem Law.sum_one {p : C → ℝ} (hp : Law p) : ∑ i, p i = 1 :=
  (hasSum_fintype _).unique hp.2

/-- First moment of an additive statistic under a product prior. -/
theorem iid_sum {p : C → ℝ} (hp : Law p) (g : C → ℝ) (N : ℕ) :
    (∑ θ, tensor p N θ * ∑ i, g (θ i)) = N * ∑ j, p j * g j := by
  have he (i : Fin N) :
      (∑ θ, tensor p N θ * g (θ i)) = ∑ j, p j * g j := by
    let d (k : Fin N) (j : C) := p j * (if i = k then g j else 1)
    have hd : (∏ k, ∑ j, d k j) = ∑ j, p j * g j := by
      have hn (k : Fin N) : (∑ j, d k j) = if i = k then (∑ j, p j * g j) else 1 := by
        by_cases h : i = k
        · simp only [d, ite_eq_left h]
        · simp only [d, ite_eq_right h, mul_one, hp.sum_one]
      simp_rw [hn]
      simp
    rw [Fintype.prod_sum d] at hd
    simpa only [d,Finset.prod_mul_distrib,Fintype.prod_ite_eq,tensor] using hd
  conv_lhs => enter [2, θ]; rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- A finite prior on pair types. Either every tilt suffices, or a
double-strength signal may be lost to the indicated masks. -/
structure Prior (C : Type) [Fintype C] (N : ℕ) (ε : ℝ) where
  w : C → ℝ
  u : C → ℝ
  b : C → ℝ
  pen : C → ℝ
  hN : 0 < (N : ℝ)
  he : 0 < ε
  hw : Law w
  hu : ∀ j, 1/(N:ℝ) ≤ u j
  hb : ∀ j, |b j| < 1
  hp : ∀ j, 0 ≤ pen j
  expense : (N:ℝ) * (∑ j, w j * pen j) ≤ 1/50
  signal : (∀ j, ε ≤ |b j|) ∨
    ∀ j, 2*ε*u j ≤ u j*|b j| + 2*ε*pen j

namespace Prior
variable (P : Prior C N ε)

def total (θ : Fin N → C) := ∑ i, P.u (θ i)
def loss (θ : Fin N → C) := ∑ i, P.pen (θ i)

theorem u_pos (j : C) : 0 < P.u j := (one_div_pos.mpr P.hN).trans_le (P.hu j)

theorem one_le (θ : Fin N → C) : 1 ≤ P.total θ := by
  have h := P.hN
  calc
    1 = ∑ _i : Fin N, (1/(N:ℝ)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    _ ≤ _ := Finset.sum_le_sum (fun i _ => P.hu (θ i))

theorem total_pos (θ : Fin N → C) : 0 < P.total θ := zero_lt_one.trans_le (P.one_le θ)

theorem loss_nonneg (θ : Fin N → C) : 0 ≤ P.loss θ :=
  Finset.sum_nonneg (fun i _ => P.hp (θ i))

theorem mean_loss : (∑ θ, tensor P.w N θ * P.loss θ) ≤ 1/50 :=
  (iid_sum P.hw P.pen N).le.trans P.expense

/-- The sign convention agrees with the two coordinates of the Poisson kernel. -/
def prob (θ : Fin N → C) (v : C → ℝ) (x : Letter N) :=
  P.u (θ x.1) * (if x.2 then 1+v (θ x.1) else 1-v (θ x.1)) / 2 / P.total θ

theorem prob_law (θ : Fin N → C) {v : C → ℝ} (hv : ∀ j, |v j| < 1) :
    Law (P.prob θ v) := by
  have ht := P.total_pos θ
  refine ⟨fun x => ?_, ?_⟩
  · have hu := P.u_pos (θ x.1)
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (hv (θ x.1))
    have hv' : 0 ≤ (if x.2 then 1+v (θ x.1) else 1-v (θ x.1)) := by split <;> linarith
    unfold prob
    positivity
  · convert hasSum_fintype (P.prob θ v) using 1
    rw [Fintype.sum_prod_type]
    have he (i : Fin N) : (∑ k : Bool, P.prob θ v (i,k)) = P.u (θ i) * (P.total θ)⁻¹ := by
      rw [Fintype.sum_bool]
      simp only [prob, ite_true, Bool.false_eq_true, ite_false]
      ring
    simp_rw [he]
    rw [← Finset.sum_mul]
    exact (mul_inv_cancel₀ ht.ne').symm

abbrev alt (θ : Fin N → C) := P.prob θ P.b
abbrev nullProb (θ : Fin N → C) := P.prob θ (fun _ => 0)

theorem alt_law (θ : Fin N → C) : Law (P.alt θ) := P.prob_law θ P.hb

theorem null_law (θ : Fin N → C) : Law (P.nullProb θ) :=
  P.prob_law θ (by intro; norm_num)

theorem symmetric (θ : Fin N → C) (x : Letter N) :
    P.nullProb θ (Model.flip x) = P.nullProb θ x := by simp [nullProb,prob,Model.flip]

theorem distance (θ : Fin N → C) :
    Model.dist (P.alt θ) (fun x => P.alt θ (Model.flip x)) =
    (∑ i, P.u (θ i) * |P.b (θ i)|) / P.total θ := by
  have ht := P.total_pos θ
  have he (i : Fin N) :
      (∑ k : Bool, |P.alt θ (i,k) - P.alt θ (Model.flip (i,k))|) =
        P.u (θ i) * |P.b (θ i)| * (2 / P.total θ) := by
    rw [Fintype.sum_bool]
    have hd : P.alt θ (i,true) - P.alt θ (i,false) = P.u (θ i)*P.b (θ i)/P.total θ := by
      simp only [alt,prob,ite_true,Bool.false_eq_true,ite_false]
      ring
    change |P.alt θ (i,true) - P.alt θ (i,false)| + |P.alt θ (i,false) - P.alt θ (i,true)| = _
    rw [abs_sub_comm (P.alt θ (i,false)),hd,abs_div,abs_mul,
      abs_of_pos (P.u_pos _),abs_of_pos ht]
    ring
  rw [Model.dist,Fintype.sum_prod_type]
  simp_rw [he]
  rw [← Finset.sum_mul]
  ring

/-- No conditioning of the type prior on a successful draw is needed. -/
theorem separation (θ : Fin N → C) :
    ε ≤ Model.dist (P.alt θ) (fun i => P.alt θ (Model.flip i)) ∨ 1 ≤ 2*P.loss θ := by
  rw [P.distance,le_div_iff₀ (P.total_pos θ)]
  rcases P.signal with h|h
  · left
    rw [total, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_left (h (θ i)) (P.u_pos _).le
  · have hsum := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin N) _ => h (θ i)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hsum
    change 2*ε*P.total θ ≤ _ + 2*ε*P.loss θ at hsum
    by_cases hbig : 1 ≤ 2*P.loss θ
    · exact Or.inr hbig
    left
    have hk : 2*P.loss θ ≤ P.total θ := (not_le.mp hbig).le.trans (P.one_le θ)
    linarith only [hsum,mul_le_mul_of_nonneg_left hk P.he.le]

end Prior
end Joint
#print axioms Joint.Prior.separation
#print axioms Joint.Prior.mean_loss
