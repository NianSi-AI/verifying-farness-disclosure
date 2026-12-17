module

public import Joint.DrawMask
public import Joint.DrawGenuine

@[expose] public section

/-!
# The inflated subtype and the lower mass certificate

The extra subtype bit is sampled independently even for masks. A true
bit certifies odds at least 1/N, both on the positive light subtype
and on every mask. The bits therefore give a simple iid lower bound on
total odds without conditioning on any mask event.
-/

noncomputable section
namespace Joint.Stage.Draw
open Online Rows Decision
open scoped Classical
variable {J K : Type} {T N : ℕ} {b c : ℝ} {y β : J → ℝ} {D : Line T} {ρ : Fin T → J → ℝ}

def boosted (N : ℕ) (b : ℝ) : ℝ := (1+b^2)/((N:ℝ)-b^2)

theorem boosted_rate (hN : 1000 ≤ N) (hb : b^2 ≤ 1/4) :
    chance (boosted N b) = inflated (1/((N:ℝ)+1)) b := by
  have hn : (1000:ℝ) ≤ N := by exact_mod_cast hN
  have hd : 0 < (N:ℝ)-b^2 := by linarith only [hn,hb]
  have hp : 0 < 1+boosted N b := by unfold boosted; positivity
  rw [chance,div_eq_iff hp.ne']
  unfold inflated boosted
  field_simp
  ring

theorem boosted_range (hN : 1000 ≤ N) (hb : b^2 ≤ 1/4) :
    1/(N:ℝ) ≤ boosted N b ∧ (N:ℝ)*boosted N b ≤ 13/10 := by
  have hn : (1000:ℝ) ≤ N := by exact_mod_cast hN
  have h₀ : 0 < (N:ℝ) := by linarith only [hn]
  have hd : 0 < (N:ℝ)-b^2 := by linarith only [hn,hb]
  unfold boosted
  constructor
  · rw [div_le_div_iff₀ h₀ hd]
    nlinarith only [sq_nonneg b,mul_nonneg (sq_nonneg b) h₀.le]
  · rw [← mul_div_assoc,div_le_iff₀ hd]
    linarith only [hn,hb,mul_le_mul_of_nonneg_left hb h₀.le]

def lightNull (N : ℕ) (b : ℝ) (z : Bool × K) := if z.1 then boosted N b else 0

theorem lightNull_rate (hN : 1000 ≤ N) (hb : b^2 ≤ 1/4) (z : Bool × K) :
    fair (chance (lightNull N b z)) = Line.reality (1/((N:ℝ)+1)) b z.1 := by
  by_cases h : z.1 = true
  · simp only [lightNull,Line.reality,ite_eq_left h,boosted_rate hN hb]
  · simp only [lightNull,Line.reality,ite_eq_right h,chance,zero_div]

def creditBit (z : Kind J (Bool × K)) : ℝ := if z.2.1 then 1 else 0

def fewBits (θ : Fin N → Kind J (Bool × K)) : Prop :=
  (∑ i, creditBit (θ i)) < (N:ℝ)/2

theorem bit_square (z : Kind J (Bool × K)) : (creditBit z)^2 = creditBit z := by
  unfold creditBit
  split <;> norm_num

theorem bit_total (hN : 1000 ≤ N) (hb : b^2 ≤ 1/4) (hy : ∀ j, 1/(N:ℝ) ≤ y j)
    {θ : Fin N → Kind J (Bool × K)} (h : ¬fewBits θ) :
    1/2 ≤ ∑ i, assign y (lightNull N b) (θ i) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h₁ : 1 ≤ (N:ℝ)*boosted N b := by
    rw [mul_comm]
    exact (div_le_iff₀ hn).mp (boosted_range hN hb).1
  have h₂ (j) : 1 ≤ (N:ℝ)*y j := by
    rw [mul_comm]
    exact (div_le_iff₀ hn).mp (hy j)
  have hbit (z : Kind J (Bool × K)) : creditBit z ≤ (N:ℝ)*assign y (lightNull N b) z := by
    rcases z with ⟨_|j,⟨v,k⟩⟩
    · cases v
      · simp [creditBit,assign,lightNull]
      · exact h₁
    · cases v
      · exact zero_le_one.trans (h₂ j)
      · exact h₂ j
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hbit (θ i)
  rw [← Finset.mul_sum] at hsum
  have hlo : (N:ℝ)/2 ≤ ∑ i, creditBit (θ i) := le_of_not_gt h
  apply le_of_mul_le_mul_left _ hn
  linarith only [hsum,hlo]

variable [Fintype J] [Fintype K] {p : K → ℝ}

theorem bit_mean (hβ : Law (maskLaw β)) (hp : Law p) (b : ℝ) :
    accept (outer (maskLaw β) (outer (Line.subtype b) p)) creditBit = 1-missing b := by
  rw [avg_prod]
  change accept (maskLaw β) (fun _ =>
    accept (outer (Line.subtype b) p) (fun z => if z.1 then 1 else 0)) = _
  rw [accept_const hβ,avg_prod]
  change accept (Line.subtype b) (fun v => accept p (fun _ => if v then 1 else 0)) = _
  simp only [accept_const hp]
  simp [accept,tsum_fintype,Line.subtype]

theorem few_bits_bound (hN : 0 < N) (hs : D.Small c b)
    (hβ : Law (maskLaw β)) (hp : Law p) :
    prob (tensor (outer (maskLaw β) (outer (Line.subtype b) p)) N) fewBits ≤ 4/(N:ℝ) := by
  apply few_bound (law_outer hβ (law_outer hs.subtype_law hp)) bit_square _ hN
  rw [bit_mean hβ hp]
  linarith only [(missing_range hs.hb' hs.hb.le).2]

end Joint.Stage.Draw

#print axioms Joint.Stage.Draw.boosted_rate
#print axioms Joint.Stage.Draw.boosted_range
#print axioms Joint.Stage.Draw.bit_total
#print axioms Joint.Stage.Draw.few_bits_bound
