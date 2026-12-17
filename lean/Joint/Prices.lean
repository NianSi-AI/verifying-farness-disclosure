module

public import Joint.Design

@[expose] public section

/-!
# A usable target for each trained score
-/
noncomputable section
namespace Joint.Stage
open Online Online.Training

variable {n s K k l : ℕ} {ε : ℝ} {p q : Fin n → ℝ}

def rate (Q : ℝ) := Q / 10^11

theorem regular_arith {Q M J D V W x u : ℝ}
    (hx : 0 < x) (hu : 0 < u) (he : 0 < ε)
    (hQ : 0 ≤ Q) (hcap : Q ≤ ε^2) (hq : Q*n ≤ ε^4*x)
    (hJ : ε^2/16 ≤ J) (hm : J ≤ M) (hk : x ≤ 8*u)
    (hv : V ≤ 12*J/u) (hd : D ≤ n/u) (hw : W ≤ 4*D+M) :
    0 < M ∧ 4*rate Q ≤ M ∧ 4000*rate Q*W ≤ M^2 ∧ u*rate Q*V ≤ M^2 := by
  have hp := (show 0 < ε^2/16 by positivity).trans_le (hJ.trans hm)
  have h1 : Q ≤ 16*M := by linarith only [hcap,hJ,hm]
  have h2 : ε^4 ≤ (16*M)^2 := by
    rw [show (4 : ℕ) = 2*2 by rfl,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (by linarith only [hJ,hm]) 2
  have hb : Q*D ≤ 8*(16*M)^2 := by
    refine (mul_le_mul_of_nonneg_left hd hQ).trans ?_
    rw [←mul_div_assoc,div_le_iff₀ hu]
    linarith only [hq, mul_le_mul h2 hk hx.le (sq_nonneg _)]
  have hv' : V*u ≤ 12*M := by linarith only [(le_div_iff₀ hu).mp hv,hm]
  unfold rate
  refine ⟨hp,by linarith only [h1,hp],?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hw hQ,hb,
      mul_le_mul_of_nonneg_right h1 hp.le,sq_nonneg M]
  · linarith only [mul_le_mul_of_nonneg_left hv' hQ,
      mul_le_mul_of_nonneg_right h1 hp.le,sq_nonneg M]

theorem regular_cert (hp : Law p) (hq : Law q) (hn : 0 < (n:ℝ)) (he : 0 < ε)
    (hk : 0 < k) (hx : 0 < (K:ℝ)) (hkx : (K:ℝ) ≤ 8*k)
    (hJ : ε^2/16 ≤ energy p q k) (ν : Design s) :
    Cert p q (row p q k) (@learn (Fin n) k) k (rate (ν.price n ε K)) := by
  obtain ⟨hz,hu,hr,_⟩ := ν.price_bounds hn ε hx
  have hd : scale (Fintype.card (Fin n)) k ≤ n/(k:ℝ) := by
    rw [Fintype.card_fin]; exact min_le_right _ _
  obtain ⟨h₁,h₂,h₃,h₄⟩ := regular_arith hx
    (by exact_mod_cast hk : 0 < (k:ℝ)) he hz hu hr hJ (train_signal hp hq hk)
    hkx (train_variance hp hq hk) hd (train_noise hp hq hk)
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem sparse_arith {x u m M D B Q : ℝ}
    (hx : 0 < x) (hu : 0 < u) (hn : 0 < (n:ℝ)) (he : 0 < ε) (he' : ε ≤ 1/4)
    (hm : 0 ≤ m) (hmn : m ≤ n) (hk : x ≤ 8*u)
    (hQ : 0 ≤ Q) (hq : Q*n ≤ ε^4*x) (hd : Q*((n:ℝ)^2*D) ≤ ε^4*x^2)
    (ha : u*ε^2 ≤ 24*m*M) (hb : m^2*B ≤ 64*((n:ℝ)^2*D)) :
    0 < M ∧ 4*rate Q ≤ M ∧ 4000*rate Q*B ≤ M^2 := by
  have hpos : 0 < m*M := by linarith only [ha,mul_pos hu (sq_pos_of_pos he)]
  have hm' : 0 < m := lt_of_le_of_ne hm (by
    rintro h
    rw [← h, zero_mul] at hpos
    exact (lt_irrefl _ hpos))
  have hp : 0 < M := pos_of_mul_pos_right hpos hm
  have h1 : ε^2*x ≤ 192*m*M := by
    linarith only [mul_le_mul_of_nonneg_left hk (sq_nonneg ε),ha]
  have h2 : ε^4 ≤ ε^2 := by
    rw [show (4:ℕ) = 2+2 by rfl,pow_add]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith only [he,he'])
  unfold rate
  refine ⟨hp,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hn
    linarith only [hq,mul_le_mul_of_nonneg_right h2 hx.le,h1,
      mul_le_mul_of_nonneg_right hmn hp.le,mul_pos hn hp]
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm')
    have hh := pow_le_pow_left₀ (show 0 ≤ ε^2*x by positivity) h1 2
    linarith only [hh, hd,mul_le_mul_of_nonneg_left hb hQ,
      mul_nonneg (sq_nonneg m) (sq_nonneg M)]

theorem sparse_cert (hp : Law p) (hq : Law q) (hn : 0 < (n:ℝ)) (he : 0 < ε)
    (he' : ε ≤ 1/4) (hx : 0 < (K:ℝ)) (hu : 0 < (k:ℝ)+l)
    (hkl : (k:ℝ) ≤ l) (hu' : (k:ℝ)+l ≤ 3*k)
    (hkx : (K:ℝ) ≤ 8*((k:ℝ)+l))
    (hd : ε ≤ Model.dist p q) (hJ : energy p q (k+l) < ε^2/12) (ν : Design s)
    (hc : ((smallSet p q (k+l)).card:ℝ)^2 * nuisance p q ((k:ℝ)+l) ≤
        64 * ((n:ℝ)^2 * ν.denom n K)) :
    Cert p q (row p q (k+l)) (filtered k l) (k+l) (rate (ν.price n ε K)) := by
  obtain ⟨hz,_,hr,hD⟩ := ν.price_bounds hn ε hx
  have hsm := light_difference hp hq (by simpa only [Nat.cast_add] using hu) he hd hJ
  have ha := light_alignment hp hq (show k+l = k+l by rfl)
    (by exact_mod_cast hu') he hsm
  rw [Nat.cast_add] at ha
  have hmn : ((smallSet p q (k+l)).card:ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_univ (smallSet p q (k+l))).trans_eq (Fintype.card_fin _)
  obtain ⟨hm,hfit,hw⟩ := sparse_arith hx hu hn he he' (by positivity) hmn hkx hz hr hD ha hc
  have hgap : meanGap p q (row p q (k+l)) (filtered k l) = alignment p q k l :=
    filtered_signal hp hq k l
  have hn' : 0 ≤ rate (ν.price n ε K) := by unfold rate; positivity
  have hb := var_window hp hq rfl hkl
  have hnoise := noise_window hp hq rfl hkl
  constructor
  · rwa [hgap]
  · rwa [hgap]
  · rw [hgap]
    exact (mul_le_mul_of_nonneg_left hnoise (by positivity)).trans hw
  · rw [Nat.cast_add,hgap]
    have hz' := mul_le_mul_of_nonneg_left hb hn'
    linarith only [hz',hw,sq_nonneg (alignment p q k l)]

def plain {X : Type} (k : ℕ) : Draws X (k+k) → X → ℝ := @learn X (k+k)

def choice {X : Type} (k : ℕ) (b : Bool) : Draws X (k+k) → X → ℝ :=
  if b then plain k else filtered k k

theorem choice_bound {X : Type} (b : Bool) (x : Draws X (k+k)) (i : X) :
    |choice k b x i| ≤ 1 := by
  cases b
  · simp only [choice,Bool.false_eq_true,ite_false,filtered,abs_mul]
    refine le_trans (mul_le_of_le_one_left (abs_nonneg _) (last_bound _ _)) ?_
    rw [abs_of_nonneg (absent_nonneg _ _)]
    exact sub_le_self _ (sq_nonneg _)
  · simp only [choice,ite_true,plain,learn,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k+k))]
    exact div_le_one_of_le₀ (total_bound _ _) (Nat.cast_nonneg _)

theorem one_choice (hp : Law p) (hq : Law q) (hn : 0 < (n:ℝ)) (he : 0 < ε)
    (he' : ε ≤ 1/4) (hd : ε ≤ Model.dist p q) (hk : 0 < k)
    (hx : 0 < (K:ℝ)) (hkx : K ≤ 8*(k+k))
    (ν : Design s)
    (hc : ((smallSet p q (k+k)).card:ℝ)^2 * nuisance p q (↑(k+k)) ≤
        64 * ((n:ℝ)^2 * ν.denom n K)) :
    ∃ b : Bool, Cert p q (row p q (k+k)) (choice k b) (k+k) (rate (ν.price n ε K)) := by
  have hh : (K:ℝ) ≤ 8*(↑(k+k):ℝ) := by exact_mod_cast hkx
  by_cases hu : ε^2/16 ≤ energy p q (k+k)
  · exact ⟨true,regular_cert hp hq hn he (by omega) hx hh hu ν⟩
  · have ht : energy p q (k+k) < ε^2/12 := by linarith only [hu,sq_nonneg ε]
    rw [Nat.cast_add] at hh hc
    exact ⟨false,sparse_cert hp hq hn he he' hx (by positivity) le_rfl
      (by linarith only [Nat.cast_nonneg (α := ℝ) k]) hh hd ht ν hc⟩

end Joint.Stage
#print axioms Joint.Stage.one_choice
