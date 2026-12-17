module

public import Joint.DrawGenuine

@[expose] public section

/-!
# The all-late case

The common odds are 1/N on every row. Every realization of the independent
fair signs is separated by exactly epsilon, and the reference kernel is
an authentic strategy under the uniform equality law.
-/

noncomputable section
namespace Joint.Stage.Draw
open Online Rows Decision
open scoped Classical
variable {T N n R M s : ℕ} {ε : ℝ} {D : Line T} {G : Grid N T → ℝ}

theorem uniform_good (hN : 0 < N) (hs : 1 ≤ s) :
    Good s (fun _ : Fin N => 1/(N:ℝ)) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have ht : ∑ _i : Fin N, (1/(N:ℝ)) = 1 := by
    rw [Finset.sum_const,Finset.card_fin,nsmul_eq_mul]
    field_simp
  refine ⟨fun _ => by positivity,?_,?_,{1/(N:ℝ)},by simpa using hs,fun _ _ => ?_⟩
  · rw [ht]; norm_num
  · rw [ht]; norm_num
  · exact Finset.mem_singleton_self _

theorem Handles.dense_power (hG : Handles D s ε G) (hN : 0 < N) (hs : 1 ≤ s)
    (he : 0 < ε) (he' : ε ≤ 1/4) :
    13/20 ≤ accept (tensor (actual T (1/((N:ℝ)+1)) ε) N) G := by
  have hc := unit_rate hN
  have hb (v : Bool) : |signOf ε v| ≤ 1 := by
    rw [sign_abs he.le]; linarith only [he']
  have hr (v : Bool) : Law (tensor (trial (1/((N:ℝ)+1)) (signOf ε v)) T) :=
    tensor_law (trial_law hc.1.le hc.2.le (hb v)) _
  rw [actual_mixture,average_rows coin_law hr]
  have ht := tensor_law coin_law N
  refine (accept_const ht _).symm.le.trans (accept_mono ht ?_)
  intro θ
  have hd : ε * (∑ _ : Fin N, 1/(N:ℝ)) ≤ ∑ i, (1/(N:ℝ))*|signOf ε (θ i)| := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by rw [sign_abs he.le,mul_comm]
  simpa only [unit_chance hN] using
    hG.power _ _ (uniform_good hN hs) (fun i => hb (θ i)) hd

theorem dense_auth (D : Line T) (hN : 0 < N) (he : 0 < ε) (he' : ε ≤ 1/4)
    (hl : ∀ i, D.early i = false) :
    D.Authentic (fair (chance (1/(N:ℝ)))) (D.reference (1/((N:ℝ)+1)) ε) := by
  have hc := unit_rate hN
  have hb : |ε| < 1 := by rw [abs_of_pos he]; linarith only [he']
  rw [unit_chance hN]
  refine ⟨D.reference_valid hc.1.le hc.2.le hb,fun i ht x => ?_⟩
  simp [Line.reference,ht,hl]

theorem dense_gap (hN : 0 < N) (hn : 2*N ≤ n) (hs : 1 ≤ s)
    (he : 0 < ε) (he' : ε ≤ 1/4) (S : Plan R M)
    (D : Line (size R M)) (hD : D.auth = certified S)
    (hl : ∀ i, D.early i = false) (h : Works S s n ε) :
    Gap N (actual (size R M) (1/((N:ℝ)+1)) ε)
      (product (D.reference (1/((N:ℝ)+1)) ε)) := by
  obtain ⟨G,hG⟩ := h.handles hN hn hD
  have ha := dense_auth D hN he he' hl
  have hc := unit_rate hN
  have hb : |ε| < 1 := by rw [abs_of_pos he]; linarith only [he']
  refine ⟨actual_law _ hc.1.le hc.2.le hb,ha.1.law,G,hG.bounded,?_⟩
  have h₁ := hG.dense_power hN hs he he'
  have h₀ : accept (tensor (product (D.reference (1/((N:ℝ)+1)) ε)) N) G ≤ 7/20 :=
    hG.sound _ (uniform_good hN hs) _ (fun _ => ha)
  linarith only [h₁,h₀]

end Joint.Stage.Draw

#print axioms Joint.Stage.Draw.dense_gap
