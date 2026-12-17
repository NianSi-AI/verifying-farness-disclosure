module

public import Joint.Fixed
public import Joint.CountBound

@[expose] public section

/-!
# Identifying the latent priors and the simulated histories

In the sparse case the four labels are heavy, middle, positive light,
negative light. In the dense case only the two light signs are used.
-/
noncomputable section
namespace Joint
open Model Estimate
open scoped Classical

variable {N h m t : ℕ} {ε n : ℝ}

namespace Sparse

def four {α : Type} (H M P L : α) : Bool × Bool → α
  | (true, true) => H
  | (true, false) => M
  | (false, true) => P
  | (false, false) => L

theorem four_law {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : a+b+c=1) :
    Law (four a b (c/2) (c/2)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i,j⟩
    cases i <;> cases j <;> simp only [four] <;> positivity
  · convert hasSum_fintype (four a b (c/2) (c/2)) using 1
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, four]
    linarith only [ht]

variable {a y z d q : ℝ} (P : Sparse a y z N d q (2*ε))
    (he : 0 < ε)

def prior : Prior (Bool × Bool) N ε where
  w := four P.pop.H P.pop.M (P.pop.L/2) (P.pop.L/2)
  u := four (1/d) (1/q) (1/N) (1/N)
  b := four 0 0 (2*ε) (-(2*ε))
  pen := four (1/d) (1/q) 0 0
  hN := P.hN
  he := he
  hw := four_law P.pop.hH.le P.pop.hM P.pop.hL P.pop.total
  hu := by
    rintro ⟨i,j⟩
    cases i <;> cases j <;> simp only [four,le_refl]
    · exact one_div_le_one_div_of_le P.hq P.hqN
    · exact one_div_le_one_div_of_le P.hd P.hdN
  hb := by
    rintro ⟨i,j⟩
    cases i <;> cases j <;> simp only [four,abs_neg,P.hb,abs_zero,zero_lt_one]
  hp := by
    rintro ⟨i,j⟩
    have hd := P.hd
    have hq := P.hq
    cases i <;> cases j <;> simp only [four] <;> positivity
  expense := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,four,mul_zero,add_zero]
    have hd := P.hd
    have hn := P.hN
    have hq := P.hq
    change (N:ℝ) * (d/(100*N)*(1/d)+q/(100*N)*(1/q)) ≤ 1/50
    apply le_of_eq
    field_simp
    ring
  signal := by
    right
    rintro ⟨i,j⟩
    cases i <;> cases j <;> simp [four,abs_of_pos he,mul_comm]

theorem prior_real : (P.prior he).realCell a y z = P.pop.genuine := by
  funext c
  rw [Prior.realCell,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,prior,four]
  change P.pop.H * (P.pop.hu c.1 * (P.pop.hs c.2.1 * P.pop.hv c.2.2)) +
      P.pop.M * (P.pop.mu c.1 * (P.pop.ms c.2.1 * P.pop.mv c.2.2)) +
      (P.pop.L/2 * (P.pop.A.pos c.1 * (P.pop.B.pos c.2.1 * P.pop.D.pos c.2.2)) +
        P.pop.L/2 * (P.pop.A.neg c.1 * (P.pop.B.neg c.2.1 * P.pop.D.neg c.2.2))) = _
  simp only [Masks.genuine,Signal.genuine,Signal.mix,avg,Signal.join,outer]
  ring

theorem prior_sim :
    ∃ W : Reporter (Bool × Bool), (∀ j c, Law (W j c)) ∧
      (P.prior he).simCell a z W = P.pop.model.fake := by
  obtain ⟨fH,fL,hH,hL,h⟩ := P.pop.valid.implementable
  refine ⟨four fH (fun _ => P.pop.ms) fL fL,?_,?_⟩
  · rintro ⟨i,j⟩ u
    cases i <;> cases j
    · exact hL u
    · exact hL u
    · exact P.pop.pms
    · exact hH u
  · funext ⟨u,s,v⟩
    rw [Prior.simCell,Fintype.sum_prod_type,h]
    simp only [Fintype.sum_bool,prior,four]
    change P.pop.H * (P.pop.hu u * (fH u s * P.pop.hv v)) +
        P.pop.M * (P.pop.mu u * (P.pop.ms s * P.pop.mv v)) +
        (P.pop.L/2 * (P.pop.A.fair u * (fL u s * P.pop.D.fair v)) +
         P.pop.L/2 * (P.pop.A.fair u * (fL u s * P.pop.D.fair v))) = _
    simp only [Masks.model]
    ring

theorem prior_mass : ∃ s : Finset ℝ, s.card ≤ 3 ∧ ∀ j, (P.prior he).u j ∈ s := by
  refine ⟨{1/d,1/q,1/(N:ℝ)},?_,?_⟩
  · have h₁ := Finset.card_insert_le (1/d) ({1/q,1/(N:ℝ)} : Finset ℝ)
    have h₂ := Finset.card_insert_le (1/q) ({1/(N:ℝ)} : Finset ℝ)
    rw [Finset.card_singleton] at h₂
    omega
  · rintro ⟨i,j⟩
    cases i <;> cases j <;> simp [prior,four]

end Sparse

namespace Budget.Hyp
variable (H : Hyp n N h m t ε)

def uniform : Prior Bool N ε where
  w := fun _ => 1/2
  u := fun _ => 1/N
  b := fun s => if s then ε else -ε
  pen := fun _ => 0
  hN := H.N_pos
  he := H.he
  hw := by
    refine ⟨fun _ => by norm_num,?_⟩
    convert hasSum_fintype (fun _ : Bool => (1:ℝ)/2) using 1
    rw [Fintype.sum_bool]
    norm_num
  hu := fun _ => le_rfl
  hb := by intro j; cases j <;> simp [H.small_tilt]
  hp := fun _ => le_rfl
  expense := by simp
  signal := by left; intro j; cases j <;> simp [abs_of_pos H.he]

theorem uniform_real : H.uniform.realCell (a h) (y m) (z t) =
    H.archive.genuine H.training H.blind := by
  funext c
  rw [Prior.realCell,Fintype.sum_bool]
  change 1/2 * (H.archive.pos c.1 * (H.training.pos c.2.1 * H.blind.pos c.2.2)) +
    1/2 * (H.archive.neg c.1 * (H.training.neg c.2.1 * H.blind.neg c.2.2)) = _
  simp only [Signal.genuine,Signal.mix,avg,Signal.join,outer]
  ring

theorem uniform_sim :
    ∃ W : Reporter Bool, (∀ j c, Law (W j c)) ∧
      H.uniform.simCell (a h) (z t) W = H.archive.plainFake H.training H.blind := by
  refine ⟨fun _ => H.archive.report H.training, fun _ => H.archive.report_law H.training,?_⟩
  funext c
  rw [Prior.simCell,Fintype.sum_bool]
  change 1/2 * (H.archive.fair c.1 * (H.archive.report H.training c.1 c.2.1 * H.blind.fair c.2.2)) +
    1/2 * (H.archive.fair c.1 * (H.archive.report H.training c.1 c.2.1 * H.blind.fair c.2.2)) = _
  simp only [Signal.plainFake,outer]
  ring

end Budget.Hyp
end Joint
#print axioms Joint.Sparse.prior_real
#print axioms Joint.Sparse.prior_sim
#print axioms Joint.Budget.Hyp.uniform_sim
