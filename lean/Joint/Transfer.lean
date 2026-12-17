module

public import Joint.Charge

@[expose] public section

/-!
Archive-conditioned transport. At a fixed archive atom we couple the heavy and
light posterior type probabilities. The actual blind law remains attached to
the donor type, independently of the history drawn from the recipient.
-/
noncomputable section
namespace Joint

/-- Only the light component changes its archive marginal, from l to l'.
The conditional history can depend on the archive. -/
structure Channels (U S V : Type*) where
  a : U → ℝ
  m : U → ℝ
  l : U → ℝ
  l' : U → ℝ
  hs : S → ℝ
  ms : S → ℝ
  ls : U → S → ℝ
  hv : V → ℝ
  mv : V → ℝ
  lv : V → ℝ

namespace Channels
variable {U S V : Type*} (C : Channels U S V)

structure Valid : Prop where
  ha : ∀ i, 0 ≤ C.a i
  hm : ∀ i, 0 ≤ C.m i
  hl : ∀ i, 0 ≤ C.l i
  hl' : ∀ i, 0 ≤ C.l' i
  nullU : HasSum (fun i => C.a i + C.m i + C.l i) 1
  altU : HasSum (fun i => C.a i + C.m i + C.l' i) 1
  hhs : Law C.hs
  hms : Law C.ms
  hls : ∀ i, Law (C.ls i)
  hhv : Law C.hv
  hmv : Law C.mv
  hlv : Law C.lv

def gap (i : U) : ℝ := C.l' i - C.l i
def pool (i : U) : ℝ := C.a i + C.l' i
def rate (i : U) : ℝ := C.gap i / C.pool i

def up (i : U) : ℝ := max (C.a i * C.rate i) 0
def down (i : U) : ℝ := max (-(C.a i * C.rate i)) 0

def hybrid (x : U × S × V) : ℝ :=
  C.a x.1 * outer C.hs C.hv x.2 + C.m x.1 * outer C.ms C.mv x.2 +
    C.l' x.1 * outer (C.ls x.1) C.lv x.2

def fake (x : U × S × V) : ℝ :=
  ((C.a x.1 - C.up x.1) * outer C.hs C.hv x.2 +
    C.up x.1 * outer (C.ls x.1) C.hv x.2) +
    C.m x.1 * outer C.ms C.mv x.2 +
  ((C.l x.1 - C.down x.1) * outer (C.ls x.1) C.lv x.2 +
    C.down x.1 * outer C.hs C.lv x.2)

variable {C}

theorem Valid.transfer (h : C.Valid) (i : U) :
    (0 ≤ C.up i ∧ C.up i ≤ C.a i) ∧
    (0 ≤ C.down i ∧ C.down i ≤ C.l i) ∧
    C.up i - C.down i = C.a i * C.rate i ∧
    C.up i ≤ max (C.gap i) 0 ∧ C.down i ≤ max (-C.gap i) 0 := by
  have ha := h.ha i
  have hl := h.hl i
  have hl' := h.hl' i
  have hw : 0 ≤ C.pool i := add_nonneg ha hl'
  let w := C.a i / C.pool i
  have hw0 : 0 ≤ w := div_nonneg ha hw
  have hw1 : w ≤ 1 := by
    rcases hw.eq_or_lt with he|he
    · simp [w,← he]
    · exact (div_le_one he).mpr (le_add_of_nonneg_right hl')
  have hwg : C.a i * C.rate i = w * C.gap i := by
    unfold rate w
    ring
  have h1 : w * C.gap i ≤ max (C.gap i) 0 := by
    calc
      _ ≤ w * max (C.gap i) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hw0
      _ ≤ _ := mul_le_of_le_one_left (le_max_right _ _) hw1
  have h2 : -(w * C.gap i) ≤ max (-C.gap i) 0 := by
    rw [← mul_neg]
    calc
      _ ≤ w * max (-C.gap i) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hw0
      _ ≤ _ := mul_le_of_le_one_left (le_max_right _ _) hw1
  have hz : C.rate i ≤ 1 := by
    rcases hw.eq_or_lt with he|he
    · simp [rate,← he]
    · apply (div_le_one he).mpr
      unfold pool gap
      linarith
  have hu := mul_le_of_le_one_right ha hz
  have hd : max (-C.gap i) 0 ≤ C.l i := by
    unfold gap
    exact max_le (by linarith) hl
  unfold up down
  refine ⟨⟨le_max_right _ _,max_le hu ha⟩,⟨le_max_right _ _, ?_⟩,?_,?_,?_⟩
  · rw [hwg]
    exact max_le (h2.trans hd) hl
  · rcases le_total 0 (C.a i * C.rate i) with h'|h'
    · rw [max_eq_left h',max_eq_right (neg_nonpos.mpr h'),sub_zero]
    · rw [max_eq_right h',max_eq_left (neg_nonneg.mpr h'),zero_sub,neg_neg]
  · rw [hwg]
    exact max_le h1 (le_max_right _ _)
  · rw [hwg]
    exact max_le h2 (le_max_right _ _)

theorem Valid.hybrid_law (h : C.Valid) : Law C.hybrid := by
  have hh := h.hhs.outer h.hhv
  have hm := h.hms.outer h.hmv
  have hl := fun i => (h.hls i).outer h.hlv
  have hn : ∀ x, 0 ≤ C.hybrid x := fun x => add_nonneg
    (add_nonneg (mul_nonneg (h.ha _) (hh.1 _)) (mul_nonneg (h.hm _) (hm.1 _)))
    (mul_nonneg (h.hl' _) ((hl _).1 _))
  refine ⟨hn, nonneg_hasSum_prod hn (fun i => ?_) h.altU⟩
  simpa only [hybrid,mul_one] using!
    ((hh.2.mul_left (C.a i)).add (hm.2.mul_left (C.m i))).add ((hl i).2.mul_left (C.l' i))

theorem Valid.fake_law (h : C.Valid) : Law C.fake := by
  have hh := h.hhs.outer h.hhv
  have hm := h.hms.outer h.hmv
  have hl := fun i => (h.hls i).outer h.hlv
  have hhl := h.hhs.outer h.hlv
  have hlh := fun i => (h.hls i).outer h.hhv
  have hn : ∀ x, 0 ≤ C.fake x := by
    rintro ⟨i,y⟩
    obtain ⟨⟨hu,ua⟩,⟨hd,dl⟩,_⟩ := h.transfer i
    exact add_nonneg
      (add_nonneg
        (add_nonneg (mul_nonneg (sub_nonneg.mpr ua) (hh.1 y)) (mul_nonneg hu ((hlh i).1 y)))
        (mul_nonneg (h.hm i) (hm.1 y)))
      (add_nonneg (mul_nonneg (sub_nonneg.mpr dl) ((hl i).1 y)) (mul_nonneg hd (hhl.1 y)))
  refine ⟨hn, nonneg_hasSum_prod hn (fun i => ?_) h.nullU⟩
  have a := (hh.2.mul_left (C.a i-C.up i)).add ((hlh i).2.mul_left (C.up i))
  have b := ((hl i).2.mul_left (C.l i-C.down i)).add (hhl.2.mul_left (C.down i))
  simpa only [fake,mul_one,sub_add_cancel] using! (a.add (hm.2.mul_left (C.m i))).add b


variable (C)

def core (x : U × S × V) : ℝ :=
  C.a x.1 * outer C.hs C.hv x.2 + C.l' x.1 * outer (C.ls x.1) C.lv x.2

def mainDiff (x : U × S × V) : ℝ := -C.rate x.1 * C.core x
def riseDiff (x : U × S × V) : ℝ :=
  C.up x.1 * outer (C.ls x.1) (fun j => C.hv j - C.lv j) x.2
def fallDiff (x : U × S × V) : ℝ :=
  C.down x.1 * outer C.hs (fun j => C.lv j - C.hv j) x.2

variable {C}

theorem Valid.core_nonneg (h : C.Valid) (x : U × S × V) : 0 ≤ C.core x :=
  add_nonneg (mul_nonneg (h.ha _) ((h.hhs.outer h.hhv).1 _))
    (mul_nonneg (h.hl' _) (((h.hls _).outer h.hlv).1 _))

theorem Valid.core_le (h : C.Valid) (x : U × S × V) : C.core x ≤ C.hybrid x := by
  unfold core hybrid
  exact add_le_add_left (le_add_of_nonneg_right
    (mul_nonneg (h.hm _) ((h.hms.outer h.hmv).1 _))) _

theorem Valid.rate_mul {d : ℝ} (h : C.Valid) (hd : Charge C.gap C.a d) (i : U) :
    C.rate i * C.pool i = C.gap i := by
  by_cases hx : C.pool i = 0
  · have ha := h.ha i
    have hl' := h.hl' i
    have hz : C.a i = 0 := by unfold pool at hx; linarith
    rw [hx,mul_zero,hd.at_zero hz]
  · exact div_mul_cancel₀ _ hx

theorem Valid.split {d : ℝ} (h : C.Valid) (hd : Charge C.gap C.a d) (x : U × S × V) :
    C.fake x - C.hybrid x = C.mainDiff x + C.riseDiff x + C.fallDiff x := by
  have ht := (h.transfer x.1).2.2.1
  have he := h.rate_mul hd x.1
  unfold pool gap at he
  unfold fake hybrid mainDiff riseDiff fallDiff core outer
  linear_combination (C.ls x.1 x.2.1 * C.lv x.2.2 - C.hs x.2.1 * C.hv x.2.2) * ht +
    C.ls x.1 x.2.1 * C.lv x.2.2 * he


theorem Valid.core_charge {c : ℝ} (h : C.Valid) (hc : Charge C.gap C.a c) :
    Charge C.mainDiff C.hybrid c := by
  have he := h.rate_mul hc
  obtain ⟨w,hw,sw,mw,pw⟩ := hc
  let a : U → ℝ := fun i => C.rate i ^ 2 * C.pool i
  let t : U × S × V → ℝ := fun x => C.rate x.1 ^ 2 * C.core x
  have na : ∀ i, 0 ≤ a i :=
    fun i => mul_nonneg (sq_nonneg _) (add_nonneg (h.ha i) (h.hl' i))
  have ma : ∀ i, a i ≤ w i := by
    intro i
    have hz : 0 ≤ C.pool i := add_nonneg (h.ha i) (h.hl' i)
    rcases hz.eq_or_lt with hz|hz
    · simpa [a, ← hz] using hw i
    apply le_of_mul_le_mul_left _ hz
    calc
      C.pool i * a i = (C.rate i * C.pool i)^2 := by unfold a; ring
      _ = (C.gap i)^2 := by rw [he i]
      _ ≤ C.a i * w i := pw i
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (h.hl' i)) (hw i)
  have sa := Summable.of_nonneg_of_le na ma sw
  have nt : ∀ x, 0 ≤ t x := fun x => mul_nonneg (sq_nonneg _) (h.core_nonneg _)
  have rt : ∀ i, HasSum (fun y => t (i,y)) (a i) := by
    intro i
    have ha := (h.hhs.outer h.hhv).2.mul_left (C.a i)
    have hl := ((h.hls i).outer h.hlv).2.mul_left (C.l' i)
    simpa only [t,core,a,pool,mul_one] using! (ha.add hl).mul_left (C.rate i^2)
  have st := nonneg_hasSum_prod nt rt sa.hasSum
  refine ⟨t,nt,st.summable, st.tsum_eq.le.trans ((sa.tsum_le_tsum ma sw).trans mw),fun x => ?_⟩
  calc
    _ = C.core x * t x := by unfold mainDiff t; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h.core_le x) (nt x)

theorem Valid.up_charge {q : U → ℝ} {c : ℝ} (h : C.Valid) (hc : Charge C.gap q c) :
    Charge C.up q c := by
  apply hc.compare _ (fun _ => le_rfl)
  intro i
  obtain ⟨⟨hu,_⟩,_,_,hup,_⟩ := h.transfer i
  have hm : max (C.gap i) 0 ≤ |C.gap i| := max_le (le_abs_self _) (abs_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ hu (hup.trans hm) 2

theorem Valid.down_charge {q : U → ℝ} {c : ℝ} (h : C.Valid) (hc : Charge C.gap q c) :
    Charge C.down q c := by
  apply hc.compare _ (fun _ => le_rfl)
  intro i
  obtain ⟨_,⟨hd,_⟩,_,_,hdown⟩ := h.transfer i
  have hm : max (-C.gap i) 0 ≤ |C.gap i| := max_le (neg_le_abs _) (abs_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ hd (hdown.trans hm) 2

theorem Valid.up_light_charge {c : ℝ} (h : C.Valid) (hc : Charge C.gap C.l c) :
    Charge C.up C.l' c := by
  obtain ⟨w,hw,sw,mw,pw⟩ := h.up_charge hc
  refine ⟨w,hw,sw,mw,fun i => ?_⟩
  rcases le_total (C.l i) (C.l' i) with he|he
  · exact (pw i).trans (mul_le_mul_of_nonneg_right he (hw i))
  · obtain ⟨⟨hu,_⟩,_,_,hup,_⟩ := h.transfer i
    unfold gap at hup
    rw [max_eq_right (sub_nonpos.mpr he)] at hup
    rw [le_antisymm hup hu,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (h.hl' i) (hw i)

theorem Valid.fall_charge {c e : ℝ} (h : C.Valid) (hc : Charge C.gap C.a c)
    (he : Charge (fun v => C.lv v - C.hv v) C.hv e) :
    Charge C.fallDiff C.hybrid (c * e) := by
  have hs := h.hhs.charge_self.outer he h.hhs.1
  rw [one_mul] at hs
  apply ((h.down_charge hc).outer hs h.ha).ref
  intro x
  apply le_trans _ (h.core_le x)
  exact le_add_of_nonneg_right (mul_nonneg (h.hl' _) (((h.hls _).outer h.hlv).1 _))

theorem Valid.rise_middle {c d e : ℝ} (h : C.Valid) (hc : Charge C.gap C.m c)
    (hd : ∀ i, Charge (C.ls i) C.ms d)
    (he : Charge (fun v => C.hv v - C.lv v) C.mv e) (hd0 : 0 ≤ d) :
    Charge C.riseDiff C.hybrid (c * (d * e)) := by
  have hk := (h.up_charge hc).cond (fun i => (hd i).outer he h.hms.1) h.hm
    (mul_nonneg hd0 he.nonneg)
  apply hk.ref
  intro x
  have ha := mul_nonneg (h.ha x.1) ((h.hhs.outer h.hhv).1 x.2)
  have hl := mul_nonneg (h.hl' x.1) (((h.hls x.1).outer h.hlv).1 x.2)
  exact (le_add_of_nonneg_left ha).trans (le_add_of_nonneg_right hl)

theorem Valid.rise_light {c e : ℝ} (h : C.Valid) (hc : Charge C.gap C.l c)
    (he : Charge (fun v => C.hv v - C.lv v) C.lv e) :
    Charge C.riseDiff C.hybrid (c * e) := by
  have hk := (h.up_light_charge hc).cond
    (fun i => (h.hls i).charge_self.outer he (h.hls i).1) h.hl' (by simpa using he.nonneg)
  rw [one_mul] at hk
  apply hk.ref
  intro x
  apply le_trans _ (h.core_le x)
  exact le_add_of_nonneg_left (mul_nonneg (h.ha _) ((h.hhs.outer h.hhv).1 _))

theorem Valid.transport {c e r : ℝ} (h : C.Valid) (hc : Charge C.gap C.a c)
    (he : Charge (fun v => C.lv v - C.hv v) C.hv e)
    (hr : Charge C.riseDiff C.hybrid r) :
    Charge (fun x => C.fake x - C.hybrid x) C.hybrid (3*(c+r+c*e)) := by
  have hk := (h.core_charge hc).add3 hr (h.fall_charge hc he)
  simpa only [h.split hc] using! hk

end Channels
end Joint

#print axioms Joint.Channels.Valid.transfer
#print axioms Joint.Channels.Valid.fake_law
#print axioms Joint.Channels.Valid.transport
#print axioms Joint.Channels.Valid.rise_middle
#print axioms Joint.Channels.Valid.rise_light
