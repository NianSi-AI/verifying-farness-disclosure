module

public import Joint.Base

@[expose] public section

/-!
Calculus for countable probability kernels. The charge certificates are nonnegative
summable majorants. In particular no convention about a positive numerator over a
zero denominator can silently reduce the cost.
-/
noncomputable section
namespace Joint
variable {α β : Type*} {p q r f g u : α → ℝ} {c d e : ℝ}

theorem nonneg_hasSum_prod {w : α × β → ℝ} {a : ℝ} {s : α → ℝ}
    (hn : ∀ i, 0 ≤ w i) (hr : ∀ i, HasSum (fun j => w (i, j)) (s i))
    (hs : HasSum s a) : HasSum w a := by
  have ht : (fun i => ∑' j, w (i, j)) = s := funext fun i => (hr i).tsum_eq
  have hw : Summable w := (summable_prod_of_nonneg hn).mpr
    ⟨fun i => (hr i).summable, by rw [ht]; exact hs.summable⟩
  have h := hw.tsum_prod
  rw [ht, hs.tsum_eq] at h
  exact h ▸ hw.hasSum

theorem Law.cond {s : α → β → ℝ} (hp : Law p) (hs : ∀ i, Law (s i)) :
    Law (fun x : α × β => p x.1 * s x.1 x.2) := by
  have nn : ∀ x : α × β, 0 ≤ p x.1 * s x.1 x.2 :=
    fun x => mul_nonneg (hp.1 _) ((hs _).1 _)
  refine ⟨nn, nonneg_hasSum_prod nn (fun i => ?_) hp.2⟩
  simpa using (hs i).2.mul_left (p i)

theorem Law.outer {s : β → ℝ} (hp : Law p) (hs : Law s) : Law (Joint.outer p s) :=
  hp.cond (s := fun _ => s) (fun _ => hs)

theorem Law.mix (hp : Law p) (hq : Law q) (hc : 0 ≤ c) (hd : 0 ≤ d) (h : c+d=1) :
    Law (fun i => c*p i+d*q i) := by
  refine ⟨fun i => add_nonneg (mul_nonneg hc (hp.1 _)) (mul_nonneg hd (hq.1 _)), ?_⟩
  simpa only [mul_one,h] using (hp.2.mul_left c).add (hq.2.mul_left d)

theorem Law.charge_self (hp : Law p) : Charge p p 1 :=
  ⟨p, hp.1, hp.2.summable, hp.2.tsum_eq.le, fun i => by rw [sq]⟩

theorem Charge.nonneg (h : Charge f q c) : 0 ≤ c := by
  obtain ⟨_, hn, _, hl, _⟩ := h
  exact (tsum_nonneg hn).trans hl

theorem Charge.mono (h : Charge f q c) (hle : c ≤ d) : Charge f q d := by
  obtain ⟨w,hn,hs,hl,ht⟩ := h
  exact ⟨w,hn,hs,hl.trans hle,ht⟩

theorem Charge.compare (h : Charge f q c) (hfg : ∀ i, (g i)^2 ≤ (f i)^2)
    (hqr : ∀ i, q i ≤ r i) : Charge g r c := by
  obtain ⟨w,hn,hs,hl,ht⟩ := h
  exact ⟨w,hn,hs,hl,fun i => (hfg i).trans
    ((ht i).trans (mul_le_mul_of_nonneg_right (hqr i) (hn i)))⟩

theorem Charge.ref (h : Charge f q c) (hqr : ∀ i, q i ≤ r i) : Charge f r c :=
  h.compare (fun _ => le_rfl) hqr

theorem Charge.neg (h : Charge f q c) : Charge (fun i => -f i) q c :=
  h.compare (fun i => by rw [neg_sq]) (fun _ => le_rfl)

theorem Charge.scale (h : Charge f q c) (a : ℝ) :
    Charge (fun i => a * f i) q (a^2*c) := by
  obtain ⟨w,hn,hs,hl,ht⟩ := h
  refine ⟨fun i => a^2 * w i, fun i => mul_nonneg (sq_nonneg _) (hn i),
    hs.mul_left _, ?_, fun i => ?_⟩
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hl (sq_nonneg a)
  · dsimp
    rw [mul_pow, mul_left_comm (q i)]
    exact mul_le_mul_of_nonneg_left (ht i) (sq_nonneg a)

theorem Charge.scale_ref (h : Charge f q c) {a : ℝ} (ha : 0 < a) :
    Charge f (fun i => a * q i) (c/a) := by
  obtain ⟨w,hn,hs,hl,ht⟩ := h
  have hs' := hs.hasSum.div_const a
  refine ⟨_,fun i => div_nonneg (hn i) ha.le,hs'.summable, ?_, fun i => ?_⟩
  · exact hs'.tsum_eq.le.trans (div_le_div_of_nonneg_right hl ha.le)
  · dsimp
    calc
      _ ≤ q i * w i := ht i
      _ = _ := by field_simp

theorem Charge.add2 (hf : Charge f q c) (hg : Charge g q d) :
    Charge (fun i => f i + g i) q (2*(c+d)) := by
  obtain ⟨w,hw,sw,mw,pw⟩ := hf
  obtain ⟨v,hv,sv,mv,pv⟩ := hg
  have ht := (sw.hasSum.add sv.hasSum).mul_left 2
  refine ⟨_,fun i => mul_nonneg (by norm_num) (add_nonneg (hw i) (hv i)),
    ht.summable, ht.tsum_eq.le.trans ?_, fun i => ?_⟩
  · gcongr
  · have h₁ := pw i
    have h₂ := pv i
    dsimp
    nlinarith only [h₁,h₂,sq_nonneg (f i - g i)]

theorem Charge.add3 (hf : Charge f q c) (hg : Charge g q d) (hu : Charge u q e) :
    Charge (fun i => f i + g i + u i) q (3*(c+d+e)) := by
  obtain ⟨w,hw,sw,mw,pw⟩ := hf
  obtain ⟨v,hv,sv,mv,pv⟩ := hg
  obtain ⟨s,ht,ss,ms,ps⟩ := hu
  have ht' := ((sw.hasSum.add sv.hasSum).add ss.hasSum).mul_left 3
  refine ⟨_, fun i => mul_nonneg (by norm_num) (add_nonneg (add_nonneg (hw i) (hv i)) (ht i)),
    ht'.summable, ht'.tsum_eq.le.trans ?_, fun i => ?_⟩
  · gcongr
  · dsimp
    nlinarith only [pw i,pv i,ps i,sq_nonneg (f i-g i),sq_nonneg (g i-u i),sq_nonneg (u i-f i)]

theorem Charge.cond {s t : α → β → ℝ}
    (hf : Charge f q c) (hc : ∀ i, Charge (s i) (t i) d)
    (hq : ∀ i, 0 ≤ q i) (hd : 0 ≤ d) :
    Charge (fun x : α × β => f x.1 * s x.1 x.2)
      (fun x => q x.1 * t x.1 x.2) (c*d) := by
  obtain ⟨w,hw,sw,mw,pw⟩ := hf
  choose v hv sv mv pv using hc
  let a : α → ℝ := fun i => w i * ∑' j, v i j
  have ha : ∀ i, 0 ≤ a i := fun i => mul_nonneg (hw i) (tsum_nonneg (hv i))
  have hab : ∀ i, a i ≤ w i*d := fun i => mul_le_mul_of_nonneg_left (mv i) (hw i)
  have sa := Summable.of_nonneg_of_le ha hab (sw.mul_right d)
  have hn : ∀ x : α × β, 0 ≤ w x.1 * v x.1 x.2 :=
    fun x => mul_nonneg (hw x.1) (hv x.1 x.2)
  have hs := nonneg_hasSum_prod hn (fun i => (sv i).hasSum.mul_left (w i)) sa.hasSum
  refine ⟨_,hn,hs.summable,hs.tsum_eq.le.trans ?_,fun x => ?_⟩
  · have hm := sa.tsum_le_tsum hab (sw.mul_right d)
    rw [tsum_mul_right] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right mw hd)
  · dsimp
    rw [mul_pow, mul_mul_mul_comm (q x.1) (t x.1 x.2) (w x.1)]
    exact mul_le_mul (pw x.1) (pv x.1 x.2) (sq_nonneg _) (mul_nonneg (hq _) (hw _))

end Joint

namespace Joint
variable {α β : Type*} {f q : α → ℝ} {s t : β → ℝ} {c d : ℝ}

theorem Charge.outer (hf : Charge f q c) (hs : Charge s t d) (hq : ∀ i, 0 ≤ q i) :
    Charge (Joint.outer f s) (Joint.outer q t) (c*d) :=
  hf.cond (s := fun _ => s) (t := fun _ => t) (fun _ => hs) hq hs.nonneg

theorem Charge.at_zero (hf : Charge f q c) {i : α} (h : q i = 0) : f i = 0 := by
  obtain ⟨_,_,_,_,ht⟩ := hf
  have en := ht i
  rw [h,zero_mul] at en
  nlinarith

theorem Charge.of_ratio (hn : ∀ i, 0 ≤ q i) (hs : ∀ i, q i = 0 → f i = 0)
    (hc : HasSum (fun i => (f i)^2 / q i) c) : Charge f q c := by
  refine ⟨_,fun i => div_nonneg (sq_nonneg _) (hn i),hc.summable,hc.tsum_eq.le,fun i => ?_⟩
  by_cases h : q i = 0
  · simp [h,hs i h]
  · exact le_of_eq (mul_div_cancel₀ _ h).symm

end Joint
