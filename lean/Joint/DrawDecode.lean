module

public import Joint.DrawRank

@[expose] public section

/-!
# Total decoders

Reported data are decoded at each individual deadline. If the requested
position has no success yet, that symbol alone receives a fixed fallback.
No check of a later private flag can affect a released pair. On the
trusted side all suffixes may be checked together.
-/
noncomputable section
namespace Joint.Stage.Draw
open scoped Classical
variable {A X Y : Type} [Nonempty Y] {t : ℕ}

def collect (read : A → Option Y) (g h : Y → X) (e : Request t → Fin (64*t))
    (a : Tape A t) : Trials X t :=
  fun i => (g (value read (a (e (i,true)))), h (value read (a (e (i,false)))))

def nth (read : A → Option Y) (s : Finset (Fin (64*t))) (k : ℕ) (a : Tape A t) : Y :=
  if hk : k < s.card then value read (a (s.orderEmbOfFin rfl ⟨k,hk⟩))
  else Classical.arbitrary Y

def report (read : A → Option Y) (g h : Y → X) (b : Tape Bool t) (a : Tape A t) : Trials X t :=
  fun i => (g (nth read (hits b (i.val+1)) (ordinal (i,true)) a),
    h (nth read (hits b (i.val+1)) (ordinal (i,false)) a))

theorem report_collect (read : A → Option Y) (g h : Y → X) {b : Tape Bool t}
    (hb : Enough b) : report read g h b = collect read g h (early hb) := by
  funext a i
  simp only [report,nth,dite_eq_left (hb.available (i,true)),dite_eq_left (hb.available (i,false)),
    collect,early]

/-- Actual decoder of a private tape. Its local guarantee below holds even
on arbitrary fabricated columns without a single success. -/
def privatePairs (read : A → Option Y) (g h : Y → X) (a : Tape A t) : Trials X t :=
  report read g h (marks read a) a

theorem private_prefix (read : A → Option Y) (g h : Y → X)
    {q : ℕ} {a a' : Tape A t} (he : ∀ j, j.val < 64*q → a j = a' j)
    (i : Fin t) (hi : i.val < q) :
    privatePairs read g h a i = privatePairs read g h a' i := by
  have hs : hits (marks read a) (i.val+1) = hits (marks read a') (i.val+1) := by
    apply Finset.filter_congr
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    simp only [marks,he j (by omega)]
  have hn (k : ℕ) : nth read (hits (marks read a') (i.val+1)) k a =
      nth read (hits (marks read a') (i.val+1)) k a' := by
    unfold nth
    split
    next hk =>
      have ht := mem_hits.mp ((hits (marks read a') (i.val+1)).orderEmbOfFin_mem rfl ⟨k,hk⟩)
      rw [he _ (ht.1.trans_le (Nat.mul_le_mul_left 64 hi))]
    · rfl
  simp only [privatePairs,report,hs,hn]

/-- A good reversed string selects the last 2t usable columns in their
original order. The bad case ignores the whole trusted tape. -/
def trusted (read : A → Option Y) (g h : Y → X) (b : Tape Bool t) (a : Tape A t) : Trials X t :=
  if hb : Enough (backwards b) then collect read g h (late hb) a
  else fun _ => (g (Classical.arbitrary Y),h (Classical.arbitrary Y))

def trustedPairs (read : A → Option Y) (g h : Y → X) (a : Tape A t) : Trials X t :=
  trusted read g h (marks read a) a

theorem trusted_collect (read : A → Option Y) (g h : Y → X) {b : Tape Bool t}
    (hb : Enough (backwards b)) : trusted read g h b = collect read g h (late hb) := by
  funext a
  rw [trusted,dite_eq_left hb]

end Joint.Stage.Draw

#print axioms Joint.Stage.Draw.report_collect
#print axioms Joint.Stage.Draw.private_prefix
#print axioms Joint.Stage.Draw.trusted_collect
