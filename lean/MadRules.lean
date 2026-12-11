import MadSelector
import MadClosed

/-!
# Compiling the selector restrictions into finite tests

The only row information consulted here is the uniform stage algorithm.
No row decider or program index for such a decider is needed.
-/

namespace TreeMAD

def impliesB (a b : Bool) := !a || b

theorem impliesB_iff {a b : Bool} : impliesB a b = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> simp [impliesB]

def passB (z : RealBits) (s i : ℕ) :=
  impliesB (seen s i i 0) (z i) && impliesB (seen s i i 1) (!(z i))

theorem passB_iff {z : RealBits} {s i : ℕ} : passB z s i = true ↔ Pass z s i := by
  simp only [passB, Pass, Bool.and_eq_true, impliesB_iff, Bool.not_eq_true']

def exitB (x : RealBits) (e : ℕ) :=
  !(flag x e) && (decide (e = 0) || flag x (e-1))

theorem exitB_iff {x : RealBits} {e : ℕ} : exitB x e = true ↔ Exit x e := by
  simp [exitB,Exit]

def localB (h : Bool) (e n s i : ℕ) (x : RealBits) :=
  impliesB (leftBit x n) (!(rightBit x n)) &&
  (impliesB (announced e n s) (occupied x n) &&
  (impliesB (occupied x n) (impliesB (!decide (Col n = e)) (decide (rightBit x n = h))) &&
  (impliesB (!(occupied x n)) (!(stored e h x n i)) &&
  (impliesB (fresh e n s) (decide (stored e h x n i = approxBit s i)) &&
  impliesB (occupied x n) (impliesB (!(announced e n s)) (passB (stored e h x n) s i))))))

theorem localB_iff {h : Bool} {e : ℕ} {x : RealBits} :
    (∀ n s i, localB h e n s i x = true) ↔ Select e h x := by
  simp only [localB, Bool.and_eq_true, impliesB_iff, passB_iff, Bool.not_eq_true',
    decide_eq_false_iff_not,decide_eq_true_eq]
  constructor
  · intro a
    exact ⟨fun n => (a n 0 0).1, fun n s => (a n s 0).2.1, fun n => (a n 0 0).2.2.1,
      fun n i => (a n 0 i).2.2.2.1, fun n s i => (a n s i).2.2.2.2.1,
      fun n s i => (a n s i).2.2.2.2.2⟩
  · exact fun a n s i => ⟨a.exclusive n, a.insist n s, a.ordinary n, a.empty n i,
      a.freeze n s i, a.delay n s i⟩

abbrev Request := ℕ × ℕ × ℕ × ℕ

def verifyB (h : Bool) (r : Request) (x : RealBits) : Bool :=
  let e := r.1
  let n := r.2.1
  let s := r.2.2.1
  let i := r.2.2.2
  impliesB (flag x s) (passB (tape x) s i) &&
  impliesB (exitB x e) (decide (flag x n = mark e n) &&
    (decide (tape x n = approxBit e n) && localB h e n s i x))

theorem verifyB_iff (h : Bool) (x : RealBits) :
    (∀ r : Request, verifyB h r x = true) ↔ Branch h x := by
  simp only [verifyB, Bool.and_eq_true, impliesB_iff, passB_iff, exitB_iff, decide_eq_true_eq]
  constructor
  · intro a
    refine ⟨fun s i => (a (0,0,s,i)).1,fun e he => ⟨fun n => ?_,localB_iff.mp ?_⟩⟩
    · have hb := (a (e,n,0,0)).2 he
      exact ⟨hb.1,hb.2.1⟩
    · exact fun n s i => ((a (e,n,s,i)).2 he).2.2
  · rintro ⟨p,b⟩ ⟨e,n,s,i⟩
    refine ⟨p s i,fun he => ?_⟩
    obtain ⟨hy,hz⟩ := b e he
    exact ⟨(hy n).1,(hy n).2,localB_iff.mpr hz n s i⟩

namespace Gate
variable {α : Type} [Primcodable α]

theorem impB {f g : α → RealBits → Bool} (hf : Gate f) (hg : Gate g) :
    Gate fun a x => impliesB (f a x) (g a x) := hf.combine hg impliesB

theorem passes {s i : α → ℕ} {z : α → RealBits → RealBits}
    (hs : Primrec s) (hi : Primrec i) (hz : Gate fun a x => z a x (i a)) :
    Gate fun a x => passB (z a x) (s a) (i a) :=
  ((pure (pSeen hs hi hi (Primrec.const 0))).impB hz).both
    ((pure (pSeen hs hi hi (Primrec.const 1))).impB hz.neg)

theorem exitG {e : α → ℕ} (he : Primrec e) : Gate fun a x => exitB x (e a) :=
  (bit (p4add he 2)).neg.both ((pure (pEq he (Primrec.const 0))).either
    (bit (p4add (Primrec.nat_sub.comp he (Primrec.const 1)) 2)))

theorem localG (h : Bool) {e n s i : α → ℕ}
    (he : Primrec e) (hn : Primrec n) (hs : Primrec s) (hi : Primrec i) :
    Gate fun a x => localB h (e a) (n a) (s a) (i a) x := by
  have l : Gate fun a x => leftBit x (n a) := bit (p4 hn)
  have r : Gate fun a x => rightBit x (n a) := bit (p4add hn 1)
  have b : Gate fun a x => occupied x (n a) := l.either r
  have u : Gate fun a x => stored (e a) h x (n a) (i a) :=
    (bit (p4add (ppair.comp he (ppair.comp hn hi)) 1)).flip h
  have passC := passes (z:=fun a x => stored (e a) h x (n a)) hs hi u
  have known := pure (pAnn he hn hs)
  have off := (pure (pEq (pcol.comp hn) he)).neg
  have stop := pure (pFresh he hn hs)
  exact (l.impB r.neg).both ((known.impB b).both
    ((b.impB (off.impB (r.iffB (const h)))).both
    ((b.neg.impB u.neg).both
    ((stop.impB (u.iffB (pure (pApprox.comp hs hi)))).both
      (b.impB (known.neg.impB passC))))))

end Gate

theorem branch_effective (h : Bool) : Effective (Branch h) := by
  have pe : Primrec (fun p : Request => p.1) := Primrec.fst
  have pn : Primrec (fun p : Request => p.2.1) := Primrec.fst.comp Primrec.snd
  have ps : Primrec (fun p : Request => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have pi' : Primrec (fun p : Request => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have first := (Gate.bit (p4add ps 2)).impB
    (Gate.passes (z:=fun _ => tape) ps pi' (Gate.bit (p4add pi' 3)))
  have g : Gate (verifyB h) :=
    first.both ((Gate.exitG pe).impB
      (((Gate.bit (p4add pn 2)).iffB (Gate.pure (pLt pn pe))).both
        (((Gate.bit (p4add pn 3)).iffB (Gate.pure (pApprox.comp pe pn))).both
         (Gate.localG h pe pn ps pi'))))
  exact (Effective.block g).congr (verifyB_iff h)

theorem tag_effective : Effective (fun x => x = tagPath) := by
  have gt : Gate fun n x => !(leftBit x n) && (!(rightBit x n) && (flag x n && tape x n)) :=
    (Gate.bit (p4 Primrec.id)).neg.both ((Gate.bit (p4add Primrec.id 1)).neg.both
      ((Gate.bit (p4add Primrec.id 2)).both (Gate.bit (p4add Primrec.id 3))))
  apply (Effective.block gt).congr
  intro x
  constructor
  · intro h
    apply ext
    intro n
    simpa [tagPath] using h n
  · rintro rfl n
    simp [tagPath]

theorem effective_forest : Effective Forest :=
  tag_effective.union ((branch_effective false).union (branch_effective true))

theorem forest_tree : ∃ T : Tree, ∀ x, T.Path x ↔ Forest x := effective_forest.tree

end TreeMAD

#print axioms TreeMAD.effective_forest
#print axioms TreeMAD.forest_tree
