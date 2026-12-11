import MadEntry

/-!
# Four tracks: two data positions, a unary row marker and a diagonal tape
-/

namespace TreeMAD

def pack (x y f z : RealBits) : RealBits := fun i =>
  bif decide (i % 4 = 0) then x (i / 4)
  else bif decide (i % 4 = 1) then y (i / 4)
  else bif decide (i % 4 = 2) then f (i / 4)
  else z (i / 4)

def leftBit (x : RealBits) (n : ℕ) := x (4*n)
def rightBit (x : RealBits) (n : ℕ) := x (4*n+1)
def flag (x : RealBits) (n : ℕ) := x (4*n+2)
def tape (x : RealBits) (n : ℕ) := x (4*n+3)
def occupied (x : RealBits) (n : ℕ) := leftBit x n || rightBit x n

@[simp] theorem left_pack (x y f z : RealBits) (n : ℕ) :
    leftBit (pack x y f z) n = x n := by
  simp [leftBit,pack,show 4*n%4=0 by omega,show 4*n/4=n by omega]

@[simp] theorem right_pack (x y f z : RealBits) (n : ℕ) :
    rightBit (pack x y f z) n = y n := by
  simp [rightBit,pack,show (4*n+1)%4=1 by omega,show (4*n+1)/4=n by omega]

@[simp] theorem flag_pack (x y f z : RealBits) (n : ℕ) :
    flag (pack x y f z) n = f n := by
  simp [flag,pack,show (4*n+2)%4=2 by omega,show (4*n+2)/4=n by omega]

@[simp] theorem tape_pack (x y f z : RealBits) (n : ℕ) :
    tape (pack x y f z) n = z n := by
  simp [tape,pack,show (4*n+3)%4=3 by omega,show (4*n+3)/4=n by omega]

theorem four (i : ℕ) : ∃ n, i = 4*n ∨ i = 4*n+1 ∨ i = 4*n+2 ∨ i = 4*n+3 :=
  ⟨i/4, by omega⟩

theorem ext {x y : RealBits} (h : ∀ n, leftBit x n = leftBit y n ∧
    rightBit x n = rightBit y n ∧ flag x n = flag y n ∧ tape x n = tape y n) : x = y := by
  funext i
  obtain ⟨n,rfl|rfl|rfl|rfl⟩ := four i
  · exact (h n).1
  · exact (h n).2.1
  · exact (h n).2.2.1
  · exact (h n).2.2.2

theorem p4 {α : Type} [Primcodable α] {i : α → ℕ} (hi : Primrec i) :
    Primrec fun a => 4 * i a := Primrec.nat_mul.comp (Primrec.const 4) hi

theorem p4add {α : Type} [Primcodable α] {i : α → ℕ} (hi : Primrec i) (j : ℕ) :
    Primrec fun a => 4 * i a + j := Primrec.nat_add.comp (p4 hi) (Primrec.const j)

theorem computable_pack {x y f z : RealBits} (hx : Computable x)
    (hy : Computable y) (hf : Computable f) (hz : Computable z) :
    Computable (pack x y f z) := by
  have md : Primrec (fun i : ℕ => i % 4) := Primrec.nat_mod.comp Primrec.id (Primrec.const 4)
  have dv : Computable (fun i : ℕ => i / 4) :=
    (Primrec.nat_div.comp Primrec.id (Primrec.const 4)).to_comp
  exact (pEq md (Primrec.const 0)).to_comp.cond (hx.comp dv)
    ((pEq md (Primrec.const 1)).to_comp.cond (hy.comp dv)
      ((pEq md (Primrec.const 2)).to_comp.cond (hf.comp dv) (hz.comp dv)))

theorem computable_occ {x : RealBits} (hx : Computable x) : Computable (occupied x) :=
  Primrec.or.to_comp.comp (hx.comp (p4 Primrec.id).to_comp)
    (hx.comp (p4add Primrec.id 1).to_comp)

theorem computable_tape {x : RealBits} (hx : Computable x) : Computable (tape x) :=
  hx.comp (p4add Primrec.id 3).to_comp

def index (e n i : ℕ) := Nat.pair e (Nat.pair n i)

def stored (e : ℕ) (h : Bool) (x : RealBits) (n i : ℕ) :=
  rightBit x (index e n i) ^^ h

theorem computable_stored {x : RealBits} (hx : Computable x) (e : ℕ) (h : Bool) (n : ℕ) :
    Computable (stored e h x n) := by
  have p : Primrec (index e n) :=
    ppair.comp (Primrec.const e) (ppair.comp (Primrec.const n) Primrec.id)
  exact (Primrec.dom_bool (fun b => b ^^ h)).to_comp.comp
    (hx.comp (p4add p 1).to_comp)

def tagPath : RealBits := pack (fun _ => false) (fun _ => false) (fun _ => true) (fun _ => true)

def mark (e n : ℕ) := decide (n < e)

theorem computable_tag : Computable tagPath :=
  computable_pack (Computable.const _) (Computable.const _) (Computable.const _) (Computable.const _)

theorem pApprox : Primrec₂ approxBit :=
  Primrec₂.mk (pSeen Primrec.fst Primrec.snd Primrec.snd (Primrec.const 0))

theorem approx_off {e n : ℕ} (h : e ≤ n) : approxBit e n = false := by
  apply Bool.eq_false_iff.mpr
  intro a
  simp only [approxBit,seen,decide_eq_true_eq] at a
  exact (not_lt.mpr h) (Nat.Partrec.Code.evaln_bound a)

/-- The reserved column is split by pairing, with no search for carriers. -/
noncomputable def record (e n i : ℕ) : Bool := rowBit e n && approxBit (entry e n) i

noncomputable def orientation (e : ℕ) (h : Bool) (m : ℕ) : Bool :=
  (decide (Col m = e) && record e (Col (Slot m)) (Slot (Slot m))) ^^ h

noncomputable def chosen (e : ℕ) (h : Bool) : RealBits :=
  pack (fun n => rowBit e n && !orientation e h n)
       (fun n => rowBit e n && orientation e h n)
       (mark e) (approxBit e)

theorem computable_orientation (e : ℕ) (h : Bool) : Computable (orientation e h) := by
  have u := (pcol.comp pslot).to_comp
  have v := (pslot.comp pslot).to_comp
  have t := (computable_entry e).comp u
  have recC := Primrec.and.to_comp.comp ((computable_row e).comp u) (pApprox.to_comp.comp t v)
  exact (Primrec.dom_bool (fun b => b ^^ h)).to_comp.comp
    (Primrec.and.to_comp.comp (pEq pcol (Primrec.const e)).to_comp recC)

theorem computable_chosen (e : ℕ) (h : Bool) : Computable (chosen e h) := by
  have orC := computable_orientation e h
  exact computable_pack (Primrec.and.to_comp.comp (computable_row e) (Primrec.not.to_comp.comp orC))
    (Primrec.and.to_comp.comp (computable_row e) orC)
    (pLt Primrec.id (Primrec.const e)).to_comp
    (pApprox.comp (Primrec.const e) Primrec.id).to_comp

@[simp] theorem left_chosen (e n : ℕ) (h : Bool) :
    leftBit (chosen e h) n = (rowBit e n && !orientation e h n) := left_pack _ _ _ _ _

@[simp] theorem right_chosen (e n : ℕ) (h : Bool) :
    rightBit (chosen e h) n = (rowBit e n && orientation e h n) := right_pack _ _ _ _ _

@[simp] theorem flag_chosen (e n : ℕ) (h : Bool) :
    flag (chosen e h) n = mark e n := flag_pack _ _ _ _ _

@[simp] theorem tape_chosen (e n : ℕ) (h : Bool) :
    tape (chosen e h) n = approxBit e n := tape_pack _ _ _ _ _

@[simp] theorem occupied_chosen (e n : ℕ) (h : Bool) :
    occupied (chosen e h) n = rowBit e n := by
  simp only [occupied,left_chosen,right_chosen]
  cases rowBit e n <;> cases orientation e h n <;> rfl

theorem index_mem (e n i : ℕ) : rowBit e (index e n i) = true :=
  rowBit_iff.mpr (Or.inl (by simp [index,Col]))

@[simp] theorem stored_chosen (e n i : ℕ) (h : Bool) :
    stored e h (chosen e h) n i = record e n i := by
  rw [stored,right_chosen,index_mem,Bool.true_and]
  simp [orientation,index,Col,Slot,Bool.xor_assoc]

theorem index_recover {m e : ℕ} (he : Col m = e) :
    index e (Col (Slot m)) (Slot (Slot m)) = m := by
  subst e
  simp only [index,Col,Slot,Nat.pair_unpair]

end TreeMAD

#print axioms TreeMAD.computable_chosen
#print axioms TreeMAD.stored_chosen
