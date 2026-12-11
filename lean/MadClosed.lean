import MadCore

/-!
# A calculus of effective closed conditions

Finite-coordinate tests have two primitive recursive algorithms: a use
bound, and a Boolean test on lists of sufficient length. Quantifying one
such test over its parameter gives a class of infinite sequences. We
compile these classes to actual primitive recursive prefix trees.
-/

namespace TreeMAD

abbrev Word := List Bool
def initial (x : RealBits) (n : ℕ) : Word := (List.range n).map x
def extend (l : Word) : RealBits := fun i => l.getD i false

@[simp] theorem length_initial (x : RealBits) (n : ℕ) : (initial x n).length = n := by
  simp [initial]

theorem read_initial {i n : ℕ} (h : i < n) (x : RealBits) :
    (initial x n).getD i false = x i := by
  simp [initial,List.getD,List.getElem?_eq_getElem,h]

theorem recover {l u : Word} (prefixOK : List.IsPrefix l u) :
    initial (extend u) l.length = l := by
  apply List.ext_getElem (length_initial _ _)
  intro i _ hi
  have eq := List.isPrefix_iff.mp prefixOK i hi
  simp [initial,extend,List.getD,eq]

def Gate {α : Type} [Primcodable α] (f : α → RealBits → Bool) : Prop :=
  ∃ u : α → ℕ, Primrec u ∧ ∃ test : α × Word → Bool, Primrec test ∧
    ∀ a x k, u a ≤ k → test (a, initial x k) = f a x

namespace Gate
variable {α β : Type} [Primcodable α] [Primcodable β]
variable {f g : α → RealBits → Bool}

theorem pure {c : α → Bool} (hc : Primrec c) : Gate fun a _ => c a :=
  ⟨fun _ => 0, Primrec.const 0, _, hc.comp Primrec.fst, fun _ _ _ _ => rfl⟩

theorem const (c : Bool) : Gate fun _ : α => fun _ => c := pure (Primrec.const c)

theorem bit {j : α → ℕ} (hj : Primrec j) : Gate fun a x => x (j a) :=
  ⟨fun a => j a + 1, Primrec.nat_add.comp hj (Primrec.const 1),
    _, (Primrec.list_getD false).comp Primrec.snd (hj.comp Primrec.fst),
    fun _ x _ h => read_initial h x⟩

theorem parameter (hf : Gate f) {p : β → α} (hp : Primrec p) :
    Gate fun b x => f (p b) x := by
  obtain ⟨u,pu,t,pt,h⟩ := hf
  exact ⟨_,pu.comp hp,_,pt.comp ((hp.comp Primrec.fst).pair Primrec.snd),
    fun b => h (p b)⟩

theorem combine (hf : Gate f) (hg : Gate g) (op : Bool → Bool → Bool) :
    Gate fun a x => op (f a x) (g a x) := by
  obtain ⟨u,pu,t,pt,ht⟩ := hf
  obtain ⟨v,pv,r,pr,hr⟩ := hg
  refine ⟨_, Primrec.nat_max.comp pu pv,_,(Primrec.dom_bool₂ op).comp pt pr,?_⟩
  intro a x k le
  exact congrArg₂ op (ht a x k (le_trans (le_max_left _ _) le))
    (hr a x k (le_trans (le_max_right _ _) le))

theorem neg (hf : Gate f) : Gate fun a x => !(f a x) := by
  obtain ⟨u,pu,t,pt,h⟩ := hf
  exact ⟨_,pu,_,Primrec.not.comp pt,fun a x k le => congrArg not (h a x k le)⟩

theorem both (hf : Gate f) (hg : Gate g) :
    Gate fun a x => f a x && g a x := hf.combine hg (· && ·)
theorem either (hf : Gate f) (hg : Gate g) :
    Gate fun a x => f a x || g a x := hf.combine hg (· || ·)
theorem iffB (hf : Gate f) (hg : Gate g) :
    Gate fun a x => decide (f a x = g a x) := hf.combine hg (fun a b => decide (a = b))
theorem flip (hf : Gate f) (c : Bool) :
    Gate fun a x => f a x ^^ c := hf.combine (const c) (· ^^ ·)

end Gate

def Effective (C : RealBits → Prop) : Prop :=
  ∃ g : ℕ → RealBits → Bool, Gate g ∧ ∀ x, C x ↔ ∀ n, g n x = true

namespace Effective

theorem block {α : Type} [Denumerable α] {g : α → RealBits → Bool} (hg : Gate g) :
    Effective fun x => ∀ a, g a x = true := by
  refine ⟨_,hg.parameter (Primrec.ofNat α),fun x => ⟨fun h n => h _,?_⟩⟩
  intro h a
  simpa using h (Encodable.encode a)

theorem congr {C D : RealBits → Prop} (hc : Effective C)
    (h : ∀ x, C x ↔ D x) : Effective D := by
  obtain ⟨g,hg,t⟩ := hc
  exact ⟨g,hg,fun x => (h x).symm.trans (t x)⟩

theorem union {C D : RealBits → Prop} (hc : Effective C) (hd : Effective D) :
    Effective fun x => C x ∨ D x := by
  obtain ⟨f,hf,tf⟩ := hc
  obtain ⟨g,hg,tg⟩ := hd
  refine ⟨_,(hf.parameter pcol).either (hg.parameter pslot),?_⟩
  intro x
  simp only [tf,tg]
  constructor
  · rintro (h|h) i <;> simp [h]
  · intro h
    by_cases yes : ∀ n, f n x = true
    · exact Or.inl yes
    obtain ⟨i,hi⟩ := not_forall.mp yes
    right
    intro j
    have hij := h (Nat.pair i j)
    simpa [Col,Slot,Bool.eq_false_iff.mpr hi] using hij

theorem inter {C D : RealBits → Prop} (hc : Effective C) (hd : Effective D) :
    Effective fun x => C x ∧ D x := by
  obtain ⟨f,hf,tf⟩ := hc
  obtain ⟨g,hg,tg⟩ := hd
  refine ⟨_,hf.both hg,?_⟩
  intro x
  simp only [tf,tg,Bool.and_eq_true,forall_and]

end Effective

/-- An honest tree on finite binary words. -/
structure Tree where
  ok : Word → Bool
  primitive : Primrec ok
  down : ∀ {l u : Word}, List.IsPrefix l u → ok u = true → ok l = true

def Tree.Path (T : Tree) (x : RealBits) := ∀ n, T.ok (initial x n) = true

theorem Effective.tree {C : RealBits → Prop} (h : Effective C) :
    ∃ T : Tree, ∀ x, T.Path x ↔ C x := by
  obtain ⟨f,⟨useB,hu,test,ht,correct⟩,spec⟩ := h
  let ok : Word → Bool := fun l =>
    (List.range l.length).all fun i => decide (l.length < useB i) || test (i,l)
  have pok : Primrec ok := by
    have pg : Primrec (fun p : Word × ℕ =>
        decide (p.1.length < useB p.2) || test (p.2,p.1)) :=
      Primrec.or.comp (pLt (Primrec.list_length.comp Primrec.fst) (hu.comp Primrec.snd))
        (ht.comp (Primrec.snd.pair Primrec.fst))
    exact pAll (Primrec.list_range.comp Primrec.list_length) pg
  have meaning (l : Word) : ok l = true ↔
      ∀ i, i < l.length → useB i ≤ l.length → test (i,l) = true := by
    simp only [ok,List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq]
    constructor
    · exact fun h i hi he => (h i hi).resolve_left (not_lt.mpr he)
    · intro h i hi
      exact or_iff_not_imp_left.mpr fun q => h i hi (le_of_not_gt q)
  have down {l u : Word} (hp : List.IsPrefix l u) (h : ok u = true) : ok l = true := by
    apply (meaning l).mpr
    intro i hi he
    have le := hp.length_le
    have h1 := correct i (extend u) l.length he
    have h2 := correct i (extend u) u.length (he.trans le)
    rw [recover hp] at h1
    rw [recover (l:=u) (u:=u) (by exact List.prefix_refl _)] at h2
    exact (h1.trans h2.symm).trans ((meaning u).mp h i (lt_of_lt_of_le hi le) (he.trans le))
  refine ⟨⟨ok,pok,@down⟩,fun x => ?_⟩
  change (∀ n, ok (initial x n) = true) ↔ C x
  rw [spec]
  constructor
  · intro h i
    let k := max (i+1) (useB i)
    have le : useB i ≤ k := le_max_right _ _
    have h0 := (meaning _).mp (h k)
    rw [length_initial] at h0
    exact (correct i x k le).symm.trans (h0 i (Nat.lt_of_succ_le (le_max_left _ _)) le)
  · intro h n
    rw [meaning,length_initial]
    intro i _ hi
    exact (correct i x n hi).trans (h i)

end TreeMAD

#print axioms TreeMAD.Effective.tree
