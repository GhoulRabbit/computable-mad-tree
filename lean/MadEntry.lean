import MadRows

/-!
# Individual decision algorithms and the first stage of entry

The split between bounded and unbounded extra entries is made separately
for each row. In contrast, all the finite stage relations are uniform.
-/

namespace TreeMAD

open scoped Classical

def listed (s e x : ℕ) : Bool :=
  (logbook s).any (fun p => decide (p = (e,x)))

def announced (e x s : ℕ) : Bool := decide (Col x = e) || listed s e x

theorem pListed {α : Type} [Primcodable α] {s e x : α → ℕ}
    (hs : Primrec s) (he : Primrec e) (hx : Primrec x) :
    Primrec fun a => listed (s a) (e a) (x a) :=
  pAny (pBook.comp hs) (pEq Primrec.snd ((he.pair hx).comp Primrec.fst))

theorem pAnn {α : Type} [Primcodable α] {s e x : α → ℕ}
    (he : Primrec e) (hx : Primrec x) (hs : Primrec s) :
    Primrec fun a => announced (e a) (x a) (s a) :=
  Primrec.or.comp (pEq (pcol.comp hx) he) (pListed hs he hx)

theorem listed_iff (s e x : ℕ) : listed s e x = true ↔ (e,x) ∈ logbook s := by
  simp [listed,List.any_eq_true]

theorem ann_iff (e x s : ℕ) : announced e x s = true ↔ Col x = e ∨ (e,x) ∈ logbook s := by
  simp [announced,listed_iff]

theorem ann_mono {e x s t : ℕ} (le : s ≤ t) (h : announced e x s = true) :
    announced e x t = true := by
  rw [ann_iff] at h ⊢
  rcases h with h | h
  · exact Or.inl h
  · obtain ⟨u,hu,hc⟩ := (mem_iff s e x).mp h
    exact Or.inr (earlier hc (lt_of_lt_of_le hu le))

theorem row_iff (e x : ℕ) : Row e x ↔ ∃ s, announced e x s = true := by
  constructor
  · rintro (h | ⟨s,h⟩)
    · exact ⟨0, (ann_iff e x _).mpr (Or.inl h)⟩
    · exact ⟨s+1, (ann_iff e x _).mpr (Or.inr (earlier h (by omega)))⟩
  · rintro ⟨s,h⟩
    exact ((ann_iff e x s).mp h).imp_right Extra.of_mem

noncomputable def extraBit (e : ℕ) : RealBits := fun x => decide (Extra e x)
noncomputable def rowBit (e : ℕ) : RealBits := fun x => decide (Row e x)

@[simp] theorem extraBit_iff {e x : ℕ} : extraBit e x = true ↔ Extra e x := by
  simp [extraBit]

@[simp] theorem rowBit_iff {e x : ℕ} : rowBit e x = true ↔ Row e x := by
  simp [rowBit]

theorem stopped {s e x : ℕ} (h : x ≤ high (logbook s) e) : listed s e x = extraBit e x := by
  apply Bool.eq_iff_iff.mpr
  rw [listed_iff,extraBit_iff]
  refine ⟨Extra.of_mem,?_⟩
  rintro ⟨t,ht⟩
  apply earlier ht
  by_contra bad
  have le : s ≤ t := by omega
  have hh : high (logbook s) e ≤ high (logbook t) e := by
    apply high_bound (high_init _ _)
    intro y hy
    obtain ⟨u,hu,hc⟩ := (mem_iff s e y).mp hy
    exact high_member (earlier hc (lt_of_lt_of_le hu le))
  have hgt : high (logbook t) e < x :=
    lt_of_lt_of_le (allow_spec.mp ht.2).2.1 (Nat.unpair_left_le _)
  omega

theorem computable_extra (e : ℕ) : Computable (extraBit e) := by
  by_cases inf : Large (Extra e)
  · let poll : ℕ × ℕ → Option Bool := fun p =>
      bif decide (p.1 ≤ high (logbook p.2) e) then some (listed p.2 e p.1) else none
    have hp : Primrec poll :=
      (pLe Primrec.fst (pHigh.comp (pBook.comp Primrec.snd) (Primrec.const e))).cond
        (Primrec.option_some.comp (pListed Primrec.snd (Primrec.const e) Primrec.fst))
        (Primrec.const none)
    apply searchTotal hp.to_comp
    · intro x
      obtain ⟨y,hy,t,ht⟩ := inf x
      have hm : x ≤ high (logbook (t+1)) e := hy.trans (high_member (earlier ht (by omega)))
      exact ⟨t+1, by simp [poll,hm,stopped hm]⟩
    · intro x s b h
      by_cases hs : x ≤ high (logbook s) e
      · simp [poll,hs] at h
        exact h.symm.trans (stopped hs)
      · simp [poll,hs] at h
  · apply Primrec.to_comp
    apply prim_small
    exact (not_large.mp inf).mono (fun _ hx => extraBit_iff.mp hx)

theorem computable_row (e : ℕ) : Computable (rowBit e) := by
  apply (Primrec.or.to_comp.comp (pEq pcol (Primrec.const e)).to_comp
    (computable_extra e)).of_eq
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [Row]

def fresh (e x s : ℕ) := announced e x s &&
  (decide (s = 0) || !announced e x (s-1))

theorem pFresh {α : Type} [Primcodable α] {e x s : α → ℕ}
    (he : Primrec e) (hx : Primrec x) (hs : Primrec s) :
    Primrec fun a => fresh (e a) (x a) (s a) :=
  Primrec.and.comp (pAnn he hx hs) (Primrec.or.comp (pEq hs (Primrec.const 0))
    (Primrec.not.comp (pAnn he hx (Primrec.nat_sub.comp hs (Primrec.const 1)))))

theorem fresh_spec (e x s : ℕ) : fresh e x s = true ↔
    announced e x s = true ∧ ∀ t < s, announced e x t ≠ true := by
  simp only [fresh, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro (h0 | h) t ht ha
    · omega
    · exact Bool.false_ne_true (h.symm.trans (ann_mono (by omega) ha))
  · intro h
    by_cases h0 : s = 0
    · exact Or.inl h0
    · exact Or.inr (Bool.eq_false_iff.mpr (h (s-1) (by omega)))

noncomputable def entry (e x : ℕ) : ℕ :=
  if h : Row e x then Nat.find ((row_iff e x).mp h) else 0

theorem entry_fresh {e x : ℕ} (h : Row e x) : fresh e x (entry e x) = true := by
  rw [fresh_spec, entry, dif_pos h]
  exact ⟨Nat.find_spec ((row_iff e x).mp h),fun _ lt => Nat.find_min ((row_iff e x).mp h) lt⟩

theorem entry_ann {e x : ℕ} (h : Row e x) : announced e x (entry e x) = true :=
  ((fresh_spec _ _ _).mp (entry_fresh h)).1

theorem eq_entry {e x s : ℕ} (h : fresh e x s = true) : s = entry e x := by
  obtain ⟨a,b⟩ := (fresh_spec _ _ _).mp h
  have hx := (row_iff e x).mpr ⟨s,a⟩
  obtain ⟨a',b'⟩ := (fresh_spec _ _ _).mp (entry_fresh hx)
  exact le_antisymm (le_of_not_gt fun ht => b _ ht a') (le_of_not_gt fun ht => b' _ ht a)

theorem computable_entry (e : ℕ) : Computable (entry e) := by
  let wait : ℕ × ℕ → Option ℕ := fun a =>
    bif rowBit e a.1 then (bif fresh e a.1 a.2 then some a.2 else none) else some 0
  have hw : Computable wait :=
    ((computable_row e).comp Computable.fst).cond
      (((pFresh (Primrec.const e) Primrec.fst Primrec.snd).cond
        (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to_comp)
      (Computable.const (some 0))
  apply searchTotal hw
  · intro x
    by_cases hx : Row e x
    · exact ⟨entry e x, by simp [wait,rowBit_iff.mpr hx,entry_fresh hx]⟩
    · have hn := Bool.eq_false_iff.mpr (mt rowBit_iff.mp hx)
      exact ⟨0, by simp [wait,hn,entry,hx]⟩
  · intro x s b hs
    by_cases hx : Row e x
    · by_cases hf : fresh e x s = true
      · simp [wait,rowBit_iff.mpr hx,hf] at hs
        exact hs.symm.trans (eq_entry hf)
      · simp [wait,rowBit_iff.mpr hx,Bool.eq_false_iff.mpr hf] at hs
    · have hn := Bool.eq_false_iff.mpr (mt rowBit_iff.mp hx)
      simp [wait,hn] at hs
      simpa [entry,hx] using hs.symm

end TreeMAD

#print axioms TreeMAD.pAnn
#print axioms TreeMAD.computable_row
#print axioms TreeMAD.computable_entry
