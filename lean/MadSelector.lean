import MadBits

/-!
# Isolating the intended computable paths
-/

namespace TreeMAD

structure Select (e : ℕ) (h : Bool) (x : RealBits) : Prop where
  exclusive : ∀ n, leftBit x n = true → rightBit x n = false
  insist : ∀ n s, announced e n s = true → occupied x n = true
  ordinary : ∀ n, occupied x n = true → Col n ≠ e → rightBit x n = h
  empty : ∀ n i, occupied x n = false → stored e h x n i = false
  freeze : ∀ n s i, fresh e n s = true → stored e h x n i = approxBit s i
  delay : ∀ n s i, occupied x n = true → announced e n s = false →
    Pass (stored e h x n) s i

theorem chosen_select (e : ℕ) (h : Bool) : Select e h (chosen e h) where
  exclusive := by
    intro n
    simp only [left_chosen,right_chosen]
    cases rowBit e n <;> cases orientation e h n <;> simp
  insist := by
    intro n s ha
    rw [occupied_chosen]
    exact rowBit_iff.mpr ((row_iff _ _).mpr ⟨s,ha⟩)
  ordinary := by
    intro n ho hn
    rw [occupied_chosen] at ho
    simp [right_chosen,ho,orientation,hn]
  empty := by
    intro n i ho
    rw [occupied_chosen] at ho
    simp [record,ho]
  freeze := by
    intro n s i hs
    have hn := (row_iff e n).mpr ⟨s,((fresh_spec _ _ _).mp hs).1⟩
    rw [stored_chosen,record,rowBit_iff.mpr hn,Bool.true_and,eq_entry hs]
  delay := by
    intro n s i ho ha
    rw [occupied_chosen] at ho
    have hn := rowBit_iff.mp ho
    have le : s ≤ entry e n := by
      by_contra hgt
      exact Bool.false_ne_true (ha.symm.trans (ann_mono (le_of_not_ge hgt) (entry_ann hn)))
    have hh := approx_pass le i
    simpa only [Pass,stored_chosen,record,ho,Bool.true_and] using hh

theorem Select.no_extra {e : ℕ} {h : Bool} {x : RealBits} (sel : Select e h x)
    (hx : Computable x) (n : ℕ) : occupied x n = rowBit e n := by
  rw [Bool.eq_iff_iff,rowBit_iff,row_iff]
  constructor
  · intro ho
    by_contra hn
    apply diagonal (computable_stored hx e h n)
    exact fun s i => sel.delay n s i ho (Bool.eq_false_iff.mpr fun hs => hn ⟨s,hs⟩)
  · rintro ⟨s,hs⟩
    exact sel.insist n s hs

theorem Select.column {e : ℕ} {h : Bool} {x : RealBits} (sel : Select e h x)
    (honest : ∀ n, occupied x n = rowBit e n) (n i : ℕ) :
    stored e h x n i = record e n i := by
  cases hn : rowBit e n with
  | false => simpa [record,hn] using sel.empty n i ((honest n).trans hn)
  | true =>
    simpa [record,hn] using sel.freeze n (entry e n) i (entry_fresh (rowBit_iff.mp hn))

theorem Select.data {e : ℕ} {h : Bool} {x : RealBits} (sel : Select e h x)
    (honest : ∀ n, occupied x n = rowBit e n) (m : ℕ) :
    leftBit x m = leftBit (chosen e h) m ∧ rightBit x m = rightBit (chosen e h) m := by
  have ho : occupied x m = true → rightBit x m = orientation e h m := by
    intro hocc
    by_cases hm : Col m = e
    · have eq := sel.column honest (Col (Slot m)) (Slot (Slot m))
      rw [stored,index_recover hm] at eq
      simp [orientation,hm,← eq,Bool.xor_assoc]
    · simpa [orientation,hm] using sel.ordinary m hocc hm
  rw [left_chosen,right_chosen,← honest m]
  have hat := sel.exclusive m
  simp only [occupied] at ho ⊢
  cases hl : leftBit x m <;> cases hr : rightBit x m <;>
    simp [hl,hr] at hat ho ⊢ <;> simp_all

def Exit (x : RealBits) (e : ℕ) : Prop :=
  flag x e = false ∧ (e = 0 ∨ flag x (e-1) = true)

theorem at_exit (x : RealBits) : (∃ e, Exit x e) ∨ ∀ e, flag x e = true := by
  by_cases hx : ∃ n, flag x n = false
  · left
    let k := Nat.find hx
    refine ⟨k,Nat.find_spec hx,?_⟩
    by_cases hk : k = 0
    · exact Or.inl hk
    · right
      have hh := Nat.find_min hx (show k-1 < k by omega)
      cases hf : flag x (k-1) with
      | true => rfl
      | false => exact (hh hf).elim
  · right
    intro e
    cases hf : flag x e with
    | true => rfl
    | false => exact (hx ⟨e,hf⟩).elim

theorem chosen_exit {e k : ℕ} {h : Bool} (hx : Exit (chosen e h) k) : k = e := by
  simp [Exit,mark] at hx
  omega

def Branch (h : Bool) (x : RealBits) : Prop :=
  (∀ s i, flag x s = true → Pass (tape x) s i) ∧
  (∀ e, Exit x e → (∀ n, flag x n = mark e n ∧ tape x n = approxBit e n) ∧ Select e h x)

theorem chosen_branch (e : ℕ) (h : Bool) : Branch h (chosen e h) := by
  constructor
  · intro s i hf
    simp [mark] at hf
    simpa only [Pass,tape_chosen] using approx_pass (Nat.le_of_lt hf) i
  · intro k hx
    rw [chosen_exit hx]
    exact ⟨fun n => ⟨flag_chosen _ _ _,tape_chosen _ _ _⟩,chosen_select e h⟩

theorem branch_classify {h : Bool} {x : RealBits} (sel : Branch h x)
    (hx : Computable x) : ∃ e, x = chosen e h := by
  rcases at_exit x with ⟨e,he⟩ | hn
  · obtain ⟨lab,data⟩ := sel.2 e he
    refine ⟨e,ext fun n => ?_⟩
    have hm := data.data (data.no_extra hx) n
    exact ⟨hm.1,hm.2,(lab n).1.trans (flag_chosen _ _ _).symm,
      (lab n).2.trans (tape_chosen _ _ _).symm⟩
  · exact (diagonal (computable_tape hx) (fun s i => sel.1 s i (hn s))).elim

def Forest (x : RealBits) := x = tagPath ∨ Branch false x ∨ Branch true x
def Intended (x : RealBits) := x = tagPath ∨ ∃ e h, x = chosen e h

theorem forest_classify (x : RealBits) : Forest x ∧ Computable x ↔ Intended x := by
  constructor
  · rintro ⟨h | h | h,hx⟩
    · exact Or.inl h
    · obtain ⟨e,he⟩ := branch_classify h hx
      exact Or.inr ⟨e,false,he⟩
    · obtain ⟨e,he⟩ := branch_classify h hx
      exact Or.inr ⟨e,true,he⟩
  · rintro (rfl|⟨e,h,rfl⟩)
    · exact ⟨Or.inl rfl,computable_tag⟩
    · refine ⟨Or.inr ?_,computable_chosen e h⟩
      cases h
      · exact Or.inl (chosen_branch _ _)
      · exact Or.inr (chosen_branch _ _)

end TreeMAD

#print axioms TreeMAD.forest_classify
#print axioms TreeMAD.chosen_branch
