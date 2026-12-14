import MadLevelSearch

/-!
# The computable family
The family is a set of finite sets. Its decider works on arbitrary lists
of naturals, including unsorted lists with repetitions. The bound below
applies at every point of the finite set, in particular at its minimum.
-/
namespace Missed

def Family (T : Tree) (N : ℕ → ℕ) (s : Finset ℕ) : Prop :=
  s.Nonempty ∧ ∃ k, (∀ a ∈ s, k ≤ a ∧ a < N k) ∧ Hard T k (N k) s

def accepts (T : Tree) (N : ℕ → ℕ) (l : List ℕ) : Bool :=
  l.any fun x => (List.range (x+1)).any fun k =>
    (l.all fun a => decide (k ≤ a) && decide (a < N k)) && test T k (N k) 0 l

theorem accepts_comp {T : Tree} {N : ℕ → ℕ} (hT : Computable T) (hN : Computable N) :
    Computable (accepts T N) := by
  unfold accepts
  apply c_any Computable.id
  unfold Computable₂
  apply c_any (Primrec.list_range.to_comp.comp
    (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 1)))
  unfold Computable₂
  apply Primrec.and.to_comp.comp
  · apply c_all (Computable.fst.comp Computable.fst)
    unfold Computable₂
    have k : Computable fun x : ((List ℕ × ℕ) × ℕ) × ℕ => x.1.2 :=
      Computable.snd.comp Computable.fst
    exact Primrec.and.to_comp.comp (c_le.comp k Computable.snd)
      (c_lt.comp Computable.snd (hN.comp k))
  · exact test_comp hT Computable.snd (hN.comp Computable.snd) (Computable.const 0)
      (Computable.fst.comp Computable.fst)

theorem accepts_iff (T : Tree) (N : ℕ → ℕ) (l : List ℕ) :
    accepts T N l = true ↔ Family T N l.toFinset := by
  simp only [accepts, List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨a,ha,k,_,hb,hu⟩
    have v := (test_iff (fun i hi => (hb i hi).2)).mp hu
    refine ⟨⟨a,List.mem_toFinset.mpr ha⟩,k,fun i hi => hb i (List.mem_toFinset.mp hi),?_⟩
    intro X hx
    obtain ⟨i,hi,_,miss⟩ := v X hx
    exact ⟨i,List.mem_toFinset.mpr hi,miss⟩
  · rintro ⟨⟨a,ha⟩,k,hb,hard⟩
    refine ⟨a,List.mem_toFinset.mp ha,k,Nat.lt_succ_of_le (hb a ha).1,
      fun i hi => hb i (List.mem_toFinset.mpr hi),?_⟩
    apply (test_iff (fun i hi => (hb i (List.mem_toFinset.mpr hi)).2)).mpr
    intro X hx
    obtain ⟨i,hi,miss⟩ := hard X hx
    exact ⟨i,List.mem_toFinset.mp hi,Nat.zero_le _,miss⟩

def major (N : ℕ → ℕ) (m : ℕ) : ℕ :=
  Nat.rec (max 1 (N 0)) (fun n prev => max prev (N (n+1))) m

theorem major_comp {N : ℕ → ℕ} (hn : Computable N) : Computable (major N) := by
  let step := fun (_ : ℕ) (v : ℕ × ℕ) => max v.2 (N (v.1+1))
  have hs : Computable₂ step := by
    unfold Computable₂ step
    apply Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
    exact hn.comp (Primrec.nat_add.to_comp.comp
      (Computable.fst.comp Computable.snd) (Computable.const 1))
  exact Computable.nat_rec Computable.id (Computable.const (max 1 (N 0))) hs

theorem major_bound (N : ℕ → ℕ) (m : ℕ) :
    0 < major N m ∧ ∀ k ≤ m, N k ≤ major N m := by
  induction m with
  | zero =>
    change 0 < max 1 (N 0) ∧ ∀ k ≤ 0, N k ≤ max 1 (N 0)
    simp
  | succ m ih =>
    change 0 < max (major N m) (N (m+1)) ∧ ∀ k ≤ m+1, N k ≤ max (major N m) (N (m+1))
    refine ⟨lt_of_lt_of_le ih.1 (le_max_left _ _),?_⟩
    intro k hk
    rcases Nat.eq_or_lt_of_le hk with rfl|hlt
    · exact le_max_right _ _
    · exact le_trans (ih.2 _ (Nat.le_of_lt_succ hlt)) (le_max_left _ _)

theorem family_bound {T : Tree} {N : ℕ → ℕ} {s : Finset ℕ} (hs : Family T N s) :
    s.Nonempty ∧ ∀ a ∈ s, s.card ≤ major N a := by
  refine ⟨hs.1,?_⟩
  obtain ⟨k,hb,_⟩ := hs.2
  intro a ha
  have sub : s ⊆ Finset.range (N k) := fun i hi => Finset.mem_range.mpr (hb i hi).2
  have bound := Finset.card_le_card sub
  rw [Finset.card_range] at bound
  exact le_trans bound ((major_bound N a).2 k (hb a ha).1)

end Missed

#print axioms Missed.accepts_comp
#print axioms Missed.accepts_iff
#print axioms Missed.major_comp
#print axioms Missed.family_bound
