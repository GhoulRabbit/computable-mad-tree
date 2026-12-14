import MadTestFamily

/-!
# The finite-test obstruction for any nonempty computable tree with no cofinite cover
The parameter b absorbs an arbitrary finite set of errors. No member of a
tuple is required to be computable. In the proof, padding uses a single
path with no choice of a computable path.
-/
namespace Missed

/-- A subset of a union of finitely many paths and an initial segment. -/
def InIdeal (T : Tree) (B : Set ℕ) : Prop :=
  ∃ (r : ℕ) (X : Fin r → Row) (b : ℕ), (∀ i, Path T (X i)) ∧
    ∀ a ∈ B, b ≤ a → ∃ i, X i a = true

def Decides (d : List ℕ → Bool) (H : Finset ℕ → Prop) : Prop :=
  ∀ l, d l = true ↔ H l.toFinset

def Positive (T : Tree) (H : Finset ℕ → Prop) : Prop :=
  ∀ B, InIdeal T B → ∃ s, H s ∧ ∀ a ∈ s, a ∉ B

def FewSubsets (T : Tree) (H : Finset ℕ → Prop) : Prop :=
  ∀ B, InIdeal T B → {s : Finset ℕ | H s ∧ (↑s : Set ℕ) ⊆ B}.Finite

section
variable {T : Tree} {N : ℕ → ℕ}

theorem pad_paths (hp : ∃ x, Path T x) {r k : ℕ} (hk : r ≤ k)
    {X : Fin r → Row} (hx : ∀ i, Path T (X i)) :
    ∃ Y : Fin k → Row, (∀ i, Path T (Y i)) ∧ ∀ i, Y (Fin.castLE hk i) = X i := by
  obtain ⟨z,hz⟩ := hp
  let Y : Fin k → Row := fun i => if h : i.val < r then X ⟨i.val,h⟩ else z
  refine ⟨Y,?_,?_⟩
  · intro i
    unfold Y
    split
    · exact hx _
    · exact hz
  · intro i
    simp [Y,i.isLt]

theorem positive_family (hp : ∃ x, Path T x) (hc : ∀ k, Cert T k (N k)) :
    Positive T (Family T N) := by
  rintro B ⟨r,X,b,hx,hb⟩
  let k := max r b
  obtain ⟨Y,hy,extendsX⟩ := pad_paths hp (show r ≤ k from le_max_left _ _) hx
  obtain ⟨s,hbounds,hard,avoid⟩ := remainder (hc k) Y hy
  obtain ⟨a,ha,_⟩ := hard Y (fun i => hy i _)
  refine ⟨s,⟨⟨a,ha⟩,k,hbounds,hard⟩,?_⟩
  intro u hu inB
  have bu : b ≤ u := le_trans (le_max_right _ _) (hbounds u hu).1
  obtain ⟨i,hit⟩ := hb u inB bu
  have miss := avoid u hu (Fin.castLE (show r ≤ k from le_max_left _ _) i)
  rw [extendsX i,hit] at miss
  exact Bool.noConfusion miss

theorem few_subsets (hp : ∃ x, Path T x) : FewSubsets T (Family T N) := by
  rintro B ⟨r,X,b,hx,hb⟩
  let m := max r b
  let S := (Finset.range (major N m)).powerset
  apply (Finset.finite_toSet S).subset
  rintro s ⟨⟨_,k,hbounds,hard⟩,hs⟩
  have early : k ≤ m := by
    by_contra! late
    have hk : r ≤ k := le_trans (le_max_left _ _) late.le
    obtain ⟨Y,hy,extendsX⟩ := pad_paths hp hk hx
    obtain ⟨a,ha,avoid⟩ := hard Y (fun i => hy i _)
    have ba : b ≤ a := le_trans (le_trans (le_max_right _ _) late.le) (hbounds a ha).1
    obtain ⟨i,hit⟩ := hb a (hs ha) ba
    have miss := avoid (Fin.castLE hk i)
    rw [extendsX i,hit] at miss
    exact Bool.noConfusion miss
  apply Finset.mem_powerset.mpr
  intro a ha
  exact Finset.mem_range.mpr (lt_of_lt_of_le (hbounds a ha).2 ((major_bound N m).2 _ early))

/-- First assertion of the obstruction theorem, with the size bound at
every element of every accepted set. The same single decider serves all B. -/
theorem finite_test_obstruction (hc : Computable T) (ht : ClosedUnderPrefix T)
    (hp : ∃ x, Path T x) (hmiss : NoCofiniteCover T) :
    ∃ (g : ℕ → ℕ) (H : Finset ℕ → Prop) (d : List ℕ → Bool),
      Computable g ∧ (∀ n, 0 < g n) ∧ Computable d ∧ Decides d H ∧
      (∀ s, H s → s.Nonempty ∧ ∀ a ∈ s, s.card ≤ g a) ∧
      Positive T H ∧ FewSubsets T H := by
  obtain ⟨N,cn,hn⟩ := computable_levels ht hmiss hc
  exact ⟨major N,Family T N,accepts T N,major_comp cn,fun n => (major_bound N n).1,
    accepts_comp hc cn,accepts_iff T N,fun _ hs => family_bound hs,
    positive_family hp hn,few_subsets hp⟩

end
end Missed

#print axioms Missed.positive_family
#print axioms Missed.few_subsets
#print axioms Missed.finite_test_obstruction
