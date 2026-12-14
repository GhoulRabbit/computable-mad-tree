import MadObstruction

/-!
# Comparison with the ideal in the paper

The formulation with finite sets of paths is equivalent to using tuples.
The full and empty trees at the end illustrate the roles of the hypotheses.
-/
namespace Missed

theorem inIdeal_iff {T : Tree} {B : Set ℕ} :
    InIdeal T B ↔ ∃ F : Finset Row, (∀ x ∈ F, Path T x) ∧
      {a ∈ B | ¬ ∃ x ∈ F, x a = true}.Finite := by
  classical
  constructor
  · rintro ⟨r,X,b,hx,hb⟩
    let F := Finset.univ.image X
    refine ⟨F,?_,?_⟩
    · intro x h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact hx i
    · apply (Finset.finite_toSet (Finset.range b)).subset
      rintro a ⟨ha,miss⟩
      apply Finset.mem_range.mpr
      by_contra! z
      obtain ⟨i,hi⟩ := hb a ha z
      exact miss ⟨X i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,hi⟩
  · rintro ⟨F,hpath,err⟩
    obtain ⟨m,hm⟩ := err.bddAbove
    refine ⟨F.toList.length,F.toList.get,m+1,?_,?_⟩
    · intro i
      exact hpath _ (Finset.mem_toList.mp (List.get_mem _ i))
    · intro a ha above
      by_contra! h
      have z : a ≤ m := by
        apply hm
        refine ⟨ha,?_⟩
        rintro ⟨x,hx,hit⟩
        obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hx)
        simp [h i] at hit
      exact Nat.not_lt_of_ge z above

theorem no_cofinite_iff (T : Tree) : NoCofiniteCover T ↔ ¬ InIdeal T Set.univ := by
  constructor
  · rintro h ⟨r,X,b,hx,hb⟩
    obtain ⟨a,ba,miss⟩ := h r X hx b
    obtain ⟨i,hi⟩ := hb a trivial ba
    simp [miss i] at hi
  · intro h r X hx k
    by_contra! c
    apply h
    refine ⟨r,X,k,hx,fun a _ ha => ?_⟩
    simpa using c a ha

/-- The bound from the construction also has the minimum form of the paper. -/
theorem min_bound {T : Tree} {N : ℕ → ℕ} {s : Finset ℕ} (hs : Family T N s) :
    s.card ≤ major N (s.min' hs.1) :=
  (family_bound hs).2 _ (Finset.min'_mem _ _)

/-- The family of all paths contains the full set, ruling out positivity
for any family of nonempty tests. -/
theorem full_tree_check (H : Finset ℕ → Prop) (h : ∀ s, H s → s.Nonempty) :
    ¬ Positive (fun _ => true) H := by
  intro pos
  have full : InIdeal (fun _ => true) Set.univ :=
    ⟨1,fun _ _ => true,0,fun _ _ => rfl,fun _ _ _ => ⟨0,rfl⟩⟩
  obtain ⟨s,hs,avoid⟩ := pos _ full
  obtain ⟨a,ha⟩ := h s hs
  exact avoid a ha trivial

theorem empty_tree_check : ¬ ∃ x, Path (fun _ => false) x := by
  rintro ⟨x,hx⟩
  exact Bool.noConfusion (hx 0)

end Missed

#print axioms Missed.inIdeal_iff
#print axioms Missed.no_cofinite_iff
#print axioms Missed.min_bound
#print axioms Missed.full_tree_check
#print axioms Missed.empty_tree_check
