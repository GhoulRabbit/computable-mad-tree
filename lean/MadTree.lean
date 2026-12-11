import MadSpectrum
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# A computable tree with a maximal almost disjoint computable part

A set is represented by its Boolean characteristic sequence. The use of
Set.Infinite, Set.Finite, Computable and REPred in the final statement
is literal. The tree is primitive recursive, including prefix closure.
-/

namespace TreeMAD

def support (x : RealBits) : Set ℕ := {n | x n = true}

def Tree.recursivePaths (T : Tree) : Set RealBits := {x | T.Path x ∧ Computable x}

theorem large_iff (P : ℕ → Prop) : Large P ↔ Set.Infinite {n | P n} := by
  constructor
  · intro h
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨b,hb,hp⟩ := h (a+1)
    exact ⟨b,hp,hb⟩
  · intro h a
    obtain ⟨b,hp,hb⟩ := h.exists_gt a
    exact ⟨b,le_of_lt hb,hp⟩

theorem finite_of_small {P : ℕ → Prop} (h : Small P) : Set.Finite {n | P n} := by
  obtain ⟨k,hk⟩ := h
  apply (Set.finite_lt_nat k).subset
  exact fun n hn => Nat.lt_of_not_ge fun hle => hk n hle hn

/-- The strengthened main theorem, with c.e. test sets and explicit
single-query reductions in both directions of the spectrum argument. -/
theorem strong_tree :
    ∃ T : Tree,
      T.recursivePaths.Infinite ∧
      (∀ x ∈ T.recursivePaths, (support x).Infinite) ∧
      (∀ x ∈ T.recursivePaths, ∀ y ∈ T.recursivePaths, x ≠ y →
        (support x ∩ support y).Finite) ∧
      (∀ R : Set ℕ, REPred (fun n => n ∈ R) → R.Infinite →
        ∃ x ∈ T.recursivePaths, (R ∩ support x).Infinite) ∧
      (∀ x, T.Path x → ¬Computable x → ReadsDNC x) ∧
      (∀ d z, DNC z → T.Path (carrier d z) ∧
        leftBit (carrier d z) = d ∧ tape (carrier d z) = z) := by
  obtain ⟨T,hT⟩ := forest_tree
  have identified (x : RealBits) : x ∈ T.recursivePaths ↔ Intended x := by
    change (T.Path x ∧ Computable x) ↔ Intended x
    rw [hT,forest_classify]
  refine ⟨T,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨f,hf,h⟩ := intended_infinite
    exact (Set.infinite_range_of_injective hf).mono
      (Set.range_subset_iff.mpr fun n => (identified _).mpr (h n))
  · intro x hx
    exact (large_iff (Hit x)).mp (intended_large ((identified _).mp hx))
  · intro x hx y hy hne
    exact finite_of_small (intended_apart ((identified _).mp hx) ((identified _).mp hy) hne)
  · intro R hR hinf
    obtain ⟨x,hx,h⟩ := intended_maximal hR ((large_iff _).mpr hinf)
    exact ⟨x,(identified _).mpr hx,(large_iff _).mp h⟩
  · exact fun x hx => read_dnc ((hT x).mp hx)
  · intro d z hz
    obtain ⟨h,h1,h2⟩ := realize hz d
    exact ⟨(hT _).mpr h,h1,h2⟩

/-- McDonald Question 5.3, in the MAD formulation of Nies Problem 2.3. -/
theorem McDonaldNies :
    ∃ T : Tree,
      Computable T.ok ∧
      T.recursivePaths.Infinite ∧
      (∀ x ∈ T.recursivePaths, (support x).Infinite) ∧
      (∀ x ∈ T.recursivePaths, ∀ y ∈ T.recursivePaths, x ≠ y →
        (support x ∩ support y).Finite) ∧
      (∀ R : Set ℕ, ComputablePred (fun n => n ∈ R) → R.Infinite →
        ∃ x ∈ T.recursivePaths, (R ∩ support x).Infinite) := by
  obtain ⟨T,hinf,large,ad,maximal,_⟩ := strong_tree
  exact ⟨T,T.primitive.to_comp,hinf,large,ad, fun R hR => maximal R hR.to_re⟩

end TreeMAD

#print axioms TreeMAD.strong_tree
#print axioms TreeMAD.McDonaldNies
