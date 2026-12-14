import Mathlib.Computability.PartrecCode
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Finite obstructions for a computable tree

Binary sequences represent subsets of the natural numbers. A row is required to
be a node of the given tree only at the proposed level. Dead ends are allowed.
Taking increasingly long levels will eliminate them by compactness.
-/
namespace Missed
open Set

abbrev Row := ℕ → Bool
abbrev Tree := List Bool → Bool

def pref (x : Row) (n : ℕ) : List Bool :=
  List.ofFn fun i : Fin n => x i

def ClosedUnderPrefix (T : Tree) : Prop :=
  ∀ (x : Row) {m n : ℕ}, m ≤ n → T (pref x n) = true → T (pref x m) = true

def Path (T : Tree) (x : Row) : Prop := ∀ n, T (pref x n) = true

/-- Every tail has a point missed by all the listed paths. -/
def NoCofiniteCover (T : Tree) : Prop :=
  ∀ (r : ℕ) (X : Fin r → Row), (∀ i, Path T (X i)) →
    ∀ k : ℕ, ∃ a, k ≤ a ∧ ∀ i, X i a = false

/-- All rows passing level n miss a common point in [k,n). -/
def Pass (T : Tree) (k n : ℕ) {r : ℕ} (X : Fin r → Row) : Prop :=
  (∀ i, T (pref (X i) n) = true) → ∃ a, k ≤ a ∧ a < n ∧ ∀ i, X i a = false

def Cert (T : Tree) (k n : ℕ) : Prop :=
  ∀ X : Fin (k + k) → Row, Pass T k n X

theorem pass_open (T : Tree) (k n r : ℕ) :
    IsOpen {X : Fin r → Row | Pass T k n X} := by
  let restrict : (Fin r → Row) → (Fin r → Fin n → Bool) :=
    fun X i j => X i j
  have cont : Continuous restrict :=
    continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply (π := fun _ : ℕ => Bool) j.val).comp (continuous_apply i)
  let U : Set (Fin r → Fin n → Bool) := {Y |
    (∀ i, T (List.ofFn (Y i)) = true) → ∃ j : Fin n, k ≤ j.val ∧ ∀ i, Y i j = false}
  have h : {X : Fin r → Row | Pass T k n X} = restrict ⁻¹' U := by
    ext X
    constructor
    · intro good valid
      obtain ⟨a,ha,hn,hh⟩ := good valid
      exact ⟨⟨a,hn⟩,ha,hh⟩
    · intro good valid
      obtain ⟨j,hj,hh⟩ := good valid
      exact ⟨j.val,hj,j.isLt,hh⟩
  rw [h]
  exact (isOpen_discrete U).preimage cont

theorem certificate_exists {T : Tree} (ht : ClosedUnderPrefix T)
    (hmiss : NoCofiniteCover T) (k : ℕ) : ∃ n, Cert T k n := by
  let r := k + k
  let A := Fin r → Row
  let U : ℕ → Set A := fun n => {X | Pass T k n X}
  have cover : (Set.univ : Set A) ⊆ ⋃ n, U n := by
    intro X _
    apply Set.mem_iUnion.mpr
    by_cases h : ∀ i, Path T (X i)
    · obtain ⟨a,hk,ha⟩ := hmiss r X h k
      exact ⟨a+1, fun _ => ⟨a,hk,Nat.lt_succ_self a,ha⟩⟩
    · have bad : ∃ i n, T (pref (X i) n) ≠ true := by
        by_contra! z
        exact h z
      obtain ⟨i,n,hn⟩ := bad
      exact ⟨n, fun ok => (hn (ok i)).elim⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U
    (fun n => pass_open T k n r) cover
  refine ⟨s.sup id, ?_⟩
  intro X ok
  obtain ⟨n,hn,hpass⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ X))
  have le : n ≤ s.sup id := Finset.le_sup (f := id) hn
  obtain ⟨a,hk,ha,hh⟩ := hpass (fun i => ht (X i) le (ok i))
  exact ⟨a,hk,lt_of_lt_of_le ha le,hh⟩

/-- The test must defeat *every* tuple of k nodes at level n. -/
def Hard (T : Tree) (k n : ℕ) (s : Finset ℕ) : Prop :=
  ∀ Y : Fin k → Row, (∀ i, T (pref (Y i) n) = true) →
    ∃ a ∈ s, ∀ i, Y i a = false

theorem remainder {T : Tree} {k n : ℕ} (hc : Cert T k n)
    (X : Fin k → Row) (hx : ∀ i, Path T (X i)) :
    ∃ s : Finset ℕ, (∀ a ∈ s, k ≤ a ∧ a < n) ∧
      Hard T k n s ∧ ∀ a ∈ s, ∀ i, X i a = false := by
  classical
  let s := (Finset.range n).filter fun a => k ≤ a ∧ ∀ i, X i a = false
  refine ⟨s, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨l,h,_⟩ := Finset.mem_filter.mp ha
    exact ⟨h,Finset.mem_range.mp l⟩
  · intro Y hy
    have both : ∀ i, T (pref (Fin.append X Y i) n) = true := by
      intro i
      induction i using Fin.addCases with
      | left j => rw [Fin.append_left]; exact hx j n
      | right j => rw [Fin.append_right]; exact hy j
    obtain ⟨a,l,u,miss⟩ := hc (Fin.append X Y) both
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u,l,?_⟩, ?_⟩
    · intro i
      simpa only [Fin.append_left] using miss (Fin.castAdd k i)
    · intro i
      simpa only [Fin.append_right] using miss (Fin.natAdd k i)
  · intro a ha
    exact (Finset.mem_filter.mp ha).2.2

end Missed

#print axioms Missed.certificate_exists
#print axioms Missed.remainder
