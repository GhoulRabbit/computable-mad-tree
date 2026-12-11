import MadMaximal

/-!
# Single-query extraction and coding

The two explicit translations below suffice for the degree-spectrum
claim. They do not require a formal development of the Turing degrees.
-/

namespace TreeMAD
open Nat.Partrec.Code

/-- Binary diagonal noncomputability, with Mathlib's universal enumeration. -/
def DNC (z : RealBits) : Prop :=
  ∀ i, (bif z i then 1 else 0) ∉ eval (machine i) i

theorem dnc_iff (z : RealBits) : DNC z ↔ ∀ s i, Pass z s i := by
  constructor
  · intro hn s i
    constructor
    · intro h
      cases hi : z i with
      | true => rfl
      | false =>
        apply (hn i).elim
        rw [hi]
        exact evaln_sound (of_decide_eq_true h)
    · intro h
      cases hi : z i with
      | false => rfl
      | true =>
        apply (hn i).elim
        rw [hi]
        exact evaln_sound (of_decide_eq_true h)
  · intro h i hi
    obtain ⟨s,hs⟩ := evaln_complete.mp hi
    cases hz : z i with
    | false =>
      rw [hz] at hs
      exact Bool.false_ne_true (hz.symm.trans ((h s i).1 (decide_eq_true hs)))
    | true =>
      rw [hz] at hs
      exact Bool.false_ne_true (((h s i).2 (decide_eq_true hs)).symm.trans hz)

def ReadsDNC (x : RealBits) : Prop :=
  ∃ q : ℕ → ℕ, Primrec q ∧ ∃ h : Bool, DNC fun i => x (q i) ^^ h

theorem read_dnc {x : RealBits} (hf : Forest x) (hc : ¬Computable x) :
    ReadsDNC x := by
  have rowCase (h : Bool) (hb : Branch h x) : ReadsDNC x := by
    rcases at_exit x with ⟨e,he⟩ | he
    · obtain ⟨label,sel⟩ := hb.2 e he
      by_cases good : ∀ n, occupied x n = rowBit e n
      · have eq : x = chosen e h := by
          apply ext
          intro n
          have kn := sel.data good n
          exact ⟨kn.1,kn.2, (label n).1.trans (flag_chosen _ _ _).symm,
            (label n).2.trans (tape_chosen _ _ _).symm⟩
        exact (hc (eq.symm ▸ computable_chosen e h)).elim
      obtain ⟨n,hn⟩ := not_forall.mp good
      have row : ¬Row e n := by
        intro hr
        obtain ⟨s,hs⟩ := (row_iff _ _).mp hr
        exact hn ((sel.insist n s hs).trans (rowBit_iff.mpr hr).symm)
      have off := Bool.eq_false_iff.mpr (mt rowBit_iff.mp row)
      have occ : occupied x n = true := by
        cases hu : occupied x n with
        | true => rfl
        | false => exact (hn (hu.trans off.symm)).elim
      have p : Primrec (index e n) :=
        ppair.comp (Primrec.const e) (ppair.comp (Primrec.const n) Primrec.id)
      refine ⟨_,p4add p 1,h,(dnc_iff (stored e h x n)).mpr ?_⟩
      intro s i
      exact sel.delay n s i occ (Bool.eq_false_iff.mpr fun a =>
        row ((row_iff _ _).mpr ⟨s,a⟩))
    · refine ⟨_,p4add Primrec.id 3,false,?_⟩
      have ht := (dnc_iff (tape x)).mpr fun s i => hb.1 s i (he s)
      simpa [tape] using ht
  rcases hf with h | h | h
  · exact (hc (h.symm ▸ computable_tag)).elim
  · exact rowCase false h
  · exact rowCase true h

def carrier (d z : RealBits) := pack d (fun _ => false) (fun _ => true) z

theorem realize {z : RealBits} (hz : DNC z) (d : RealBits) :
    Forest (carrier d z) ∧ leftBit (carrier d z) = d ∧ tape (carrier d z) = z := by
  refine ⟨Or.inr (Or.inl ⟨?_,?_⟩), ?_, ?_⟩
  · intro s i _
    simpa [Pass,carrier] using (dnc_iff z).mp hz s i
  · intro e he
    simp [Exit,carrier] at he
  · funext i; simp [carrier]
  · funext i; simp [carrier]

theorem no_decider {x : RealBits} (h : ReadsDNC x) : ¬Computable x := by
  obtain ⟨q,hq,b,hb⟩ := h
  intro hx
  have h1 := (Primrec.dom_bool (fun v => v ^^ b)).to_comp.comp (hx.comp hq.to_comp)
  exact diagonal h1 ((dnc_iff _).mp hb)

end TreeMAD

#print axioms TreeMAD.dnc_iff
#print axioms TreeMAD.read_dnc
#print axioms TreeMAD.realize
#print axioms TreeMAD.no_decider
