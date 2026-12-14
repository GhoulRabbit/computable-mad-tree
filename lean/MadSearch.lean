import MadBlocks

/-! Effective bounded searches over a variable alphabet, allowing a computable
rather than a primitive recursive node predicate. -/
namespace Missed

section FiniteSearch
variable {A B : Type} [Primcodable A] [Primcodable B]

theorem c_le : Computable₂ fun a b : ℕ => decide (a ≤ b) :=
  (show Primrec₂ (fun a b : ℕ => decide (a ≤ b)) from Primrec.nat_le).to_comp

theorem c_lt : Computable₂ fun a b : ℕ => decide (a < b) :=
  (show Primrec₂ (fun a b : ℕ => decide (a < b)) from Primrec.nat_lt).to_comp

theorem c_range_all {f : A → ℕ} {p : A → ℕ → Bool}
    (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a => (List.range (f a)).all (p a) := by
  let next := fun a (v : ℕ × Bool) => v.2 && p a v.1
  have hc : Computable₂ next := Computable.to₂ <|
    Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd)
      (hp.comp Computable.fst (Computable.fst.comp Computable.snd))
  refine (Computable.nat_rec hf (Computable.const true) hc).of_eq ?_
  intro a
  generalize f a = n
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
    exact congrArg (fun b => b && p a i) ih

theorem c_all [Inhabited B] {f : A → List B} {p : A → B → Bool}
    (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a => (f a).all (p a) := by
  let atIndex := fun a (i : ℕ) => p a ((f a).getD i default)
  have hc : Computable₂ atIndex := Computable.to₂ <|
    hp.comp Computable.fst ((Primrec.list_getD default).to_comp.comp
      (hf.comp Computable.fst) Computable.snd)
  refine (c_range_all (Computable.list_length.comp hf) hc).of_eq ?_
  intro a
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range, atIndex]
  constructor
  · intro h y hy
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hy
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt] using h i i.isLt
  · intro h i hi
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using
      h ((f a)[i]) (List.getElem_mem hi)

theorem c_any [Inhabited B] {f : A → List B} {p : A → B → Bool}
    (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a => (f a).any (p a) := by
  have neg : Computable₂ (fun a b => !(p a b)) :=
    Computable.to₂ (Primrec.not.to_comp.comp (hp.comp Computable.fst Computable.snd))
  refine (Primrec.not.to_comp.comp (c_all hf neg)).of_eq ?_
  intro a
  apply Bool.eq_iff_iff.mpr
  simp [List.all_eq_true, List.any_eq_true]

def tuples (l : List B) (n : ℕ) : List (List B) :=
  Nat.rec [[]] (fun _ t => l.flatMap fun x => t.map (List.cons x)) n

theorem tuples_prim : Primrec₂ (tuples (B := B)) := by
  let step := fun l (z : ℕ × List (List B)) =>
    (l : List B).flatMap fun x => z.2.map (List.cons x)
  have hc : Primrec₂ step := by
    unfold Primrec₂
    apply Primrec.list_flatMap Primrec.fst
    unfold Primrec₂
    apply Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    exact Primrec.to₂ (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  exact Primrec.nat_rec (Primrec.const [[]]) hc

omit [Primcodable B] in
theorem mem_tuples {l w : List B} {n : ℕ} :
    w ∈ tuples l n ↔ w.length = n ∧ ∀ b ∈ w, b ∈ l := by
  induction n generalizing w with
  | zero => cases w <;> simp [tuples]
  | succ n ih =>
    change w ∈ l.flatMap (fun x => (tuples l n).map (List.cons x)) ↔ _
    cases w <;> simp [List.mem_flatMap, List.mem_map, ih, and_comm, and_left_comm, and_assoc]

/-- A total computable search whenever every input has a witness. -/
theorem c_witness {p : A → ℕ → Bool} (hp : Computable₂ p)
    (ht : ∀ a, ∃ n, p a n = true) :
    ∃ f : A → ℕ, Computable f ∧ ∀ a, p a (f a) = true := by
  have h : ∀ a, ∃ n, n ∈ Nat.rfind (fun i => Part.some (p a i)) := by
    intro a
    obtain ⟨m,hm⟩ := ht a
    obtain ⟨n,hn,_⟩ := Nat.rfind_min' (p := p a) hm
    exact ⟨n,hn⟩
  choose f hf using h
  have hs : Partrec₂ (fun a n => Part.some (p a n)) := hp
  refine ⟨f, (Partrec.rfind hs).of_eq_tot hf, fun a => ?_⟩
  exact (Part.mem_some_iff.mp (Nat.rfind_spec (hf a))).symm

end FiniteSearch
end Missed

#print axioms Missed.c_all
#print axioms Missed.c_any
#print axioms Missed.tuples_prim
#print axioms Missed.c_witness
