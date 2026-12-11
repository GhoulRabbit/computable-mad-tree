import Mathlib.Computability.PartrecCode

/-!
# Finite tests and effective diagonal avoidance

All references to computability use Mathlib's program codes, with no
assumption about an oracle or about a maximal almost disjoint family.
-/

namespace TreeMAD

open Nat.Partrec.Code

abbrev RealBits := ℕ → Bool
abbrev Col (n : ℕ) := (Nat.unpair n).1
abbrev Slot (n : ℕ) := (Nat.unpair n).2

def Large (P : ℕ → Prop) : Prop := ∀ k, ∃ x, k ≤ x ∧ P x
def Small (P : ℕ → Prop) : Prop := ∃ k, ∀ x, k ≤ x → ¬P x

theorem not_large {P : ℕ → Prop} : ¬Large P ↔ Small P := by
  simp [Large, Small, not_forall]

theorem Large.mono {P Q : ℕ → Prop} (h : Large P) (imp : ∀ n, P n → Q n) : Large Q := by
  intro k
  obtain ⟨x, h1, h2⟩ := h k
  exact ⟨x, h1, imp x h2⟩

theorem Large.split {P Q : ℕ → Prop} (h : Large fun n => P n ∨ Q n) :
    Large P ∨ Large Q := by
  by_cases p : Large P
  · exact Or.inl p
  obtain ⟨k, hk⟩ := not_large.mp p
  refine Or.inr fun b => ?_
  obtain ⟨x, h1, h2⟩ := h (max k b)
  exact ⟨x, le_trans (le_max_right _ _) h1, h2.resolve_left (hk x (by omega))⟩

theorem Small.mono {P Q : ℕ → Prop} (h : Small P) (imp : ∀ n, Q n → P n) : Small Q := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, fun x le hx => hk x le (imp x hx)⟩

theorem Small.union {P Q : ℕ → Prop} (p : Small P) (q : Small Q) :
    Small fun n => P n ∨ Q n := by
  exact not_large.mp fun h => h.split.elim (not_large.mpr p) (not_large.mpr q)

theorem Small.bounded {P : ℕ → ℕ → Prop} (n : ℕ) (h : ∀ i, Small (P i)) :
    Small fun x => ∃ i ≤ n, P i x := by
  induction n with
  | zero => simpa using h 0
  | succ n ih =>
    apply (ih.union (h (n+1))).mono
    rintro x ⟨i, hi, hx⟩
    rcases (Nat.le_succ_iff.mp hi) with h1|h1
    · exact Or.inl ⟨i, h1, hx⟩
    · subst i; exact Or.inr hx

section Algorithms

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem pcol : Primrec Col := Primrec.fst.comp Primrec.unpair
theorem pslot : Primrec Slot := Primrec.snd.comp Primrec.unpair
theorem ppair : Primrec₂ Nat.pair := Primrec₂.natPair

theorem pEq [DecidableEq β] {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => decide (f a = g a) := Primrec.eq.comp hf hg
theorem pLe {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => decide (f a ≤ g a) := Primrec.nat_le.comp hf hg
theorem pLt {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => decide (f a < g a) := Primrec.nat_lt.comp hf hg

theorem pAny {l : α → List β} {test : α × β → Bool}
    (hl : Primrec l) (ht : Primrec test) :
    Primrec fun a => (l a).any fun b => test (a,b) := by
  let step : α → β × Bool → Bool := fun a p => test (a,p.1) || p.2
  have hs : Primrec₂ step :=
    Primrec₂.mk (Primrec.or.comp (ht.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd))
  apply (Primrec.list_foldr hl (Primrec.const false) hs).of_eq
  intro a
  induction l a with
  | nil => rfl
  | cons b t ih => simp only [List.foldr_cons, List.any_cons, ih]; rfl

theorem pAll {l : α → List β} {test : α × β → Bool}
    (hl : Primrec l) (ht : Primrec test) :
    Primrec fun a => (l a).all fun b => test (a,b) := by
  let step : α → β × Bool → Bool := fun a p => test (a,p.1) && p.2
  have hs : Primrec₂ step :=
    Primrec₂.mk (Primrec.and.comp (ht.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd))
  apply (Primrec.list_foldr hl (Primrec.const true) hs).of_eq
  intro a
  induction l a with
  | nil => rfl
  | cons b t ih => simp only [List.foldr_cons, List.all_cons, ih]; rfl

/-- A total search, supplied with a proof that every possible output is right. -/
theorem searchTotal {g : α → β} {f : α × ℕ → Option β} (hf : Computable f)
    (exists_out : ∀ a, ∃ n, f (a,n) = some (g a))
    (only_out : ∀ a n b, f (a,n) = some b → b = g a) : Computable g := by
  apply (Partrec.rfindOpt hf.to₂).of_eq_tot
  intro a
  have hd : (Nat.rfindOpt fun n => f (a,n)).Dom := by
    obtain ⟨n, hn⟩ := exists_out a
    exact Nat.rfindOpt_dom.mpr ⟨n,g a,hn⟩
  have out := Part.get_mem hd
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec out
  exact (only_out a n _ hn) ▸ out

/-- Bounded predicates on natural numbers are primitive recursive. -/
theorem prim_small {p : ℕ → Bool} (hp : Small fun n => p n = true) : Primrec p := by
  obtain ⟨k, hk⟩ := hp
  let t := (List.range k).map p
  apply ((Primrec.list_getD false).comp (Primrec.const t) Primrec.id).of_eq
  intro n
  by_cases lt : n < k
  · simp [t, List.getD, List.getElem?_eq_getElem, lt]
  · have he := Bool.eq_false_iff.mpr (hk n (by omega))
    simp [t, List.getD, List.getElem?_eq_none, Nat.le_of_not_gt lt, he]

end Algorithms

def machine (e : ℕ) := Denumerable.ofNat Nat.Partrec.Code e

def seen (s e x b : ℕ) : Bool := decide (evaln s (machine e) x = some b)

theorem pSeen {α : Type} [Primcodable α] {s e x b : α → ℕ}
    (hs : Primrec s) (he : Primrec e) (hx : Primrec x) (hb : Primrec b) :
    Primrec fun a => seen (s a) (e a) (x a) (b a) := by
  exact pEq (evaln_prim.comp ((hs.pair ((Primrec.ofNat _).comp he)).pair hx))
    (Primrec.option_some.comp hb)

theorem seen_mono {s t e x b : ℕ} (le : s ≤ t) (h : seen s e x b = true) :
    seen t e x b = true := by
  simp only [seen, decide_eq_true_eq] at h ⊢
  exact evaln_mono le h

theorem seen_unique {s t e x b c : ℕ} (h : seen s e x b = true)
    (k : seen t e x c = true) : b = c := by
  have h' := seen_mono (Nat.le_max_left s t) h
  have k' := seen_mono (Nat.le_max_right s t) k
  simp only [seen, decide_eq_true_eq] at h' k'
  exact Option.some.inj (h'.symm.trans k')

theorem program {p : RealBits} (hp : Computable p) :
    ∃ e, ∀ x b, (∃ s, seen s e x b = true) ↔ b = (bif p x then 1 else 0) := by
  have hf : Computable (fun x => bif p x then (1:ℕ) else 0) :=
    hp.cond (Computable.const _) (Computable.const _)
  obtain ⟨c,hc⟩ := exists_code.mp (Partrec.nat_iff.mp hf.partrec)
  refine ⟨Encodable.encode c, fun x b => ?_⟩
  simp only [seen, decide_eq_true_eq, machine, Denumerable.ofNat_encode]
  change (∃ s, b ∈ evaln s c x) ↔ _
  rw [← evaln_complete, hc]
  exact Part.mem_some_iff

/-- Finite diagonal approximants.  Zero output forces a one, and conversely. -/
def approxBit (s i : ℕ) := seen s i i 0

def Pass (z : RealBits) (s i : ℕ) : Prop :=
  (seen s i i 0 = true → z i = true) ∧ (seen s i i 1 = true → z i = false)

theorem approx_pass {s t : ℕ} (h : s ≤ t) (i : ℕ) : Pass (approxBit t) s i := by
  refine ⟨seen_mono h, fun h1 => Bool.eq_false_iff.mpr fun h0 => ?_⟩
  exact Nat.zero_ne_one (seen_unique h0 h1)

theorem diagonal {z : RealBits} (hz : Computable z) (h : ∀ s i, Pass z s i) : False := by
  obtain ⟨e, he⟩ := program hz
  obtain ⟨s,hs⟩ := (he e _).mpr rfl
  cases hc : z e with
  | false =>
    rw [hc] at hs
    exact Bool.false_ne_true (hc.symm.trans ((h s e).1 hs))
  | true =>
    rw [hc] at hs
    exact Bool.false_ne_true (((h s e).2 hs).symm.trans hc)

end TreeMAD

#print axioms TreeMAD.program
#print axioms TreeMAD.diagonal
