import MadRules
import Mathlib.Computability.Halting

/-!
# Maximality, even for recursively enumerable test sets
-/

namespace TreeMAD

def Hit (x : RealBits) (n : ℕ) := x n = true
def Together (x y : RealBits) (n : ℕ) := Hit x n ∧ Hit y n
def Cross (P : ℕ → Prop) (x : RealBits) (n : ℕ) := P n ∧ Hit x n

theorem tag_large : Large (Hit tagPath) := by
  intro k
  refine ⟨4*k+2,by omega,?_⟩
  change flag tagPath k = true
  simp [tagPath]

theorem chosen_large (e : ℕ) (h : Bool) : Large (Hit (chosen e h)) := by
  intro k
  obtain ⟨x,hx,hr⟩ := row_large e k
  have ho := (occupied_chosen e x h).trans (rowBit_iff.mpr hr)
  rcases Bool.or_eq_true_iff.mp ho with h1|h1
  · exact ⟨4*x,by omega,h1⟩
  · exact ⟨4*x+1,by omega,h1⟩

theorem intended_large {x : RealBits} (hx : Intended x) : Large (Hit x) := by
  rcases hx with rfl|⟨e,h,rfl⟩
  · exact tag_large
  · exact chosen_large e h

theorem chosen_injective : Function.Injective fun e => chosen e false := by
  intro e f h
  have eq (i : ℕ) : i < e ↔ i < f := by
    have he := congrArg (fun x => flag x i) h
    have h1 : mark e i = mark f i := by simpa using he
    simpa [mark] using (Bool.eq_iff_iff.mp h1)
  have eye := eq e
  have fy := eq f
  omega

theorem intended_infinite : ∃ f : ℕ → RealBits, Function.Injective f ∧ ∀ e, Intended (f e) :=
  ⟨_,chosen_injective,fun e => Or.inr ⟨e,false,rfl⟩⟩

theorem tail_data {e i : ℕ} {h : Bool} (hi : 4*e ≤ i) (hx : Hit (chosen e h) i) :
    ∃ n, Row e n ∧ (i = 4*n ∨ i = 4*n+1) := by
  obtain ⟨n,rfl|rfl|rfl|rfl⟩ := four i
  · change leftBit (chosen e h) n = true at hx
    rw [left_chosen,Bool.and_eq_true] at hx
    exact ⟨n,rowBit_iff.mp hx.1,Or.inl rfl⟩
  · change rightBit (chosen e h) n = true at hx
    rw [right_chosen,Bool.and_eq_true] at hx
    exact ⟨n,rowBit_iff.mp hx.1,Or.inr rfl⟩
  · change flag (chosen e h) n = true at hx
    simp [mark] at hx
    omega
  · change tape (chosen e h) n = true at hx
    rw [tape_chosen,approx_off (by omega)] at hx
    contradiction

theorem tag_apart (e : ℕ) (h : Bool) : Small (Together tagPath (chosen e h)) := by
  refine ⟨4*e,?_⟩
  rintro i hi ⟨h1,h2⟩
  obtain ⟨n,_,rfl|rfl⟩ := tail_data hi h2
  · change leftBit tagPath n = true at h1
    simp [tagPath] at h1
  · change rightBit tagPath n = true at h1
    simp [tagPath] at h1

theorem opposite (e n : ℕ) (h : Bool) :
    orientation e (!h) n = !(orientation e h n) := by
  unfold orientation
  cases h <;> simp

theorem same_row_apart {e : ℕ} {h g : Bool} (hne : h ≠ g) :
    Small (Together (chosen e h) (chosen e g)) := by
  have he : g = !h := by cases g <;> cases h <;> simp_all
  subst g
  refine ⟨4*e,?_⟩
  rintro i hi ⟨hh,hg⟩
  obtain ⟨n,_,rfl|rfl⟩ := tail_data hi hh
  · change leftBit _ _ = true at hh hg
    simp [opposite] at hh hg
    exact Bool.false_ne_true (hh.2.symm.trans hg.2)
  · change rightBit _ _ = true at hh hg
    simp [opposite] at hh hg
    exact Bool.false_ne_true (hg.2.symm.trans hh.2)

theorem distinct_rows_apart {e f : ℕ} (h g : Bool) (hne : e ≠ f) :
    Small (Together (chosen e h) (chosen f g)) := by
  obtain ⟨k,hk⟩ := apart hne
  refine ⟨4*(e+f+k),?_⟩
  rintro i hi ⟨h1,h2⟩
  obtain ⟨n,hn,hx⟩ := tail_data (by omega) h1
  obtain ⟨m,hm,hy⟩ := tail_data (by omega) h2
  have : m = n := by omega
  subst m
  exact hk n (by omega) ⟨hn,hm⟩

theorem intended_apart {x y : RealBits} (hx : Intended x) (hy : Intended y) (hn : x ≠ y) :
    Small (Together x y) := by
  rcases hx with rfl|⟨e,h,rfl⟩ <;> rcases hy with rfl|⟨f,g,rfl⟩
  · exact (hn rfl).elim
  · exact tag_apart f g
  · exact (tag_apart e h).mono fun _ hp => ⟨hp.2,hp.1⟩
  · by_cases he : e = f
    · subst f
      exact same_row_apart fun eq => hn (congrArg (chosen e) eq)
    · exact distinct_rows_apart h g he

open Nat.Partrec.Code

theorem re_code {P : ℕ → Prop} (hp : REPred P) :
    ∃ e, ∀ x, P x ↔ ∃ s, seen s e x 1 = true := by
  unfold REPred at hp
  have hq := hp.map (Computable.const (1:ℕ)).to₂
  obtain ⟨c,hc⟩ := exists_code.mp (Partrec.nat_iff.mp hq)
  refine ⟨Encodable.encode c, fun x => ?_⟩
  simp only [seen,decide_eq_true_eq,machine,Denumerable.ofNat_encode]
  change P x ↔ ∃ s, 1 ∈ evaln s c x
  rw [← evaln_complete,hc]
  simp

def proj (P : ℕ → Prop) (n : ℕ) := P (4*n) ∨ P (4*n+1)

theorem re_proj {P : ℕ → Prop} (hp : REPred P) : REPred (proj P) := by
  obtain ⟨e,he⟩ := re_code hp
  let poll : ℕ × ℕ → Option ℕ := fun a =>
    bif seen a.2 e (4*a.1) 1 || seen a.2 e (4*a.1+1) 1 then some 1 else none
  have h : Primrec poll :=
    (Primrec.or.comp (pSeen Primrec.snd (Primrec.const e) (p4 Primrec.fst) (Primrec.const 1))
      (pSeen Primrec.snd (Primrec.const e) (p4add Primrec.fst 1) (Primrec.const 1))).cond
      (Primrec.const (some 1)) (Primrec.const none)
  apply (Partrec.rfindOpt h.to_comp.to₂).dom_re.of_eq
  intro n
  rw [Nat.rfindOpt_dom]
  simp only [proj,he]
  constructor
  · rintro ⟨s,b,hb⟩
    have hor : seen s e (4*n) 1 = true ∨ seen s e (4*n+1) 1 = true := by
      by_contra bad
      obtain ⟨h0,h1⟩ := not_or.mp bad
      simp [poll,Bool.eq_false_iff.mpr h0,Bool.eq_false_iff.mpr h1] at hb
    exact hor.imp (fun q => ⟨s,q⟩) (fun q => ⟨s,q⟩)
  · rintro (⟨s,hs⟩ | ⟨s,hs⟩) <;> exact ⟨s,1,by simp [poll,hs]⟩

theorem both_cover (e n : ℕ) (hn : Row e n) :
    (leftBit (chosen e false) n = true ∨ leftBit (chosen e true) n = true) ∧
    (rightBit (chosen e false) n = true ∨ rightBit (chosen e true) n = true) := by
  have h : orientation e true n = !(orientation e false n) := opposite e n false
  simp only [left_chosen,right_chosen,h,rowBit_iff.mpr hn,Bool.true_and]
  cases orientation e false n <;> simp

theorem intended_maximal {P : ℕ → Prop} (hp : REPred P) (hinf : Large P) :
    ∃ x, Intended x ∧ Large (Cross P x) := by
  by_cases tags : Large (Cross P tagPath)
  · exact ⟨tagPath,Or.inl rfl,tags⟩
  obtain ⟨k,hk⟩ := not_large.mp tags
  have hproj : Large (proj P) := by
    intro b
    obtain ⟨i,hi,hp'⟩ := hinf (k + 4*b)
    obtain ⟨n,rfl|rfl|rfl|rfl⟩ := four i
    · exact ⟨n,by omega,Or.inl hp'⟩
    · exact ⟨n,by omega,Or.inr hp'⟩
    · have ht : flag tagPath n = true := by simp [tagPath]
      exact (hk _ (by omega) ⟨hp',ht⟩).elim
    · have ht : tape tagPath n = true := by simp [tagPath]
      exact (hk _ (by omega) ⟨hp',ht⟩).elim
  obtain ⟨c,hc⟩ := re_code (re_proj hp)
  obtain ⟨e,he⟩ := covers_ce c hc hproj
  have unionBig : Large (fun i => Cross P (chosen e false) i ∨ Cross P (chosen e true) i) := by
    intro b
    obtain ⟨n,hn,pn,rn⟩ := he b
    obtain ⟨hl,hr⟩ := both_cover e n rn
    rcases pn with pn | pn
    · exact ⟨4*n,by omega,hl.imp (fun h => ⟨pn,h⟩) (fun h => ⟨pn,h⟩)⟩
    · exact ⟨4*n+1,by omega,hr.imp (fun h => ⟨pn,h⟩) (fun h => ⟨pn,h⟩)⟩
  rcases unionBig.split with h | h
  · exact ⟨_,Or.inr ⟨e,false,rfl⟩,h⟩
  · exact ⟨_,Or.inr ⟨e,true,rfl⟩,h⟩

end TreeMAD

#print axioms TreeMAD.intended_infinite
#print axioms TreeMAD.intended_apart
#print axioms TreeMAD.intended_maximal
