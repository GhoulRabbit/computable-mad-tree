import MadCore

/-!
# A uniformly enumerable family with built-in storage

Row e includes the entire column of pair codes whose first component is e.
Extra elements are admitted in increasing order. The same increasing
threshold limits collisions with earlier admissions, even when a candidate
was already admitted in some much higher numbered row.
-/

namespace TreeMAD

abbrev Ledger := List (ℕ × ℕ)

def high (l : Ledger) (e : ℕ) : ℕ :=
  l.foldr (fun p b => bif decide (p.1 = e) then max p.2 b else b) e

theorem high_init (l : Ledger) (e : ℕ) : e ≤ high l e := by
  induction l with
  | nil => exact le_rfl
  | cons p l ih =>
    by_cases h : p.1 = e <;> simp [high,h] at ih ⊢ <;> omega

theorem high_member {l : Ledger} {e x : ℕ} (h : (e,x) ∈ l) : x ≤ high l e := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    rcases List.mem_cons.mp h with h | h
    · subst p; simp [high]
    · specialize ih h
      by_cases he : p.1 = e <;> simp [high,he] at ih ⊢ <;> omega

theorem high_bound {l : Ledger} {e b : ℕ} (he : e ≤ b)
    (h : ∀ x, (e,x) ∈ l → x ≤ b) : high l e ≤ b := by
  induction l with
  | nil => exact he
  | cons p l ih =>
    specialize ih fun x hx => h x (List.mem_cons_of_mem p hx)
    rcases p with ⟨i,y⟩
    by_cases eq : i = e
    · subst i; have := h y (by simp); simp [high] at ih ⊢; exact ⟨this,ih⟩
    · simpa [high,eq] using ih

theorem pHigh : Primrec₂ high := by
  let step : (Ledger × ℕ) → (ℕ × ℕ) × ℕ → ℕ := fun a p =>
    bif decide (p.1.1 = a.2) then max p.1.2 p.2 else p.2
  have ps : Primrec₂ step := by
    have q : Primrec (fun u : (Ledger × ℕ) × (ℕ × ℕ) × ℕ => u.2.1) :=
      Primrec.fst.comp Primrec.snd
    have b : Primrec (fun u : (Ledger × ℕ) × (ℕ × ℕ) × ℕ => u.2.2) :=
      Primrec.snd.comp Primrec.snd
    exact Primrec₂.mk ((pEq (Primrec.fst.comp q) (Primrec.snd.comp Primrec.fst)).cond
      (Primrec.nat_max.comp (Primrec.snd.comp q) b) b)
  exact Primrec₂.mk (Primrec.list_foldr Primrec.fst Primrec.snd ps)

def request (s : ℕ) : ℕ × ℕ := Nat.unpair (Col s)

def allow (s : ℕ) (l : Ledger) (p : ℕ × ℕ) : Bool :=
  seen s p.1 p.2 1 && decide (high l p.1 < Col p.2) &&
    l.all (fun q => !decide (q.2 = p.2) || decide (high l p.1 < q.1))

theorem allow_spec {s e x : ℕ} {l : Ledger} :
    allow s l (e,x) = true ↔
    seen s e x 1 = true ∧ high l e < Col x ∧ ∀ j, (j,x) ∈ l → high l e < j := by
  simp only [allow, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3⟩
    exact ⟨h1,h2,fun j hj => (h3 (j,x) hj).resolve_left (not_not.mpr rfl)⟩
  · rintro ⟨h1,h2,h3⟩
    refine ⟨⟨h1,h2⟩,?_⟩
    rintro ⟨j,y⟩ hj
    by_cases eq : y = x
    · subst y; exact Or.inr (h3 j hj)
    · exact Or.inl eq

def advance (s : ℕ) (l : Ledger) : Ledger :=
  bif allow s l (request s) then request s :: l else l

def logbook : ℕ → Ledger := Nat.rec [] advance

theorem pBook : Primrec logbook := by
  apply Primrec.nat_rec₁
  have q : Primrec (fun a : ℕ × Ledger => request a.1) :=
    (Primrec.unpair.comp pcol).comp Primrec.fst
  have e := Primrec.fst.comp q
  have x := Primrec.snd.comp q
  have t := pHigh.comp Primrec.snd e
  have test : Primrec (fun a : (ℕ × Ledger) × ℕ × ℕ =>
      !decide (a.2.2 = (request a.1.1).2) ||
      decide (high a.1.2 (request a.1.1).1 < a.2.1)) :=
    Primrec.or.comp
      (Primrec.not.comp (pEq (Primrec.snd.comp Primrec.snd) (x.comp Primrec.fst)))
      (pLt (t.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
  have pa : Primrec fun a : ℕ × Ledger => allow a.1 a.2 (request a.1) :=
    Primrec.and.comp (Primrec.and.comp (pSeen Primrec.fst e x (Primrec.const 1))
      (pLt t (pcol.comp x))) (pAll Primrec.snd test)
  exact Primrec₂.mk (pa.cond (Primrec.list_cons.comp q Primrec.snd) Primrec.snd)

def Claim (s e x : ℕ) := request s = (e,x) ∧ allow s (logbook s) (e,x) = true

theorem mem_next (s e x : ℕ) :
    (e,x) ∈ logbook (s+1) ↔ Claim s e x ∨ (e,x) ∈ logbook s := by
  change (e,x) ∈ advance s (logbook s) ↔ _
  by_cases h : request s = (e,x)
  · simp [Claim,advance,h]; cases allow s (logbook s) (e,x) <;> simp
  · have hn := Ne.symm h
    simp [Claim,advance,h]
    cases allow s (logbook s) (request s) <;> simp [hn]

theorem mem_iff (s e x : ℕ) : (e,x) ∈ logbook s ↔ ∃ t < s, Claim t e x := by
  induction s with
  | zero => simp [logbook]
  | succ s ih =>
    rw [mem_next,ih]
    constructor
    · rintro (h | ⟨t,h1,h2⟩)
      · exact ⟨s,by omega,h⟩
      · exact ⟨t,by omega,h2⟩
    · rintro ⟨t,h1,h2⟩
      by_cases ht : t = s
      · subst t; exact Or.inl h2
      · exact Or.inr ⟨t,by omega,h2⟩

theorem earlier {s t e x : ℕ} (h : Claim s e x) (ht : s < t) : (e,x) ∈ logbook t :=
  (mem_iff t e x).mpr ⟨s,ht,h⟩

def Extra (e x : ℕ) := ∃ s, Claim s e x
def Row (e x : ℕ) := Col x = e ∨ Extra e x

theorem Extra.of_mem {s e x : ℕ} (h : (e,x) ∈ logbook s) : Extra e x := by
  obtain ⟨t,_,ht⟩ := (mem_iff s e x).mp h
  exact ⟨t,ht⟩

theorem claim_next {s t e x y : ℕ} (hs : Claim s e x) (ht : Claim t e y)
    (h : s < t) : x < Col y :=
  lt_of_le_of_lt (high_member (earlier hs h)) (allow_spec.mp ht.2).2.1

theorem order_claim {s t e x y : ℕ} (hs : Claim s e x) (ht : Claim t e y)
    (lt : x < y) : s < t := by
  rcases lt_trichotomy s t with h|h|h
  · exact h
  · subst t
    have : x = y := congrArg Prod.snd (hs.1.symm.trans ht.1)
    omega
  · have : y < (Nat.unpair x).1 := claim_next ht hs h
    have := Nat.unpair_left_le x
    omega

theorem extra_height (e b : ℕ) :
    ∃ k, ∀ x, k ≤ x → Extra e x → ∃ s, Claim s e x ∧ b ≤ high (logbook s) e := by
  by_cases big : Large (Extra e)
  · obtain ⟨y,hy,t,ht⟩ := big b
    refine ⟨y+1,?_⟩
    rintro x hx ⟨s,hs⟩
    exact ⟨s,hs,hy.trans (high_member (earlier ht (order_claim ht hs (by omega))))⟩
  · obtain ⟨k,hk⟩ := not_large.mp big
    exact ⟨k,fun x hx ex => (hk x hx ex).elim⟩

theorem apart {e f : ℕ} (hne : e ≠ f) : Small fun x => Row e x ∧ Row f x := by
  obtain ⟨k,hk⟩ := extra_height e f
  obtain ⟨l,hl⟩ := extra_height f e
  refine ⟨max k l,?_⟩
  rintro x hx ⟨h1|h1,h2|h2⟩
  · exact hne (h1.symm.trans h2)
  · obtain ⟨s,hs,hb⟩ := hl x (by omega) h2
    exact (not_lt.mpr hb) (h1 ▸ (allow_spec.mp hs.2).2.1)
  · obtain ⟨s,hs,hb⟩ := hk x (by omega) h1
    exact (not_lt.mpr hb) (h2 ▸ (allow_spec.mp hs.2).2.1)
  · obtain ⟨s,hs,ha⟩ := hk x (by omega) h1
    obtain ⟨t,ht,hb⟩ := hl x (by omega) h2
    rcases lt_trichotomy s t with h|h|h
    · exact (not_lt.mpr hb) ((allow_spec.mp ht.2).2.2 e (earlier hs h))
    · subst t; exact hne (congrArg Prod.fst (hs.1.symm.trans ht.1))
    · exact (not_lt.mpr ha) ((allow_spec.mp hs.2).2.2 f (earlier ht h))

theorem row_large (e : ℕ) : Large (Row e) := by
  intro k
  exact ⟨Nat.pair e k, Nat.right_le_pair e k, Or.inl (by simp [Col])⟩

/-- Every c.e. domain of convergence to one meets some row infinitely often
if it is infinite. No totality hypothesis is used. -/
theorem covers_ce (e : ℕ) {P : ℕ → Prop} (hP : ∀ x, P x ↔ ∃ s, seen s e x 1 = true)
    (inf : Large P) : ∃ j, Large fun n => P n ∧ Row j n := by
  by_contra hn
  have hh (i : ℕ) : Small fun n => P n ∧ Row i n :=
    not_large.mp fun h => hn ⟨i,h⟩
  obtain ⟨b,hb⟩ := hh e
  have hbound (s : ℕ) : high (logbook s) e ≤ max e b := by
    apply high_bound (le_max_left _ _)
    intro y hy
    obtain ⟨t,ht⟩ := Extra.of_mem hy
    have py := (hP y).mpr ⟨t,(allow_spec.mp ht.2).1⟩
    have : y < b := Nat.lt_of_not_ge fun h => hb y h ⟨py,Or.inr ⟨t,ht⟩⟩
    omega
  obtain ⟨k,hk⟩ := Small.bounded (max e b) hh
  obtain ⟨x,hx,px⟩ := inf k
  have avoid (j : ℕ) (hj : Row j x) : max e b < j :=
    Nat.lt_of_not_ge fun h => hk x hx ⟨j,h,px,hj⟩
  obtain ⟨t,ht⟩ := (hP x).mp px
  let s := Nat.pair (Nat.pair e x) t
  have hs : Claim s e x := by
    refine ⟨by simp [request,s,Col], allow_spec.mpr ⟨seen_mono (Nat.right_le_pair _ _) ht,
      lt_of_le_of_lt (hbound s) (avoid _ (Or.inl rfl)), ?_⟩⟩
    exact fun j hj => lt_of_le_of_lt (hbound s) (avoid j (Or.inr (Extra.of_mem hj)))
  exact (not_lt.mpr (le_max_left e b)) (avoid e (Or.inr ⟨s,hs⟩))

theorem covers {z : RealBits} (hz : Computable z) (inf : Large fun n => z n = true) :
    ∃ j, Large fun n => z n = true ∧ Row j n := by
  obtain ⟨e, he⟩ := program hz
  refine covers_ce e (fun x => ?_) inf
  rw [he x 1]
  cases z x <;> simp

end TreeMAD

#print axioms TreeMAD.pBook
#print axioms TreeMAD.apart
#print axioms TreeMAD.covers_ce
#print axioms TreeMAD.row_large
