import MadSearch

/-!
# A decision procedure for obstructions at a given level
Every r-tuple of length-n words is tested, including repetitions. The two
directions of the equivalence below justify passing between finite words and
infinite rows. A zero extension of a word need not be an infinite path.
-/
namespace Missed

def tables (r n : ℕ) : List (List (List Bool)) :=
  tuples (tuples [false,true] n) r

theorem mem_tables {W : List (List Bool)} {r n : ℕ} :
    W ∈ tables r n ↔ W.length = r ∧ ∀ w ∈ W, w.length = n := by
  simp only [tables, mem_tuples]
  have hb : ∀ w : List Bool, ∀ b ∈ w, b ∈ [false,true] := by
    intro w b _
    cases b <;> simp
  simp [hb]

def table {r : ℕ} (X : Fin r → Row) (n : ℕ) :=
  List.ofFn (fun i => pref (X i) n)

theorem table_mem {r : ℕ} (X : Fin r → Row) (n : ℕ) : table X n ∈ tables r n := by
  rw [mem_tables]
  refine ⟨by simp [table],?_⟩
  intro w hw
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
  simp [pref]

theorem table_surj {r n : ℕ} {W : List (List Bool)} (hw : W ∈ tables r n) :
    ∃ X : Fin r → Row, table X n = W := by
  obtain ⟨len,all⟩ := mem_tables.mp hw
  subst r
  let X : Fin W.length → Row := fun i a => (W.get i).getD a false
  refine ⟨X, ?_⟩
  have h : (fun i => pref (X i) n) = W.get := by
    funext i
    have hi := all (W.get i) (List.get_mem W i)
    apply List.ext_getElem (by simp only [pref,List.length_ofFn,hi])
    intro a _ hl
    simp only [pref,X,List.getElem_ofFn,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl]
    rfl
  rw [table,h,List.ofFn_get]

theorem pref_bit {a n : ℕ} (x : Row) (lt : a < n) :
    (pref x n).getD a false = x a := by
  have ha : a < (pref x n).length := by simpa [pref]
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha]
  simp [pref]

/-- All r-tuples of level-n nodes miss some element of l above or at b. -/
def test (T : Tree) (r n b : ℕ) (l : List ℕ) : Bool :=
  (tables r n).all fun W =>
    (!(W.all T)) || l.any fun a =>
      decide (b ≤ a) && W.all (fun w => !(w.getD a false))

theorem test_iff {T : Tree} {r n b : ℕ} {l : List ℕ} (hl : ∀ a ∈ l, a < n) :
    test T r n b l = true ↔
    ∀ X : Fin r → Row, (∀ i, T (pref (X i) n) = true) →
      ∃ a ∈ l, b ≤ a ∧ ∀ i, X i a = false := by
  have table_iff : ∀ (X : Fin r → Row) (p : List Bool → Bool),
      (table X n).all p = true ↔ ∀ i, p (pref (X i) n) = true := by
    intro X p
    rw [List.all_eq_true]
    constructor
    · intro e i
      exact e _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    · intro e w hw
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
      exact e i
  unfold test
  rw [List.all_eq_true]
  constructor
  · intro h X valid
    have hv := (table_iff X T).mpr valid
    have z := h _ (table_mem X n)
    rw [hv, Bool.not_true, Bool.false_or, List.any_eq_true] at z
    obtain ⟨a,ha,ok⟩ := z
    rw [Bool.and_eq_true,decide_eq_true_eq,table_iff] at ok
    refine ⟨a,ha,ok.1,fun i => ?_⟩
    simpa only [pref_bit _ (hl a ha), Bool.not_eq_true'] using ok.2 i
  · intro h W hw
    obtain ⟨X,rfl⟩ := table_surj hw
    cases e : (table X n).all T with
    | false => rfl
    | true =>
      obtain ⟨a,ha,ba,hh⟩ := h X ((table_iff X T).mp e)
      rw [Bool.not_true,Bool.false_or,List.any_eq_true]
      refine ⟨a,ha,?_⟩
      rw [Bool.and_eq_true,decide_eq_true_eq,table_iff]
      refine ⟨ba,fun i => ?_⟩
      simp only [pref_bit _ (hl a ha),hh i,Bool.not_false]

theorem tables_comp : Computable₂ tables := by
  unfold Computable₂
  exact tuples_prim.to_comp.comp
    (tuples_prim.to_comp.comp (Computable.const [false,true]) Computable.snd)
    Computable.fst

theorem test_comp {A : Type} [Primcodable A] {T : Tree} (ht : Computable T)
    {r n b : A → ℕ} {l : A → List ℕ}
    (hr : Computable r) (hn : Computable n) (hb : Computable b) (hl : Computable l) :
    Computable fun a => test T (r a) (n a) (b a) (l a) := by
  unfold test
  apply c_all (tables_comp.comp hr hn)
  unfold Computable₂
  apply Primrec.or.to_comp.comp
  · apply Primrec.not.to_comp.comp
    apply c_all Computable.snd
    exact Computable.to₂ (ht.comp Computable.snd)
  · apply c_any (hl.comp Computable.fst)
    unfold Computable₂
    apply Primrec.and.to_comp.comp
    · exact c_le.comp (hb.comp (Computable.fst.comp Computable.fst)) Computable.snd
    · apply c_all (Computable.snd.comp Computable.fst)
      unfold Computable₂
      exact Primrec.not.to_comp.comp ((Primrec.list_getD false).to_comp.comp
        Computable.snd (Computable.snd.comp Computable.fst))

theorem cert_test (T : Tree) (k n : ℕ) :
    test T (k + k) n k (List.range n) = true ↔ Cert T k n := by
  rw [test_iff (fun _ h => List.mem_range.mp h)]
  simp only [List.mem_range,Cert,Pass,and_left_comm]

theorem computable_levels {T : Tree} (ht : ClosedUnderPrefix T)
    (hmiss : NoCofiniteCover T) (hT : Computable T) :
    ∃ N : ℕ → ℕ, Computable N ∧ ∀ k, Cert T k (N k) := by
  let p := fun k n => test T (k + k) n k (List.range n)
  have cp : Computable₂ p := test_comp hT
    (Primrec.nat_add.to_comp.comp Computable.fst Computable.fst)
    Computable.snd Computable.fst (Primrec.list_range.to_comp.comp Computable.snd)
  have ex : ∀ k, ∃ n, p k n = true := by
    intro k
    obtain ⟨n,hn⟩ := certificate_exists ht hmiss k
    exact ⟨n,(cert_test T k n).mpr hn⟩
  obtain ⟨N,cn,hh⟩ := c_witness cp ex
  exact ⟨N,cn,fun k => (cert_test T k _).mp (hh k)⟩

end Missed

#print axioms Missed.test_iff
#print axioms Missed.test_comp
#print axioms Missed.computable_levels
