import Erdos302.Dual

/-!
The parser is untrusted in the mathematical sense. The same theorem applies
to arbitrary bytes. An accepting path must prove a strict separation, and
every split has two independently verified children. Position and encoding
can affect acceptance or performance, but cannot serve as proof hypotheses.
-/
namespace Erdos302.Dual

def readN (data : ByteArray) : ℕ → ℕ → ℕ × ℕ
  | 0, p => (0,p)
  | fuel+1, p =>
    let b := if h : p < data.size then data[p].toNat - 48 else 0
    if b < 32 then (b,p+1)
    else
      let nx := readN data fuel (p+1)
      (b-32 + 32 * nx.1, nx.2)

def readGroup (data : ByteArray) : ℕ → ℕ → List ℕ → List ℕ × ℕ
  | 0,p,acc => (acc,p)
  | n+1,p,acc =>
    let v := readN data 10 p
    readGroup data n v.2 (v.1::acc)

def readRows (data : ByteArray) : ℕ → ℕ → List (List ℕ) → List (List ℕ) × ℕ
  | 0,p,acc => (acc.reverse,p)
  | n+1,p,acc =>
    let d := readN data 10 p
    let group := readGroup data d.1 d.2 []
    readRows data n group.2 (group.1::acc)

def readTerms (data : ByteArray) (s : ℕ) : ℕ → ℕ → ℕ → Terms → Terms × ℕ
  | 0,p,_,acc => (acc,p)
  | n+1,p,prev,acc =>
    let delta := readN data 10 p
    let q := readN data 10 delta.2
    let i := prev + delta.1
    let w := if q.1 = 0 then s else q.1
    readTerms data s n q.2 i ((i,w)::acc)

def walk (data : ByteArray) (n cap : ℕ) (rows : Array Row) :
    ℕ → ℕ → List ℕ → List ℕ → Bool × ℕ
  | 0,p,_,_ => (false,p)
  | fuel+1,p,no,yes =>
    let token := readN data 10 p
    if token.1 ≤ 1 then
      let s := readN data 10 token.2
      let m := readN data 10 s.2
      let vs := readTerms data s.1 m.1 m.2 0 []
      (verifyLeaf n cap rows no yes s.1 vs.1,vs.2)
    else
      let i := token.1 - 1
      let lhs := walk data n cap rows fuel token.2 (i::no) yes
      let rhs := walk data n cap rows fuel lhs.2 no (i::yes)
      (lhs.1 && rhs.1, rhs.2)

theorem walk_sound {data : ByteArray} {n cap : ℕ} {rows : Array Row}
    {C : Finset ℕ} (ok : InRange C n) (valid : Valid C rows)
    {fuel p : ℕ} {no yes : List ℕ} (hx : ∀ v ∈ no, v ∉ C) (hy : ∀ v ∈ yes, v ∈ C)
    (test : (walk data n cap rows fuel p no yes).1 = true) : cap < C.card := by
  induction fuel generalizing p no yes with
  | zero => simp [walk] at test
  | succ fuel ih =>
    simp only [walk] at test
    split at test
    · exact leaf_sound ok valid hx hy test
    · simp only [Bool.and_eq_true] at test
      let v := (readN data 10 p).1 - 1
      by_cases mem : v ∈ C
      · exact ih hx (List.forall_mem_cons.mpr ⟨mem,hy⟩) test.2
      · exact ih (List.forall_mem_cons.mpr ⟨mem,hx⟩) hy test.1

def checkTree (n cap : ℕ) (B : List (List ℕ)) (no : List ℕ) (file : String) : Bool :=
  let data := file.toUTF8
  let nrows := readN data 10 0
  let ids := readRows data nrows.1 nrows.2 []
  let tree := walk data n cap (makeRows B ids.1) 100 ids.2 no []
  tree.1 && decide (tree.2 = data.size)

theorem tree_sound {n cap : ℕ} {B : List (List ℕ)} {no : List ℕ} {file : String}
    {C : Finset ℕ} (ok : InRange C n) (hits : ∀ e ∈ B, ∃ x ∈ e, x ∈ C)
    (hx : ∀ v ∈ no, v ∉ C) (test : checkTree n cap B no file = true) : cap < C.card := by
  simp only [checkTree,Bool.and_eq_true] at test
  exact walk_sound ok (makeRows_sound hits _) hx (by simp) test.1

/-- Truncating a cover to valid labels costs nothing. -/
theorem restrict_cover {n : ℕ} {B : List (List ℕ)} {C : Finset ℕ}
    (h : ∀ e ∈ B, ∃ x ∈ e, x ∈ C)
    (limit : B.all (fun e => e.all (fun x => decide (x < n))) = true) :
    ∃ D : Finset ℕ, D.card ≤ C.card ∧ InRange D n ∧ ∀ e ∈ B, ∃ x ∈ e, x ∈ D := by
  simp only [List.all_eq_true,decide_eq_true_eq] at limit
  refine ⟨C.filter (· < n),Finset.card_filter_le _ _,fun _ hi => (Finset.mem_filter.mp hi).2,?_⟩
  intro e he
  obtain ⟨x,hx,mem⟩ := h e he
  exact ⟨x,hx,Finset.mem_filter.mpr ⟨mem,limit e he x hx⟩⟩

#print axioms tree_sound
end Erdos302.Dual
