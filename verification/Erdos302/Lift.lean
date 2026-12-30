import Erdos302.ProofTree

/-!
Generate further integer rows by combining a proof under v ∉ C with a
proof under v ∈ C. The reference lists may repeat a previously derived
row. Unmatched labels are charged at worst one each. List multiplicities
encode integer coefficients; there is no use of floating point arithmetic.
-/
namespace Erdos302.Dual

def combine (A : Array Row) (I : List ℕ) : Row :=
  (((I.map (fun i => (getRow A i).1)).sum), I.flatMap (fun i => (getRow A i).2))

lemma val_append (C : Finset ℕ) (xs ys : List ℕ) :
    val C (xs ++ ys) = val C xs + val C ys := by simp [val]

lemma combine_valid {A : Array Row} {C : Finset ℕ} (valid : Valid C A) (I : List ℕ) :
    (combine A I).1 ≤ val C (combine A I).2 := by
  induction I with
  | nil => exact le_rfl
  | cons i I ih =>
    simp only [combine,List.map_cons,List.sum_cons,List.flatMap_cons,val_append]
    exact Nat.add_le_add (valid i) ih

def deficit : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | x::xs, ys =>
    if x ∈ ys then deficit xs (ys.erase x)
    else 1 + deficit xs ys

lemma val_cons (C : Finset ℕ) (x : ℕ) (xs : List ℕ) :
    val C (x::xs) = (if x ∈ C then 1 else 0) + val C xs := by simp [val]

lemma val_erase {x : ℕ} {ys : List ℕ} (C : Finset ℕ) (h : x ∈ ys) :
    val C ys = (if x ∈ C then 1 else 0) + val C (ys.erase x) := by
  induction ys with
  | nil => simp at h
  | cons y ys ih =>
    by_cases e : y = x
    · subst y
      simp [val]
    · have h' := (List.mem_cons.mp h).resolve_left (Ne.symm e)
      rw [List.erase_cons_tail (by simpa using e),val_cons,val_cons]
      have := ih h'
      omega

lemma deficit_valid (C : Finset ℕ) (xs ys : List ℕ) :
    val C xs ≤ val C ys + deficit xs ys := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [val_cons,deficit]
    by_cases h : x ∈ ys
    · rw [if_pos h,val_erase C h]
      have := ih (ys.erase x)
      omega
    · rw [if_neg h]
      have := ih ys
      split <;> omega

lemma remove_absent {C : Finset ℕ} {v : ℕ} (h : v ∉ C) (xs : List ℕ) :
    val C (xs.filter (· != v)) = val C xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases e : x = v
    · subst x
      simp [val_cons,h,ih]
    · simp [e,val_cons,ih]

structure Combination where
  v : ℕ
  exclude : List ℕ
  includeRow : List ℕ
  shared : List ℕ

def liftRow (A : Array Row) (r : Combination) : Row :=
  let a := combine A r.exclude
  let b := combine A r.includeRow
  let d₀ := a.1 - deficit (a.2.filter (· != r.v)) r.shared
  let d₁ := b.1 - deficit b.2 r.shared
  (d₀, r.shared ++ List.replicate (d₀-d₁) r.v)

theorem liftRow_valid {A : Array Row} {C : Finset ℕ} (valid : Valid C A)
    (r : Combination) : (liftRow A r).1 ≤ val C (liftRow A r).2 := by
  simp only [liftRow,val_append]
  by_cases h : r.v ∈ C
  · have hb := combine_valid valid r.includeRow
    have hs := deficit_valid C (combine A r.includeRow).2 r.shared
    have valrep (m : ℕ) : val C (List.replicate m r.v) = m := by
      have := all_present (C := C) (yes := List.replicate m r.v) (by
        intro v hv
        have := (List.mem_replicate.mp hv).2
        exact this.symm ▸ h)
      simpa using this
    rw [valrep]
    omega
  · have ha := combine_valid valid r.exclude
    have hs := deficit_valid C ((combine A r.exclude).2.filter (· != r.v)) r.shared
    rw [remove_absent h] at hs
    omega

def augment : List Combination → Array Row → Array Row
  | [], A => A
  | r::rs, A => augment rs (A.push (liftRow A r))

theorem augment_valid {A : Array Row} {C : Finset ℕ} (valid : Valid C A)
    (rs : List Combination) : Valid C (augment rs A) := by
  induction rs generalizing A with
  | nil => exact valid
  | cons r rs ih =>
    rw [augment]
    apply ih
    intro i
    simp only [getRow,Array.getElem?_push]
    split
    · exact liftRow_valid valid r
    · exact valid i

def readList (data : ByteArray) (p : ℕ) : List ℕ × ℕ :=
  let k := readN data 10 p
  readGroup data k.1 k.2 []

def readCombinations (data : ByteArray) : ℕ → ℕ → List Combination → List Combination × ℕ
  | 0,p,acc => (acc.reverse,p)
  | n+1,p,acc =>
    let v := readN data 10 p
    let a := readList data v.2
    let b := readList data a.2
    let k := readList data b.2
    readCombinations data n k.2 (⟨v.1,a.1,b.1,k.1⟩ :: acc)

def checkLifted (n cap : ℕ) (B : List (List ℕ)) (no : List ℕ) (file : String) : Bool :=
  let data := file.toUTF8
  let nrows := readN data 10 0
  let ids := readRows data nrows.1 nrows.2 []
  let m := readN data 10 ids.2
  let lift := readCombinations data m.1 m.2 []
  let tree := walk data n cap (augment lift.1 (makeRows B ids.1)) 100 lift.2 no []
  tree.1 && decide (tree.2 = data.size)

theorem lifted_sound {n cap : ℕ} {B : List (List ℕ)} {no : List ℕ} {file : String}
    {C : Finset ℕ} (ok : InRange C n) (hits : ∀ e ∈ B, ∃ x ∈ e, x ∈ C)
    (hx : ∀ v ∈ no, v ∉ C) (test : checkLifted n cap B no file = true) : cap < C.card := by
  simp only [checkLifted,Bool.and_eq_true] at test
  exact walk_sound ok (augment_valid (makeRows_sound hits _) _) hx (by simp) test.1

#print axioms lifted_sound
end Erdos302.Dual
