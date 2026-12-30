import Erdos302.Extremal

/-!
The list of positions in a group may contain repetitions. We count every
occurrence, including repetitions within one edge. If all multiplicities are
at most two, hitting every edge forces at least half as many distinct hits
as there are positions, rounded up. Malformed groups give the vacuous row.
-/

namespace Erdos302.Dual
open Finset

def val (C : Finset ℕ) (xs : List ℕ) : ℕ :=
  (xs.map (fun x => if x ∈ C then (1 : ℕ) else 0)).sum

abbrev Row := ℕ × List ℕ

private lemma cons_val (C : Finset ℕ) (x : ℕ) (xs : List ℕ) :
    val C (x :: xs) = (if x ∈ C then 1 else 0) + val C xs := by simp [val]

/-- Adding a new point to a cover increases a row value by its multiplicity. -/
lemma val_insert_count {C : Finset ℕ} {x : ℕ} (hx : x ∉ C) (xs : List ℕ) :
    val (insert x C) xs = val C xs + xs.count x := by
  induction xs with
  | nil => simp [val]
  | cons a xs ih =>
    rw [cons_val, cons_val, ih, List.count_cons]
    by_cases ha : a = x
    · subst a
      simp only [mem_insert, true_or, if_true, hx, if_false, beq_self_eq_true]
      omega
    · simp only [mem_insert, ha, false_or, beq_iff_eq, if_false]
      omega

private lemma at_most_twice (C : Finset ℕ) (xs : List ℕ)
    (mult : ∀ x ∈ xs, xs.count x ≤ 2) : val C xs ≤ 2 * val C xs.dedup := by
  induction C using Finset.induction_on with
  | empty => simp [val]
  | @insert x C hx ih =>
    rw [val_insert_count hx, val_insert_count hx, List.count_dedup]
    by_cases h : x ∈ xs
    · rw [if_pos h]
      have := mult x h
      omega
    · rw [if_neg h, List.count_eq_zero_of_not_mem h]
      omega

private lemma positive_val {C : Finset ℕ} {e : List ℕ}
    (hit : ∃ x ∈ e, x ∈ C) : 1 ≤ val C e := by
  obtain ⟨x,hx,hc⟩ := hit
  induction e with
  | nil => simp at hx
  | cons a e ih =>
    rw [cons_val]
    rcases List.mem_cons.mp hx with h | h
    · subst a
      rw [if_pos hc]
      omega
    · have := ih h
      omega

private def gather (B : Array (List ℕ)) (js : List ℕ) : List ℕ :=
  js.flatMap (fun j => (B[j]?).getD [])

private lemma gather_cost {C : Finset ℕ} {B : List (List ℕ)}
    (hits : ∀ e ∈ B, ∃ x ∈ e, x ∈ C) (js : List ℕ)
    (valid : ∀ j ∈ js, j < B.length) : js.length ≤ val C (gather B.toArray js) := by
  induction js with
  | nil => exact Nat.zero_le _
  | cons j js ih =>
    have hj := valid j List.mem_cons_self
    have he := positive_val (hits B[j] (List.getElem_mem hj))
    have hs := ih (fun k hk => valid k (List.mem_cons_of_mem _ hk))
    have append_val (u v : List ℕ) : val C (u ++ v) = val C u + val C v := by
      simp [val]
    unfold gather at hs ⊢
    rw [List.length_cons, List.flatMap_cons, List.getElem?_toArray,
      List.getElem?_eq_getElem hj, Option.getD_some, append_val]
    omega

private def makeRow (B : Array (List ℕ)) (js : List ℕ) : Row :=
  let w := gather B js
  if js.all (fun j => decide (j < B.size)) && w.all (fun x => decide (w.count x ≤ 2))
  then ((js.length + 1) / 2, w.dedup)
  else (0, [])

private theorem makeRow_sound {C : Finset ℕ} {B : List (List ℕ)}
    (hits : ∀ e ∈ B, ∃ x ∈ e, x ∈ C) (js : List ℕ) :
    (makeRow B.toArray js).1 ≤ val C (makeRow B.toArray js).2 := by
  unfold makeRow
  dsimp only
  split
  · rename_i ok
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.size_toArray] at ok
    have h₁ := gather_cost hits js ok.1
    have h₂ := at_most_twice C (gather B.toArray js) ok.2
    dsimp only
    omega
  · exact Nat.zero_le _

/-- Each group references the base list using zero-based indices. -/
def makeRows (B : List (List ℕ)) (ids : List (List ℕ)) : Array Row :=
  (ids.map (makeRow B.toArray)).toArray

theorem makeRows_sound {C : Finset ℕ} {B : List (List ℕ)}
    (hits : ∀ e ∈ B, ∃ x ∈ e, x ∈ C) (ids : List (List ℕ)) (i : ℕ) :
    let r := ((makeRows B ids)[i]?).getD (0, [])
    r.1 ≤ val C r.2 := by
  simp only [makeRows, List.getElem?_toArray, List.getElem?_map]
  cases h : ids[i]? with
  | none => exact Nat.zero_le _
  | some js => exact makeRow_sound hits js

#print axioms makeRows_sound
end Erdos302.Dual
