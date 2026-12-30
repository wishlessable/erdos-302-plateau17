import Erdos302.BuildRows
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
A certificate is a nonnegative integer combination of constraints d ≤ ∑ xᵢ
on a 0-1 cover. Vertices in the branch's yes-list have xᵢ = 1. Vertices
in the no-list have xᵢ = 0. Any load above the chosen scale is paid for at
its full excess. This proves an upper bound on the weighted total under
the hypothesis that the cover has cardinality at most cap.
-/
namespace Erdos302.Dual
open Finset

abbrev Vector := Array ℕ
abbrev Terms := List (ℕ × ℕ)

def InRange (C : Finset ℕ) (n : ℕ) := ∀ i ∈ C, i < n

def weight (a : Vector) (i : ℕ) : ℕ := a[i]?.getD 0
def score (C : Finset ℕ) (a : Vector) : ℕ := ∑ i ∈ C, weight a i
def bump (a : Vector) (v w : ℕ) : Vector :=
  a.setIfInBounds v (weight a v + w)

@[simp] lemma bump_size (a : Vector) (v w : ℕ) : (bump a v w).size = a.size := by
  simp [bump]

lemma score_bump {C : Finset ℕ} {a : Vector} (ok : InRange C a.size) (v w : ℕ) :
    score C (bump a v w) = score C a + (if v ∈ C then w else 0) := by
  have step : ∀ i ∈ C, weight (bump a v w) i =
      weight a i + (if i = v then w else 0) := by
    intro i hi
    by_cases e : i = v
    · subst i
      simp [bump,weight,ok v hi]
    · simp [bump,weight,e,Ne.symm e]
  unfold score
  rw [sum_congr rfl step, sum_add_distrib, sum_ite_eq']

def pay (w : ℕ) : List ℕ → Vector → Vector
  | [], a => a
  | v::vs, a => pay w vs (bump a v w)

@[simp] lemma pay_size (w : ℕ) (vs : List ℕ) (a : Vector) :
    (pay w vs a).size = a.size := by
  induction vs generalizing a with
  | nil => rfl
  | cons v vs ih => rw [pay,ih,bump_size]

lemma score_pay {C : Finset ℕ} {a : Vector} (ok : InRange C a.size) (w : ℕ) (vs : List ℕ) :
    score C (pay w vs a) = score C a + w * val C vs := by
  induction vs generalizing a with
  | nil => simp [pay,val]
  | cons v vs ih =>
    have ok' : InRange C (bump a v w).size := by simpa using ok
    have vv : val C (v :: vs) = (if v ∈ C then 1 else 0) + val C vs := by simp [val]
    rw [pay,ih ok',score_bump ok,vv,Nat.mul_add,Nat.add_assoc]
    split <;> simp

def mask : List ℕ → Vector → Vector
  | [], a => a
  | v::vs, a => mask vs (a.setIfInBounds v 0)

@[simp] lemma mask_size (vs : List ℕ) (a : Vector) : (mask vs a).size = a.size := by
  induction vs generalizing a with
  | nil => rfl
  | cons v vs ih => rw [mask,ih,Array.size_setIfInBounds]

lemma score_mask {C : Finset ℕ} {vs : List ℕ} (absent : ∀ v ∈ vs, v ∉ C) (a : Vector) :
    score C (mask vs a) = score C a := by
  induction vs generalizing a with
  | nil => rfl
  | cons v vs ih =>
    rw [mask,ih (fun i h => absent i (List.mem_cons_of_mem _ h))]
    apply sum_congr rfl
    intro i hi
    have ne : v ≠ i := fun e => absent v (by simp) (e.symm ▸ hi)
    simp [weight,ne]

def feeAux (a : Vector) (s : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n+1, acc => feeAux a s n (acc + (weight a n - s))

def fee (a : Vector) (s : ℕ) := feeAux a s a.size 0

lemma fee_eq (a : Vector) (s : ℕ) :
    fee a s = ∑ i ∈ range a.size, (weight a i - s) := by
  have aux : ∀ n acc, feeAux a s n acc = acc + ∑ i ∈ range n, (weight a i - s) := by
    intro n
    induction n with
    | zero => intro acc; simp [feeAux]
    | succ n ih =>
      intro acc
      rw [feeAux,ih,sum_range_succ]
      omega
  rw [fee,aux,Nat.zero_add]

lemma score_le {C : Finset ℕ} {a : Vector} (ok : InRange C a.size) (s : ℕ) :
    score C a ≤ C.card * s + fee a s := by
  have sub : C ⊆ range a.size := fun i hi => mem_range.mpr (ok i hi)
  calc
    score C a ≤ ∑ i ∈ C, (s + (weight a i - s)) := by
      apply sum_le_sum
      intro i _
      omega
    _ = C.card * s + ∑ i ∈ C, (weight a i - s) := by
      rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul]
    _ ≤ C.card * s + fee a s := by
      rw [fee_eq]
      exact Nat.add_le_add_left (sum_le_sum_of_subset_of_nonneg sub
        (fun _ _ _ => Nat.zero_le _)) _

def getRow (rows : Array Row) (i : ℕ) : Row := rows[i]?.getD (0, [])
def Valid (C : Finset ℕ) (rows : Array Row) :=
  ∀ i : ℕ, (getRow rows i).1 ≤ val C (getRow rows i).2

def tally (rows : Array Row) : Terms → Vector → ℕ → Vector × ℕ
  | [], a, t => (a,t)
  | (i,w)::rem, a, t =>
    let r := getRow rows i
    tally rows rem (pay w r.2 a) (t + w * r.1)

theorem tally_ok {C : Finset ℕ} {rows : Array Row} (valid : Valid C rows)
    (terms : Terms) {a : Vector} (ok : InRange C a.size) {t : ℕ} (ht : t ≤ score C a) :
    InRange C (tally rows terms a t).1.size ∧
    (tally rows terms a t).2 ≤ score C (tally rows terms a t).1 := by
  induction terms generalizing a t with
  | nil => exact ⟨ok,ht⟩
  | cons iw rem ih =>
    obtain ⟨i,w⟩ := iw
    simp only [tally]
    apply ih
    · simpa using ok
    · rw [score_pay ok]
      exact Nat.add_le_add ht (Nat.mul_le_mul_left w (valid i))

lemma all_present {C : Finset ℕ} {yes : List ℕ} (h : ∀ v ∈ yes, v ∈ C) :
    val C yes = yes.length := by
  induction yes with
  | nil => rfl
  | cons v vs ih =>
    have hv := h v (by simp)
    have vs' := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp only [val,List.map_cons,List.sum_cons,hv,if_true,List.length_cons] at *
    omega

def verifyLeaf (n cap : ℕ) (rows : Array Row) (no yes : List ℕ) (s : ℕ)
    (terms : Terms) : Bool :=
  let init := pay s yes (Array.replicate n 0)
  let res := tally rows terms init (s * yes.length)
  decide (cap * s + fee (mask no res.1) s < res.2)

theorem leaf_sound {n cap : ℕ} {rows : Array Row} {no yes : List ℕ} {s : ℕ} {terms : Terms}
    {C : Finset ℕ} (ok : InRange C n) (valid : Valid C rows)
    (hx : ∀ v ∈ no, v ∉ C) (hy : ∀ v ∈ yes, v ∈ C)
    (test : verifyLeaf n cap rows no yes s terms = true) : cap < C.card := by
  let a : Vector := Array.replicate n 0
  have ha : InRange C a.size := by simpa [a] using ok
  have hi : InRange C (pay s yes a).size := by simpa using ha
  have ht : s * yes.length ≤ score C (pay s yes a) := by
    rw [score_pay ha,all_present hy]
    omega
  let res := tally rows terms (pay s yes a) (s * yes.length)
  obtain ⟨hr,hl⟩ := tally_ok valid terms hi ht
  have ss : InRange C (mask no res.1).size := by rw [mask_size]; exact hr
  have hu := score_le ss s
  rw [score_mask hx] at hu
  have sep : cap * s + fee (mask no res.1) s < res.2 := of_decide_eq_true test
  by_contra! le
  exact Nat.not_lt_of_ge (le_trans hl (le_trans hu
    (Nat.add_le_add_right (Nat.mul_le_mul_right s le) _))) sep

#print axioms leaf_sound
end Erdos302.Dual
