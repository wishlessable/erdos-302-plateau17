import Erdos302.ExtendSpacing
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
A finite certificate for divisor spacing. Repetitions of prime factors
and repeated entries in the divisor list are harmless.
-/
namespace Erdos302.Scale

def PrimeList : List ℕ → Prop
  | [] => True
  | p :: ps => Nat.Prime p ∧ PrimeList ps

def allDivisors : List ℕ → List ℕ
  | [] => [1]
  | p :: ps =>
    let D := allDivisors ps
    D ++ D.map (p * ·)

theorem divisor_mem {ps : List ℕ} (hp : PrimeList ps) {d : ℕ}
    (hd : d ∣ ps.prod) : d ∈ allDivisors ps := by
  induction ps generalizing d with
  | nil =>
    simp only [List.prod_nil, Nat.dvd_one] at hd
    simp [allDivisors, hd]
  | cons p ps ih =>
    have h : Nat.Prime p ∧ PrimeList ps := hp
    rw [List.prod_cons] at hd
    obtain ⟨x,y,hx,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    have mem := ih h.2 hy
    rw [allDivisors, List.mem_append]
    rcases (Nat.dvd_prime h.1).mp hx with a|a
    · exact Or.inl (by simpa [a] using mem)
    · exact Or.inr (List.mem_map.mpr ⟨y,mem,by rw [a]⟩)

def checkSpacing (k : ℕ) (ps : List ℕ) : Bool :=
  let D := allDivisors ps
  D.all fun d => D.all fun e => decide (d = e ∨ k * d ≤ e ∨ k * e ≤ d)

theorem spacing_of_list {k s : ℕ} (ps : List ℕ) (hp : PrimeList ps)
    (prod : ps.prod = s) (test : checkSpacing k ps = true) : Separated k s := by
  subst s
  intro d e hd he a b
  simp only [checkSpacing, List.all_eq_true, decide_eq_true_eq] at test
  rcases test d (divisor_mem hp hd) e (divisor_mem hp he) with eq|x|y
  · exact eq
  · exact (Nat.not_lt_of_ge x b).elim
  · exact (Nat.not_lt_of_ge y a).elim

#print axioms spacing_of_list
end Erdos302.Scale
