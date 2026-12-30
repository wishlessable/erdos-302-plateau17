import Mathlib.Data.Finset.Card

namespace Erdos302
/-- A witness to a forbidden reciprocal triple, in integer form. -/
def Triple (a b c : ℕ) : Prop :=
  0 < a ∧ a < b ∧ b < c ∧ b * c = a * (b + c)

theorem firstTriple : Triple 2 3 6 := by
  unfold Triple
  decide

/-- One new vertex can raise a finite independent set's size by at most one. -/
theorem oneStep (s : Finset ℕ) (n : ℕ) :
    s.card ≤ (s.erase n).card + 1 := by
  by_cases h : n ∈ s
  · rw [Finset.card_erase_add_one h]
  · rw [Finset.erase_eq_of_notMem h]
    exact Nat.le_succ _
#print axioms oneStep
#print axioms firstTriple
end Erdos302
