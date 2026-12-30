import Erdos302

/-!
An exact seventeen-step plateau for reciprocal-sum-free sets.
From verification/ run: lake env lean -DwarningAsError=true ../Theorem.lean

This file collects the conclusions in the notation of the paper. It does not
change the underlying development. The level-set statement includes both
directions, even for indices far from the displayed interval.
-/

namespace Erdos302.Paper17

def A : ℕ :=
  2233365172411075715793213143109377336206026306026232679843983132615124316704522513

def Sizes (n : ℕ) : Set ℕ :=
  {k : ℕ | ∃ S : Finset ℕ, (∀ x ∈ S, 0 < x ∧ x ≤ n) ∧ UnitFree S ∧ S.card = k}

theorem nondecreasing : Monotone f := by
  intro a b h
  obtain ⟨S, good, eq⟩ := optimum a
  rw [← eq]
  exact bound (S := S)
    ⟨fun x hx => ⟨(good.1 x hx).1, (good.1 x hx).2.trans h⟩, good.2⟩

/-- The two positive increments and all eighteen equal values. -/
theorem main_theorem :
    f A = f (A - 1) + 1 ∧
    (∀ j : ℕ, j ≤ 17 → f (A + j) = f A) ∧
    f (A + 18) = f (A + 17) + 1 :=
  Endpoints17.exact_plateau

/-- The entire level set of the value f(A). -/
theorem level_set (n : ℕ) : f n = f A ↔ A ≤ n ∧ n ≤ A + 17 := by
  obtain ⟨lo, flat, hi⟩ := main_theorem
  have last := flat 17 (by decide)
  constructor
  · intro eq
    constructor
    · by_contra h
      have h' := nondecreasing (show n ≤ A - 1 by omega)
      omega
    · by_contra h
      have h' := nondecreasing (show A + 18 ≤ n by omega)
      omega
  · rintro ⟨h₁, h₂⟩
    exact le_antisymm ((nondecreasing h₂).trans_eq last) (nondecreasing h₁)

/-- Direct statement about maxima in the rational formulation of Problem 302. -/
theorem rational_level_set (n : ℕ) :
    IsGreatest (Sizes n) (f A) ↔ A ≤ n ∧ n ≤ A + 17 := by
  have top : IsGreatest (Sizes n) (f n) := actual_maximum n
  rw [← level_set]
  constructor
  · intro h
    exact le_antisymm (h.2 top.1) (top.2 h.1)
  · intro h
    exact h ▸ top

#print axioms main_theorem
#print axioms level_set
#print axioms rational_level_set

end Erdos302.Paper17
