import Erdos302.Exact17
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Erdos302
theorem reciprocal_iff {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    1 / a = 1 / b + 1 / c ↔ b * c = a * (b + c) := by
  field_simp
  ring_nf

theorem factor_iff (a b c : ℤ) :
    b * c = a * (b + c) ↔ (b - a) * (c - a) = a ^ 2 := by
  constructor <;> intro h <;> linarith
#print axioms reciprocal_iff
#print axioms factor_iff
end Erdos302

namespace Erdos302

def UnitFree (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
    1 / (a : ℚ) ≠ 1 / (b : ℚ) + 1 / (c : ℚ)

theorem good_iff (N : ℕ) (S : Finset ℕ) :
    Good N S ↔ (∀ x ∈ S, 0 < x ∧ x ≤ N) ∧ UnitFree S := by
  have translate {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
      1 / (a : ℚ) = 1 / (b : ℚ) + 1 / (c : ℚ) ↔ b*c = a*(b+c) := by
    rw [reciprocal_iff (by positivity) (by positivity) (by positivity)]
    norm_cast
  constructor
  · rintro ⟨rangeS,avoid⟩
    refine ⟨rangeS,?_⟩
    intro a ha b hb c hc _ _ ne eq
    have pa := (rangeS a ha).1
    have pb := (rangeS b hb).1
    have pc := (rangeS c hc).1
    have clear := (translate pa pb pc).mp eq
    have ab : a < b := Nat.lt_of_mul_lt_mul_right (a:=c) (by nlinarith [Nat.mul_pos pa pb])
    have ac : a < c := Nat.lt_of_mul_lt_mul_right (a:=b) (by nlinarith [Nat.mul_pos pa pc])
    rcases lt_or_gt_of_ne ne with bc|cb
    · exact avoid a b c ⟨pa,ab,bc,clear⟩ ha hb hc
    · exact avoid a c b ⟨pa,ac,cb,by rw [mul_comm c b,add_comm c b,clear]⟩ ha hc hb
  · rintro ⟨rangeS,avoid⟩
    refine ⟨rangeS,?_⟩
    rintro a b c ⟨pa,ab,bc,clear⟩ ha hb hc
    exact avoid a ha b hb c hc ab.ne (ab.trans bc).ne bc.ne
      ((translate pa (rangeS b hb).1 (rangeS c hc).1).mpr clear)

theorem actual_maximum (N : ℕ) :
    IsGreatest {k : ℕ | ∃ S : Finset ℕ,
      (∀ x ∈ S, 0 < x ∧ x ≤ N) ∧ UnitFree S ∧ S.card = k} (f N) := by
  constructor
  · obtain ⟨S,h,rfl'⟩ := optimum N
    obtain ⟨hb,hu⟩ := (good_iff N S).mp h
    exact ⟨S,hb,hu,rfl'⟩
  · rintro _ ⟨T,hr,hu,rfl⟩
    exact bound ((good_iff N T).mpr ⟨hr,hu⟩)

#print axioms actual_maximum
end Erdos302

namespace Erdos302
/-- A single cardinality is the maximum in the rational formulation at every index. -/
theorem rational_plateau17 (j : ℕ) (hj : j ≤ 17) :
    IsGreatest {r : ℕ | ∃ S : Finset ℕ,
      (∀ t ∈ S, 0 < t ∧ t ≤ 2233365172411075715793213143109377336206026306026232679843983132615124316704522513 + j) ∧ UnitFree S ∧ S.card = r}
      (f 2233365172411075715793213143109377336206026306026232679843983132615124316704522513) := by
  have h := actual_maximum (2233365172411075715793213143109377336206026306026232679843983132615124316704522513 + j)
  rw [Endpoints17.exact_plateau.2.1 j hj] at h
  exact h

#print axioms rational_plateau17
end Erdos302
