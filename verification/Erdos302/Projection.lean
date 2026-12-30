import Erdos302.Extremal

/-!
The file formal/projection-data.txt starts with an array of labels, then one
row a b c x₁ ... xₖ per desired constraint.  Only a bounded forbidden triple
and containment of its three images in [x₁,...,xₖ] are needed.  No property
of the heuristic that found this table is assumed in the proof.
-/

namespace Erdos302
open Finset
namespace Projection

def validRow (N : ℕ) (π : ℕ → ℕ) : List ℕ → Bool
  | a :: b :: c :: e =>
    decide (0 < a ∧ a < b ∧ b < c ∧ b * c = a * (b + c) ∧ c ≤ N ∧
      π a ∈ e ∧ π b ∈ e ∧ π c ∈ e)
  | _ => false

def interval (N : ℕ) := (Finset.range (N+1)).erase 0

lemma mem_interval {x N : ℕ} : x ∈ interval N ↔ 0 < x ∧ x ≤ N := by
  simp only [interval, mem_erase, mem_range]
  omega

theorem row_hit {N : ℕ} {S : Finset ℕ} (h : Good N S) (π : ℕ → ℕ) (row : List ℕ)
    (ok : validRow N π row = true) :
    ∃ x ∈ row.drop 3, x ∈ ((interval N \ S).image π) := by
  match row with
  | a :: b :: c :: e =>
    simp only [validRow, decide_eq_true_eq] at ok
    obtain ⟨pa,ab,bc,eq,cn,ea,eb,ec⟩ := ok
    change ∃ x ∈ e, x ∈ ((interval N \ S).image π)
    by_cases ha : a ∈ S
    · by_cases hb : b ∈ S
      · have hc : c ∉ S := h.2 a b c ⟨pa,ab,bc,eq⟩ ha hb
        exact ⟨π c,ec,mem_image_of_mem π (mem_sdiff.mpr ⟨mem_interval.mpr (by omega),hc⟩)⟩
      · exact ⟨π b,eb,mem_image_of_mem π (mem_sdiff.mpr ⟨mem_interval.mpr (by omega),hb⟩)⟩
    · exact ⟨π a,ea,mem_image_of_mem π (mem_sdiff.mpr ⟨mem_interval.mpr (by omega),ha⟩)⟩
  | [] | [_] | [_,_] => simp [validRow] at ok

/-- Projecting the complement of a good set gives a cover at no extra cost. -/
theorem sound {N : ℕ} {S : Finset ℕ} (h : Good N S) (π : ℕ → ℕ) (rows : List (List ℕ))
    (ok : rows.all (validRow N π) = true) :
    ∃ C : Finset ℕ, S.card + C.card ≤ N ∧
      ∀ e ∈ rows.map (List.drop 3), ∃ x ∈ e, x ∈ C := by
  refine ⟨(interval N \ S).image π,?_,?_⟩
  · have sub : S ⊆ interval N := fun x hx => mem_interval.mpr (h.1 x hx)
    have zero : 0 ∈ range (N+1) := mem_range.mpr (by omega)
    have cardI : (interval N).card = N := by
      have t := card_erase_add_one zero
      rw [card_range] at t
      unfold interval
      omega
    have eq := card_sdiff_add_card_eq_card sub
    have le : ((interval N \ S).image π).card ≤ (interval N \ S).card := card_image_le
    omega
  · intro e he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    exact row_hit h π r (List.all_eq_true.mp ok r hr)

end Projection
#print axioms Projection.sound
end Erdos302
