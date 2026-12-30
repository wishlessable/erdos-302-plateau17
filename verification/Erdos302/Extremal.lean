import Erdos302.Smoke
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

namespace Erdos302
open Finset

def Good (n : ℕ) (S : Finset ℕ) : Prop :=
  (∀ x ∈ S, 0 < x ∧ x ≤ n) ∧
  ∀ a b c : ℕ, Triple a b c → a ∈ S → b ∈ S → c ∈ S → False

private theorem attains (n : ℕ) :
    ∃ S, Good n S ∧ ∀ T, Good n T → T.card ≤ S.card := by
  classical
  let B := ((range (n+1)).powerset).filter (Good n)
  have mem : ∀ T, T ∈ B ↔ Good n T := by
    intro T
    simp only [B,mem_filter,mem_powerset]
    exact ⟨And.right, fun h => ⟨fun x hx => mem_range.mpr (Nat.lt_succ_of_le (h.1 x hx).2),h⟩⟩
  have nonempty : B.Nonempty := ⟨∅,(mem ∅).mpr (by simp [Good])⟩
  obtain ⟨S,hS,hmax⟩ := B.exists_max_image card nonempty
  exact ⟨S,(mem S).mp hS,fun T hT => hmax T ((mem T).mpr hT)⟩

noncomputable def f (n : ℕ) : ℕ := (Classical.choose (attains n)).card

theorem optimum (n : ℕ) : ∃ S, Good n S ∧ S.card = f n :=
  ⟨_,(Classical.choose_spec (attains n)).1,rfl⟩

theorem bound {n : ℕ} {S : Finset ℕ} (h : Good n S) : S.card ≤ f n :=
  (Classical.choose_spec (attains n)).2 S h

lemma atMostOne (n : ℕ) : f n ≤ f (n-1) + 1 := by
  obtain ⟨S,h,eq⟩ := optimum n
  have ok : Good (n-1) (S.erase n) := by
    constructor
    · intro x hx
      obtain ⟨ne,mem⟩ := mem_erase.mp hx
      obtain ⟨pos,le⟩ := h.1 x mem
      omega
    · intro a b c t aS bS cS
      exact h.2 a b c t (mem_of_mem_erase aS) (mem_of_mem_erase bS) (mem_of_mem_erase cS)
  have := bound ok
  have := oneStep S n
  omega

theorem addTop {n y : ℕ} (hn : 0 < n) (block : ∀ a b, Triple a b n → b = y)
    {S : Finset ℕ} (h : Good (n-1) S) (cardS : S.card = f (n-1)) (absent : y ∉ S) :
    f n = f (n-1)+1 := by
  have outside : n ∉ S := by
    intro hnS
    have := (h.1 n hnS).2
    omega
  have ok : Good n (insert n S) := by
    constructor
    · intro x hx
      rcases mem_insert.mp hx with rfl | mem
      · exact ⟨hn,le_rfl⟩
      · obtain ⟨pos,le⟩ := h.1 x mem
        omega
    · intro a b c t aS bS cS
      have ab := t.2.1
      have bc := t.2.2.1
      rcases mem_insert.mp cS with rfl | hc
      · have := block a b t
        exact absent (this ▸ (mem_insert.mp bS).resolve_left bc.ne)
      · have := (h.1 c hc).2
        exact h.2 a b c t ((mem_insert.mp aS).resolve_left (by omega))
          ((mem_insert.mp bS).resolve_left (by omega)) hc
  have lower := bound ok
  rw [card_insert_of_notMem outside,cardS] at lower
  exact le_antisymm (atMostOne n) lower

lemma swap {n x y : ℕ} (hx : 0 < x ∧ x ≤ n) (ne : x ≠ y)
    (leaf : ∀ a b c, Triple a b c → c ≤ n → (a=x ∨ b=x ∨ c=x) → c=y)
    {S : Finset ℕ} (h : Good n S) (xS : x ∉ S) (yS : y ∈ S) :
    ∃ T, Good n T ∧ T.card = S.card ∧ y ∉ T := by
  let T := insert x (S.erase y)
  have absent : y ∉ T := by simp [T,Ne.symm ne]
  have sz : T.card = S.card := by
    have u : x ∉ S.erase y := fun e => xS (mem_of_mem_erase e)
    exact (card_insert_of_notMem u).trans (card_erase_add_one yS)
  have rangeT : ∀ v ∈ T, 0 < v ∧ v ≤ n := by
    intro v hv
    rcases mem_insert.mp hv with rfl|hm
    · exact hx
    · exact h.1 v (mem_of_mem_erase hm)
  refine ⟨T,⟨rangeT,?_⟩,sz,absent⟩
  intro a b c t aT bT cT
  by_cases hit : a=x ∨ b=x ∨ c=x
  · exact absent ((leaf a b c t (rangeT c cT).2 hit) ▸ cT)
  · push_neg at hit
    exact h.2 a b c t (mem_of_mem_erase ((mem_insert.mp aT).resolve_left hit.1))
      (mem_of_mem_erase ((mem_insert.mp bT).resolve_left hit.2.1))
      (mem_of_mem_erase ((mem_insert.mp cT).resolve_left hit.2.2))
#print axioms addTop
#print axioms swap
end Erdos302
