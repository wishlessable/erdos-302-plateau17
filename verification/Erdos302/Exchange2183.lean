import Erdos302.FileProof
import Erdos302.ExtendFamily

/-! Reuse the 2178 obstruction by two elementary exchanges on the projected rows. -/
namespace Erdos302.Reduction
open Finset Dual

abbrev Rows := List (List ℕ)
def Covers (G : Rows) (C : Finset ℕ) : Prop := ∀ e ∈ G, ∃ i ∈ e, i ∈ C

def replacement (G : Rows) (w x z : ℕ) : Bool :=
  G.all fun e => decide (w ∉ e ∨ 572 ∈ e ∨ (x ∈ e ∧ z ∈ e))

def Strong (G : Rows) : Prop :=
  ∀ C : Finset ℕ, InRange C 3120 → Covers G C →
    (330 ∈ C ∨ 555 ∈ C) → 572 ∈ C → 381 < C.card

theorem replace {G : Rows} {C : Finset ℕ} (ok : InRange C 3120)
    (met : Covers G C) (pair : 330 ∈ C ∨ 555 ∈ C) (small : C.card ≤ 381)
    (old : Strong G) {w x z : ℕ} (test : replacement G w x z = true)
    (ne : w ≠ 330 ∧ w ≠ 555) (dif : w ≠ x ∧ w ≠ z) (wc : w ∈ C) :
    x ∉ C ∧ z ∉ C := by
  have impossible : ¬ (x ∈ C ∨ z ∈ C) := by
    intro alternative
    let D := insert 572 (C.erase w)
    have size : D.card ≤ C.card := by
      have := card_insert_le 572 (C.erase w)
      have := card_erase_add_one wc
      unfold D
      omega
    have inside : InRange D 3120 := by
      intro i hi
      rcases mem_insert.mp hi with rfl | inE
      · decide
      · exact ok i (mem_of_mem_erase inE)
    have keep (i : ℕ) (hi : i ∈ C) (neq : w ≠ i) : i ∈ D :=
      mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm neq,hi⟩)
    have dp : 330 ∈ D ∨ 555 ∈ D :=
      pair.imp (fun h => keep _ h ne.1) (fun h => keep _ h ne.2)
    have dc : Covers G D := by
      intro e he
      obtain ⟨i,ie,ic⟩ := met e he
      by_cases eq : w = i
      · subst i
        have hx := List.all_eq_true.mp test e he
        simp only [decide_eq_true_eq] at hx
        rcases hx with miss | hit | both
        · exact (miss ie).elim
        · exact ⟨572,hit,mem_insert_self _ _⟩
        · rcases alternative with u|v
          · exact ⟨x,both.1,keep _ u dif.1⟩
          · exact ⟨z,both.2,keep _ v dif.2⟩
      · exact ⟨i,ie,keep i ic eq⟩
    exact (Nat.not_lt_of_ge (size.trans small)) (old D inside dc dp (mem_insert_self _ _))
  exact ⟨fun h => impossible (.inl h),fun h => impossible (.inr h)⟩

theorem group {G : Rows} {C : Finset ℕ} (ok : InRange C 3120)
    (met : Covers G C) (pair : 330 ∈ C ∨ 555 ∈ C) (small : C.card ≤ 381)
    (old : Strong G) {u v x y z : ℕ} (row : [u,572,v] ∈ G)
    (t : replacement G u x z = true) (s : replacement G v y z = true)
    (ne : (u ≠ 330 ∧ u ≠ 555) ∧ (v ≠ 330 ∧ v ≠ 555))
    (dif : (u ≠ x ∧ u ≠ z) ∧ (v ≠ y ∧ v ≠ z)) :
    z ∉ C ∧ (x ∉ C ∨ y ∉ C) := by
  obtain ⟨i,hi,ic⟩ := met _ row
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl
  · have r := replace ok met pair small old t ne.1 dif.1 ic
    exact ⟨r.2,.inl r.1⟩
  · exact ((Nat.not_lt_of_ge small) (old C ok met pair ic)).elim
  · have r := replace ok met pair small old s ne.2 dif.2 ic
    exact ⟨r.2,.inr r.1⟩

def impossible (G : Rows) (no : List ℕ) : Prop :=
  ∀ C : Finset ℕ, InRange C 3120 → Covers G C → (∀ i ∈ no, i ∉ C) → 381 < C.card

theorem case_proof {G : Rows} {no : List ℕ} {data : String}
    (test : checkLifted 3120 381 G no data = true) : impossible G no :=
  fun _ ok met exc => lifted_sound ok met exc test

theorem old_proof {G : Rows} {data : String}
    (test : checkLifted 3120 381 (G ++ [[572],[330,555]]) [] data = true) : Strong G := by
  intro C ok met pair yes
  apply lifted_sound ok _ (no := []) (by simp) test
  intro e he
  rcases List.mem_append.mp he with h|h
  · exact met e h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl
    · exact ⟨572,by simp,yes⟩
    · rcases pair with x|y
      · exact ⟨330,by simp,x⟩
      · exact ⟨555,by simp,y⟩

theorem lower_cost {G : Rows} {C : Finset ℕ} (ok : InRange C 3120) (met : Covers G C)
    (old : Strong G) (exclude : impossible G [330,555])
    (first : [451,572,2132] ∈ G ∧ replacement G 451 330 1230 = true ∧
      replacement G 2132 780 1230 = true)
    (second : [403,572,1364] ∈ G ∧ replacement G 403 234 558 = true ∧
      replacement G 1364 396 558 = true)
    (b0 : impossible G [572,1230,558,330,234])
    (b1 : impossible G [572,1230,558,330,396])
    (b2 : impossible G [572,1230,558,780,234])
    (b3 : impossible G [572,1230,558,780,396]) :
    381 < C.card := by
  by_contra! small
  have pair : 330 ∈ C ∨ 555 ∈ C := by
    by_contra! no
    have h := exclude C ok met (by simp [no.1,no.2])
    omega
  have no : 572 ∉ C := fun h => (Nat.not_lt_of_ge small) (old C ok met pair h)
  have ⟨a,u⟩ := group ok met pair small old first.1 first.2.1 first.2.2 (by decide) (by decide)
  have ⟨b,v⟩ := group ok met pair small old second.1 second.2.1 second.2.2 (by decide) (by decide)
  rcases u with x|x <;> rcases v with y|y
  · have := b0 C ok met (by simp [no,a,b,x,y])
    omega
  · have := b1 C ok met (by simp [no,a,b,x,y])
    omega
  · have := b2 C ok met (by simp [no,a,b,x,y])
    omega
  · have := b3 C ok met (by simp [no,a,b,x,y])
    omega

#print axioms lower_cost
end Erdos302.Reduction
