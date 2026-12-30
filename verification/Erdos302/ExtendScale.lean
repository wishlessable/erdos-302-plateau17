import Erdos302.ExtendSpacing
import Erdos302.Extremal

/-!
Scale a local replacement. At a plateau, only newly inserted labels
matter. A repair inserting no label beyond r needs divisor separation
m+r, potentially substantially below the full separation 2m.
-/
namespace Erdos302.Scale
open Finset

theorem triple_mul {s a b c : ℕ} (hs : 0 < s) :
    Triple (s*a) (s*b) (s*c) ↔ Triple a b c := by
  constructor
  · rintro ⟨pa,ab,bc,eq⟩
    refine ⟨Nat.pos_of_dvd_of_pos (dvd_mul_left a s) pa,
      Nat.lt_of_mul_lt_mul_left ab,Nat.lt_of_mul_lt_mul_left bc,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hs hs)
    calc
      s*s*(b*c) = s*b*(s*c) := by ring
      _ = s*a*(s*b+s*c) := eq
      _ = s*s*(a*(b+c)) := by ring
  · rintro ⟨pa,ab,bc,eq⟩
    refine ⟨Nat.mul_pos hs pa,Nat.mul_lt_mul_of_pos_left ab hs,
      Nat.mul_lt_mul_of_pos_left bc hs,?_⟩
    calc
      s*b*(s*c) = s*s*(b*c) := by ring
      _ = s*s*(a*(b+c)) := by rw [eq]
      _ = s*a*(s*b+s*c) := by ring

def piece (m s : ℕ) (S : Finset ℕ) :=
  (range (m+1)).filter (fun i => s*i ∈ S)

def outside (s : ℕ) (S : Finset ℕ) := S.filter (fun x => ¬ s ∣ x)

def stitch (s : ℕ) (S T : Finset ℕ) :=
  outside s S ∪ T.image (fun i => s*i)

theorem piece_good {n s : ℕ} (m : ℕ) {S : Finset ℕ} (hs : 0 < s)
    (h : Good n S) : Good m (piece m s S) := by
  constructor
  · intro x hx
    obtain ⟨mem,sx⟩ := mem_filter.mp hx
    have pos := (h.1 _ sx).1
    exact ⟨Nat.pos_of_dvd_of_pos (dvd_mul_left x s) pos,
      Nat.le_of_lt_succ (mem_range.mp mem)⟩
  · intro a b c t ha hb hc
    exact h.2 _ _ _ ((triple_mul hs).mpr t)
      (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2

theorem stitch_size {n m s d : ℕ} {S T : Finset ℕ} (hs : 0 < s) (h : Good n S)
    (cap : n < (m+1)*s) (gain : (piece m s S).card + d ≤ T.card) :
    S.card + d ≤ (stitch s S T).card := by
  have sub : S ⊆ outside s S ∪ (piece m s S).image (fun i => s*i) := by
    intro x hx
    by_cases dx : s ∣ x
    · obtain ⟨i,rfl⟩ := dx
      have ht := lt_of_le_of_lt (h.1 _ hx).2 cap
      rw [Nat.mul_comm (m+1) s] at ht
      have boundI : i < m+1 := Nat.lt_of_mul_lt_mul_left ht
      exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr boundI,hx⟩,rfl⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,dx⟩)
  have dis : Disjoint (outside s S) (T.image (fun i => s*i)) := by
    apply disjoint_left.mpr
    intro x hx hi
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hx).2 (dvd_mul_right s i)
  have ub := (card_le_card sub).trans (card_union_le _ _)
  have cost : ((piece m s S).image (fun i => s*i)).card ≤ (piece m s S).card := card_image_le
  have inj : Function.Injective (fun i : ℕ => s*i) :=
    fun _ _ eq => Nat.eq_of_mul_eq_mul_left hs eq
  rw [stitch,card_union_of_disjoint dis,card_image_of_injective T inj]
  omega

theorem stitch_good {n N q s k : ℕ} {S T : Finset ℕ} (hs : 0 < s)
    (sep : Separated k s) (h : Good n S) (ok : Good q T)
    (outer : ∀ x ∈ S, ¬ s ∣ x → x ≤ N) (inner : q*s ≤ N)
    (safe : ∀ i ∈ T, s*i ∈ S ∨ s*i + N < k*s ∨ 2*N ≤ k*s) :
    Good N (stitch s S T) := by
  let U := stitch s S T
  have boundU : ∀ x ∈ U, 0 < x ∧ x ≤ N := by
    intro x hx
    rcases mem_union.mp hx with ho|hi
    · obtain ⟨old,nd⟩ := mem_filter.mp ho
      exact ⟨(h.1 x old).1,outer x old nd⟩
    · obtain ⟨i,mem,rfl⟩ := mem_image.mp hi
      obtain ⟨pos,le⟩ := ok.1 _ mem
      have inc := Nat.mul_le_mul_left s le
      rw [Nat.mul_comm s q] at inc
      exact ⟨Nat.mul_pos hs pos,inc.trans inner⟩
  have added : ∀ x ∈ U, x ∉ S → s ∣ x ∧ (x + N < k*s ∨ 2*N ≤ k*s) := by
    intro x hx new
    rcases mem_union.mp hx with ho|hi
    · exact False.elim (new (mem_filter.mp ho).1)
    · obtain ⟨i,mem,rfl⟩ := mem_image.mp hi
      exact ⟨dvd_mul_right s i,(safe i mem).resolve_left new⟩
  have read : ∀ x ∈ U, s ∣ x → ∃ i ∈ T, s*i = x := by
    intro x hx div
    rcases mem_union.mp hx with ho|hi
    · exact False.elim ((mem_filter.mp ho).2 div)
    · exact mem_image.mp hi
  refine ⟨boundU,?_⟩
  intro a b c tr ha hb hc
  have cap := (boundU c hc).2
  have bc := tr.2.2.1
  have pos := tr.1
  have ab := tr.2.1
  have all : s ∣ a ∧ s ∣ b ∧ s ∣ c := by
    apply same_block hs sep tr
    by_cases aS : a ∈ S
    · by_cases bS : b ∈ S
      · have cS : c ∉ S := h.2 a b c tr aS bS
        obtain ⟨dc,le⟩ := added c hc cS
        exact .inr ⟨.inr dc,by omega⟩
      · obtain ⟨db,le⟩ := added b hb bS
        exact .inr ⟨.inl db,by omega⟩
    · obtain ⟨da,le⟩ := added a ha aS
      exact .inl ⟨da,by omega⟩
  obtain ⟨u,hu,rfl⟩ := read a ha all.1
  obtain ⟨v,hv,rfl⟩ := read b hb all.2.1
  obtain ⟨w,hw,rfl⟩ := read c hc all.2.2
  exact ok.2 u v w ((triple_mul hs).mp tr) hu hv hw

/-- At height m the top can be removed at no cost by adding labels at most r. -/
def Repairable (m r : ℕ) : Prop :=
  ∀ {S : Finset ℕ}, Good m S →
    ∃ T : Finset ℕ, Good (m-1) T ∧ S.card ≤ T.card ∧ ∀ x ∈ T, x ≤ r ∨ x ∈ S

lemma monotone_step (N : ℕ) : f (N-1) ≤ f N := by
  obtain ⟨S,h,eq⟩ := optimum (N-1)
  rw [← eq]
  apply bound
  refine ⟨?_,h.2⟩
  intro x hx
  have := h.1 x hx
  omega

theorem transfer {m r s : ℕ} (hm : 0 < m) (hs : 0 < s)
    (repair : Repairable m r) (sep : Separated (m+r) s) :
    f (m*s) = f (m*s-1) := by
  refine le_antisymm ?_ (monotone_step _)
  obtain ⟨S,h,eq⟩ := optimum (m*s)
  obtain ⟨T,ok,le,small⟩ := repair (piece_good m hs h)
  have size : S.card + 0 ≤ (stitch s S T).card :=
    stitch_size hs h (by rw [Nat.add_mul,Nat.one_mul]; omega) le
  have good : Good (m*s-1) (stitch s S T) := by
    apply stitch_good hs sep h ok
    · intro x hx nd
      have boundX := (h.1 x hx).2
      have ne : x ≠ m*s := fun ex => nd (ex.symm ▸ dvd_mul_left s m)
      omega
    · rw [Nat.sub_mul,Nat.one_mul]
      omega
    · intro i hi
      rcases small i hi with limit|old
      · have b := Nat.mul_le_mul_left s limit
        rw [Nat.mul_comm s r] at b
        have := Nat.mul_pos hm hs
        rw [Nat.add_mul]
        omega
      · exact .inl (mem_filter.mp old).2
  have := bound good
  omega

#print axioms stitch_good
#print axioms transfer
end Erdos302.Scale
