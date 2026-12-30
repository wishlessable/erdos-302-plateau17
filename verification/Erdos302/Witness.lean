import Erdos302.Extremal

namespace Erdos302

/-- A direct test on every ordered pair of surviving denominators. -/
def pairTest (L : List ℕ) : Bool :=
  L.all fun c => L.all fun b =>
    if b < c then
      if (b*c) % (b+c) = 0 then !(L.contains (b*c / (b+c))) else true
    else true

def survivors (N : ℕ) (D : List ℕ) : List ℕ :=
  (List.range' 1 N).filter (fun x => !(D.contains x))

theorem witness_sound {N : ℕ} {D : List ℕ} (test : pairTest (survivors N D) = true) :
    (survivors N D).toFinset.card ≤ f N := by
  apply bound
  constructor
  · intro x hx
    have mem := (List.mem_filter.mp (List.mem_toFinset.mp hx)).1
    have := List.mem_range'.mp mem
    omega
  · rintro a b c ⟨ha,ab,bc,eq⟩ haS hbS hcS
    unfold pairTest at test
    have check := List.all_eq_true.mp (List.all_eq_true.mp test c
      (List.mem_toFinset.mp hcS)) b (List.mem_toFinset.mp hbS)
    have zero : b*c % (b+c) = 0 := by rw [eq,Nat.mul_mod_left]
    have quot : b*c / (b+c) = a := by rw [eq,Nat.mul_div_cancel _ (by omega : 0 < b+c)]
    simp [bc,zero,quot,List.mem_toFinset.mp haS] at check

#print axioms witness_sound
end Erdos302
