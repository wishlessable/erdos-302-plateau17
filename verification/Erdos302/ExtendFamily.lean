import Erdos302.ExtendScale

namespace Erdos302.Scale

theorem transfer_growth {m s : ℕ} (hm : 0 < m) (hs : 0 < s)
    (step : f m = f (m-1)+1) (sep : Separated (2*m) s) :
    f (m*s) = f (m*s-1)+1 := by
  refine le_antisymm (atMostOne _) ?_
  obtain ⟨S,h,eq⟩ := optimum (m*s-1)
  obtain ⟨T,ok,sizeT⟩ := optimum m
  have prior := bound (piece_good (m-1) hs h)
  have cap : m*s-1 < (m-1+1)*s := by
    rw [Nat.sub_add_cancel hm]
    have := Nat.mul_pos hm hs
    omega
  have sz : S.card + 1 ≤ (stitch s S T).card :=
    stitch_size hs h cap (by omega)
  have good : Good (m*s) (stitch s S T) := by
    apply stitch_good hs sep h ok
    · intro x hx _
      exact (h.1 _ hx).2.trans (Nat.sub_le _ _)
    · exact le_rfl
    · intro i _
      exact .inr (.inr (by rw [Nat.mul_assoc]))
  have := bound good
  omega

/-- A completely isolated scaled block copies the unscaled increment. -/
theorem scale_delta {m s : ℕ} (hm : 0 < m) (hs : 0 < s) (sep : Separated (2*m) s) :
    f (m*s) - f (m*s-1) = f m - f (m-1) := by
  have step := atMostOne m
  have monotone := monotone_step m
  by_cases same : f m = f (m-1)
  · have repair : Repairable m m := by
      intro S h
      obtain ⟨T,ok,size⟩ := optimum (m-1)
      have upper := bound h
      refine ⟨T,ok,by omega,?_⟩
      intro x hx
      exact .inl ((ok.1 x hx).2.trans (Nat.sub_le _ _))
    have result := transfer hm hs repair (by rw [← two_mul]; exact sep)
    omega
  · have result := transfer_growth hm hs (by omega) sep
    omega

#print axioms transfer_growth
#print axioms scale_delta
end Erdos302.Scale
