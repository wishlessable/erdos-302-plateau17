import Erdos302.Local
import Erdos302.LocalPrimes

namespace Erdos302.Exchange
open Local LocalPrimes

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace At233954293969978
private def C : Finset ℕ := {233954293969978, 56037542204218, 66639354790836, 51865910224572}
private def X : Finset ℕ := {83657469589571, 130222473520834, 193730845854059, 78843343597982, 93452240100292, 232261351666077, 78678795534028, 152193518103261}
private def rows : List Row := [(83657469589571, 130222473520834, 233954293969978),
  (56037542204218, 78843343597982, 193730845854059),
  (66639354790836, 93452240100292, 232261351666077),
  (51865910224572, 78678795534028, 152193518103261)]

private theorem guard0 : protectedAt 233954293969978 C 83657469589571 :=
  protect [467, 839, 41759, 5113] ⟨cert467, cert839, cert41759, cert5113, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem guard1 : protectedAt 233954293969978 C 130222473520834 :=
  protect [2, 467, 653, 41759, 5113] ⟨cert2, cert467, cert653, cert41759, cert5113, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem guard2 : protectedAt 233954293969978 C 193730845854059 :=
  protect [281, 41759, 16509821] ⟨cert281, cert41759, cert16509821, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem guard3 : protectedAt 233954293969978 C 78843343597982 :=
  protect [2, 467, 5113, 16509821] ⟨cert2, cert467, cert5113, cert16509821, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem guard4 : protectedAt 233954293969978 C 93452240100292 :=
  protect [2, 2, 31, 41759, 18047537] ⟨cert2, cert2, cert31, cert41759, cert18047537, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem guard5 : protectedAt 233954293969978 C 232261351666077 :=
  protect [3, 839, 5113, 18047537] ⟨cert3, cert839, cert5113, cert18047537, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem guard6 : protectedAt 233954293969978 C 78678795534028 :=
  protect [2, 2, 31, 41759, 15194483] ⟨cert2, cert2, cert31, cert41759, cert15194483, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem guard7 : protectedAt 233954293969978 C 152193518103261 :=
  protect [3, 653, 5113, 15194483] ⟨cert3, cert653, cert5113, cert15194483, trivial⟩ (by decide +kernel) (by decide +kernel)

theorem flat : f 233954293969978 = f 233954293969977 := by
  refine flat_of_exchange rows C X (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  intro z hz
  simp only [X, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact guard0
  · exact guard1
  · exact guard2
  · exact guard3
  · exact guard4
  · exact guard5
  · exact guard6
  · exact guard7

#print axioms flat
end At233954293969978

namespace At1578885406071658
private def C : Finset ℕ := {1578885406071658, 400812346701418, 436087839874836, 341708123186652}
private def X : Finset ℕ := {571398783098411, 895469159698354, 1492134076856699, 548019657643022, 620774743956772, 1465790541493197, 526395027268588, 973937257310541}
private def rows : List Row := [(571398783098411, 895469159698354, 1578885406071658),
  (400812346701418, 548019657643022, 1492134076856699),
  (436087839874836, 620774743956772, 1465790541493197),
  (341708123186652, 526395027268588, 973937257310541)]

private theorem guard0 : protectedAt 1578885406071658 C 571398783098411 :=
  protect [739, 1303, 72287, 8209] ⟨cert739, cert1303, cert72287, cert8209, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem guard1 : protectedAt 1578885406071658 C 895469159698354 :=
  protect [2, 739, 1021, 72287, 8209] ⟨cert2, cert739, cert1021, cert72287, cert8209, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem guard2 : protectedAt 1578885406071658 C 1492134076856699 :=
  protect [457, 72287, 45168061] ⟨cert457, cert72287, cert45168061, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem guard3 : protectedAt 1578885406071658 C 548019657643022 :=
  protect [2, 739, 8209, 45168061] ⟨cert2, cert739, cert8209, cert45168061, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem guard4 : protectedAt 1578885406071658 C 620774743956772 :=
  protect [2, 2, 47, 72287, 45678937] ⟨cert2, cert2, cert47, cert72287, cert45678937, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem guard5 : protectedAt 1578885406071658 C 1465790541493197 :=
  protect [3, 1303, 8209, 45678937] ⟨cert3, cert1303, cert8209, cert45678937, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem guard6 : protectedAt 1578885406071658 C 526395027268588 :=
  protect [2, 2, 47, 72287, 38734123] ⟨cert2, cert2, cert47, cert72287, cert38734123, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem guard7 : protectedAt 1578885406071658 C 973937257310541 :=
  protect [3, 1021, 8209, 38734123] ⟨cert3, cert1021, cert8209, cert38734123, trivial⟩ (by decide +kernel) (by decide +kernel)

theorem flat : f 1578885406071658 = f 1578885406071657 := by
  refine flat_of_exchange rows C X (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  intro z hz
  simp only [X, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact guard0
  · exact guard1
  · exact guard2
  · exact guard3
  · exact guard4
  · exact guard5
  · exact guard6
  · exact guard7

#print axioms flat
end At1578885406071658

namespace At9665050421382898
private def C : Finset ℕ := {9665050421382898, 2322850134727378, 2748190701700956, 2139763615009572}
private def X : Finset ℕ := {3458429859840971, 5385523191363754, 8024408020740299, 3269193722966582, 3849501563188972, 9605974817905077, 3241074476497588, 6297162300729021}
private def rows : List Row := [(3458429859840971, 5385523191363754, 9665050421382898),
  (2322850134727378, 3269193722966582, 8024408020740299),
  (2748190701700956, 3849501563188972, 9605974817905077),
  (2139763615009572, 3241074476497588, 6297162300729021)]

private theorem guard0 : protectedAt 9665050421382898 C 3458429859840971 :=
  protect [1193, 2141, 105019, 12893] ⟨cert1193, cert2141, cert105019, cert12893, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem guard1 : protectedAt 9665050421382898 C 5385523191363754 :=
  protect [2, 1193, 1667, 105019, 12893] ⟨cert2, cert1193, cert1667, cert105019, cert12893, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem guard2 : protectedAt 9665050421382898 C 8024408020740299 :=
  protect [719, 105019, 106271359] ⟨cert719, cert105019, cert106271359, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem guard3 : protectedAt 9665050421382898 C 3269193722966582 :=
  protect [2, 1193, 12893, 106271359] ⟨cert2, cert1193, cert12893, cert106271359, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem guard4 : protectedAt 9665050421382898 C 3849501563188972 :=
  protect [2, 2, 79, 105019, 115997743] ⟨cert2, cert2, cert79, cert105019, cert115997743, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem guard5 : protectedAt 9665050421382898 C 9605974817905077 :=
  protect [3, 2141, 12893, 115997743] ⟨cert3, cert2141, cert12893, cert115997743, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem guard6 : protectedAt 9665050421382898 C 3241074476497588 :=
  protect [2, 2, 79, 105019, 97663897] ⟨cert2, cert2, cert79, cert105019, cert97663897, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem guard7 : protectedAt 9665050421382898 C 6297162300729021 :=
  protect [3, 1667, 12893, 97663897] ⟨cert3, cert1667, cert12893, cert97663897, trivial⟩ (by decide +kernel) (by decide +kernel)

theorem flat : f 9665050421382898 = f 9665050421382897 := by
  refine flat_of_exchange rows C X (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  intro z hz
  simp only [X, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact guard0
  · exact guard1
  · exact guard2
  · exact guard3
  · exact guard4
  · exact guard5
  · exact guard6
  · exact guard7

#print axioms flat
end At9665050421382898

end Erdos302.Exchange
