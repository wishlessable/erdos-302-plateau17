import Erdos302.Exchange2183

/-! A direct finite proof for the new base 2183.
The 2178 tree is rechecked against the projected edges plus two assumptions.
The five other trees and the exchanges in Reduction.lower_cost discharge them. -/
namespace Erdos302.Bound2183
open Reduction Dual FileProof

private def source : String := include_str ".."/"formal"/"runs"/"b2183-projection.txt"
private def G : Reduction.Rows := (table source).tail.map (List.drop 3)

private theorem old : Strong G :=
  old_proof (data := include_str ".."/"formal"/"runs"/"old.txt") (by native_decide)

private theorem pair : impossible G [330,555] :=
  case_proof (data := include_str ".."/"formal"/"runs"/"pair.txt") (by native_decide)

private theorem no0 : impossible G [572,1230,558,330,234] :=
  case_proof (data := include_str ".."/"formal"/"runs"/"no0.txt") (by native_decide)

private theorem no1 : impossible G [572,1230,558,330,396] :=
  case_proof (data := include_str ".."/"formal"/"runs"/"no1.txt") (by native_decide)

private theorem no2 : impossible G [572,1230,558,780,234] :=
  case_proof (data := include_str ".."/"formal"/"runs"/"no2.txt") (by native_decide)

private theorem no3 : impossible G [572,1230,558,780,396] :=
  case_proof (data := include_str ".."/"formal"/"runs"/"no3.txt") (by native_decide)

theorem flat : f 2183 = f 2182 := by
  have lwr : FileProof.testLower 2182 1801
      (include_str ".."/"formal"/"runs"/"b2183.json") = true := by native_decide
  have low := FileProof.lower_sound lwr
  obtain ⟨S,hs,eq⟩ := optimum 2183
  have proj : (table source).tail.all
      (Projection.validRow 2183 (FileProof.project (table source))) = true := by native_decide
  obtain ⟨C,size,hits⟩ := Projection.sound hs _ _ proj
  have rng : G.all (fun e => e.all (fun i => decide (i < 3120))) = true := by native_decide
  obtain ⟨D,le,inside,met⟩ := restrict_cover (B := G) hits rng
  have cost := lower_cost (G := G) inside met old pair (by native_decide) (by native_decide)
    no0 no1 no2 no3
  exact le_antisymm (by omega) (Scale.monotone_step 2183)

#print axioms flat
end Erdos302.Bound2183
