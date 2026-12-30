import Erdos302.FileProof
import Erdos302.ExtendFamily
import Erdos302.Exchange
import Erdos302.Base2183

namespace Erdos302.Runs17

theorem flat6 : f 6 = f 5 := by
  have upr : FileProof.testUpper 6 0
      (include_str ".."/"formal"/"runs"/"b6-projection.txt")
      (include_str ".."/"formal"/"runs"/"b6-proof.txt") = true := by native_decide
  have lwr : FileProof.testLower 5 5
      (include_str ".."/"formal"/"runs"/"b6.json") = true := by native_decide
  have h := FileProof.upper_sound upr
  have g := FileProof.lower_sound lwr
  exact le_antisymm (by omega) (Scale.monotone_step 6)

#print axioms flat6

theorem flat12 : f 12 = f 11 := by
  have upr : FileProof.testUpper 12 1
      (include_str ".."/"formal"/"runs"/"b12-projection.txt")
      (include_str ".."/"formal"/"runs"/"b12-proof.txt") = true := by native_decide
  have lwr : FileProof.testLower 11 10
      (include_str ".."/"formal"/"runs"/"b12.json") = true := by native_decide
  have h := FileProof.upper_sound upr
  have g := FileProof.lower_sound lwr
  exact le_antisymm (by omega) (Scale.monotone_step 12)

#print axioms flat12

theorem flat40 : f 40 = f 39 := by
  have upr : FileProof.testUpper 40 4
      (include_str ".."/"formal"/"runs"/"b40-projection.txt")
      (include_str ".."/"formal"/"runs"/"b40-proof.txt") = true := by native_decide
  have lwr : FileProof.testLower 39 35
      (include_str ".."/"formal"/"runs"/"b40.json") = true := by native_decide
  have h := FileProof.upper_sound upr
  have g := FileProof.lower_sound lwr
  exact le_antisymm (by omega) (Scale.monotone_step 40)

#print axioms flat40

theorem flat308 : f 308 = f 307 := by
  have upr : FileProof.testUpper 308 50
      (include_str ".."/"formal"/"runs"/"b308-projection.txt")
      (include_str ".."/"formal"/"runs"/"b308-proof.txt") = true := by native_decide
  have lwr : FileProof.testLower 307 257
      (include_str ".."/"formal"/"runs"/"b308.json") = true := by native_decide
  have h := FileProof.upper_sound upr
  have g := FileProof.lower_sound lwr
  exact le_antisymm (by omega) (Scale.monotone_step 308)

#print axioms flat308

theorem flat435 : f 435 = f 434 := by
  have upr : FileProof.testUpper 435 73
      (include_str ".."/"formal"/"runs"/"b435-projection.txt")
      (include_str ".."/"formal"/"runs"/"b435-proof.txt") = true := by native_decide
  have lwr : FileProof.testLower 434 361
      (include_str ".."/"formal"/"runs"/"b435.json") = true := by native_decide
  have h := FileProof.upper_sound upr
  have g := FileProof.lower_sound lwr
  exact le_antisymm (by omega) (Scale.monotone_step 435)

#print axioms flat435

theorem flat527 : f 527 = f 526 := by
  have upr : FileProof.testUpper 527 88
      (include_str ".."/"formal"/"runs"/"b527-projection.txt")
      (include_str ".."/"formal"/"runs"/"b527-proof.txt") = true := by native_decide
  have lwr : FileProof.testLower 526 438
      (include_str ".."/"formal"/"runs"/"b527.json") = true := by native_decide
  have h := FileProof.upper_sound upr
  have g := FileProof.lower_sound lwr
  exact le_antisymm (by omega) (Scale.monotone_step 527)

#print axioms flat527

theorem flat627 : f 627 = f 626 := by
  have upr : FileProof.testUpper 627 105
      (include_str ".."/"formal"/"runs"/"b627-projection.txt")
      (include_str ".."/"formal"/"runs"/"b627-proof.txt") = true := by native_decide
  have lwr : FileProof.testLower 626 521
      (include_str ".."/"formal"/"runs"/"b627.json") = true := by native_decide
  have h := FileProof.upper_sound upr
  have g := FileProof.lower_sound lwr
  exact le_antisymm (by omega) (Scale.monotone_step 627)

#print axioms flat627

theorem flat630 : f 630 = f 629 := by
  have upr : FileProof.testUpper 630 106
      (include_str ".."/"formal"/"runs"/"b630-projection.txt")
      (include_str ".."/"formal"/"runs"/"b630-proof.txt") = true := by native_decide
  have lwr : FileProof.testLower 629 523
      (include_str ".."/"formal"/"runs"/"b630.json") = true := by native_decide
  have h := FileProof.upper_sound upr
  have g := FileProof.lower_sound lwr
  exact le_antisymm (by omega) (Scale.monotone_step 630)

#print axioms flat630

theorem flat637 : f 637 = f 636 := by
  have upr : FileProof.testUpper 637 108
      (include_str ".."/"formal"/"runs"/"b637-projection.txt")
      (include_str ".."/"formal"/"runs"/"b637-proof.txt") = true := by native_decide
  have lwr : FileProof.testLower 636 528
      (include_str ".."/"formal"/"runs"/"b637.json") = true := by native_decide
  have h := FileProof.upper_sound upr
  have g := FileProof.lower_sound lwr
  exact le_antisymm (by omega) (Scale.monotone_step 637)

#print axioms flat637

theorem flat943 : f 943 = f 942 := by
  have upr : FileProof.testUpper 943 163
      (include_str ".."/"formal"/"runs"/"b943-projection.txt")
      (include_str ".."/"formal"/"runs"/"b943-proof.txt") = true := by native_decide
  have lwr : FileProof.testLower 942 779
      (include_str ".."/"formal"/"runs"/"b943.json") = true := by native_decide
  have h := FileProof.upper_sound upr
  have g := FileProof.lower_sound lwr
  exact le_antisymm (by omega) (Scale.monotone_step 943)

#print axioms flat943

theorem flat1075 : f 1075 = f 1074 := by
  have upr : FileProof.testUpper 1075 184
      (include_str ".."/"formal"/"runs"/"b1075-projection.txt")
      (include_str ".."/"formal"/"runs"/"b1075-proof.txt") = true := by native_decide
  have lwr : FileProof.testLower 1074 890
      (include_str ".."/"formal"/"runs"/"b1075.json") = true := by native_decide
  have h := FileProof.upper_sound upr
  have g := FileProof.lower_sound lwr
  exact le_antisymm (by omega) (Scale.monotone_step 1075)

#print axioms flat1075

theorem flat1431 : f 1431 = f 1430 := by
  have upr : FileProof.testUpper 1431 247
      (include_str ".."/"formal"/"runs"/"b1431-projection.txt")
      (include_str ".."/"formal"/"runs"/"b1431-proof.txt") = true := by native_decide
  have lwr : FileProof.testLower 1430 1183
      (include_str ".."/"formal"/"runs"/"b1431.json") = true := by native_decide
  have h := FileProof.upper_sound upr
  have g := FileProof.lower_sound lwr
  exact le_antisymm (by omega) (Scale.monotone_step 1431)

#print axioms flat1431

theorem flat1952 : f 1952 = f 1951 := by
  have upr : FileProof.testUpper 1952 338
      (include_str ".."/"formal"/"runs"/"b1952-projection.txt")
      (include_str ".."/"formal"/"runs"/"b1952-proof.txt") = true := by native_decide
  have lwr : FileProof.testLower 1951 1613
      (include_str ".."/"formal"/"runs"/"b1952.json") = true := by native_decide
  have h := FileProof.upper_sound upr
  have g := FileProof.lower_sound lwr
  exact le_antisymm (by omega) (Scale.monotone_step 1952)

#print axioms flat1952

lemma flat2183 : f 2183 = f 2182 := Bound2183.flat

#print axioms flat2183

lemma flat233954293969978 : f 233954293969978 = f 233954293969977 := Exchange.At233954293969978.flat

#print axioms flat233954293969978

lemma flat1578885406071658 : f 1578885406071658 = f 1578885406071657 := Exchange.At1578885406071658.flat

#print axioms flat1578885406071658

lemma flat9665050421382898 : f 9665050421382898 = f 9665050421382897 := Exchange.At9665050421382898.flat

#print axioms flat9665050421382898

end Erdos302.Runs17
