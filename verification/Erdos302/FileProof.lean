import Erdos302.Projection
import Erdos302.Lift
import Erdos302.Witness

/-!
A single file test for a direct finite bound. No list, coefficient, offset,
projection, or solver result is assumed correct. The only premise for the
upper bound is acceptance of two finite strings by the explicit checker.
-/
namespace Erdos302.FileProof
open Dual

def table (text : String) : List (List ℕ) :=
  ((text.splitOn "\n").filter (fun s => !s.isEmpty)).map
    (fun s => (s.splitOn " ").map (fun x => x.toNat?.getD 0))

def project (t : List (List ℕ)) : ℕ → ℕ :=
  let a := (t.headD []).toArray
  fun x => a[x]?.getD 0

def testUpper (N cap : ℕ) (source cert : String) : Bool :=
  let t := table source
  let B := t.tail.map (List.drop 3)
  t.tail.all (Projection.validRow N (project t)) &&
    B.all (fun e => e.all (fun i => decide (i < N+1))) &&
    checkLifted (N+1) cap B [] cert

theorem upper_sound {N cap : ℕ} {source cert : String}
    (test : testUpper N cap source cert = true) : f N + cap < N := by
  simp only [testUpper,Bool.and_eq_true] at test
  obtain ⟨S,ok,eq⟩ := optimum N
  obtain ⟨C,size,hits⟩ := Projection.sound ok _ _ test.1.1
  obtain ⟨D,le,inside,met⟩ := restrict_cover hits test.1.2
  have h := lifted_sound inside met (by simp) test.2
  omega

def parseOmitted (text : String) : List ℕ :=
  ((text.replace "[" "" |>.replace "]" "").splitOn ",").map (fun s => s.trim.toNat?.getD 0)

def testLower (N r : ℕ) (text : String) : Bool :=
  let L := survivors N (parseOmitted text)
  decide (r ≤ L.toFinset.card) && pairTest L

theorem lower_sound {N r : ℕ} {text : String} (test : testLower N r text = true) :
    r ≤ f N := by
  simp only [testLower,Bool.and_eq_true,decide_eq_true_eq] at test
  exact le_trans test.1 (witness_sound test.2)

#print axioms upper_sound
#print axioms lower_sound
end Erdos302.FileProof
