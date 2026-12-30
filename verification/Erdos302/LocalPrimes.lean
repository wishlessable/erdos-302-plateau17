import Mathlib.NumberTheory.LucasPrimality

/-! Lucas certificates, checked by kernel reduction. -/

namespace Erdos302.LocalPrimes

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

private def certPow (p a : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], e, r => decide (e=0 ∧ r=1)
  | v::vs, e, r =>
    decide (r = (v*v*(if e%2=0 then 1 else a))%p) && certPow p a vs (e/2) v

private theorem certPow_ok (p a : ℕ) (vs : List ℕ) {e r : ℕ}
    (ok : certPow p a vs e r = true) : (a : ZMod p)^e = (r : ZMod p) := by
  induction vs generalizing e r with
  | nil =>
    simp only [certPow,decide_eq_true_eq] at ok
    rw [ok.1,ok.2,pow_zero,Nat.cast_one]
  | cons v vs ih =>
    simp only [certPow,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [ok.1,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,←ih ok.2,←pow_add]
    rcases Nat.mod_two_eq_zero_or_one e with h|h
    · rw [if_pos h,Nat.cast_one,mul_one,show e/2+e/2=e by omega]
    · rw [if_neg (show ¬e%2=0 by omega),←pow_succ,show e/2+e/2+1=e by omega]

private def test (p a m : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ m → (a : ZMod p)^((p-1)/q) ≠ 1

private theorem leaf (p a q r : ℕ) (vs : List ℕ) (pr : q.Prime)
    (ok : certPow p a vs ((p-1)/q) r = true) (ne : r % p ≠ 1 % p) :
    test p a q := by
  intro t ht dt
  have same := (Nat.prime_dvd_prime_iff_eq ht pr).mp dt
  rw [same,certPow_ok p a vs ok,←Nat.cast_one]
  intro eq
  exact ne ((ZMod.natCast_eq_natCast_iff' r 1 p).mp eq)

private theorem join {p a x y : ℕ} (l : test p a x) (r : test p a y) :
    test p a (x*y) := by
  intro q h d
  rcases h.dvd_mul.mp d with dx|dy
  · exact l q h dx
  · exact r q h dy

private theorem many {p a x : ℕ} (k : ℕ) (h : test p a x) :
    test p a (x^k) :=
  fun q pr d => h q pr (pr.dvd_of_dvd_pow d)

private theorem step (p a : ℕ) (vs : List ℕ) {n : ℕ}
    (ok : certPow p a vs (p-1) 1 = true) (h : test p a n) (eq : n=p-1) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [certPow_ok p a vs ok,Nat.cast_one]
  · rw [eq] at h
    exact h

theorem cert2 : Nat.Prime 2 := Nat.prime_two

theorem cert3 : Nat.Prime 3 :=
  step 3 2 [2,1] (by decide +kernel)
    (leaf 3 2 2 2 [1] cert2 (by decide +kernel) (by decide +kernel)) (by decide +kernel)

private theorem cert5 : Nat.Prime 5 :=
  step 5 2 [4,2,1] (by decide +kernel)
    (many 2 (leaf 5 2 2 4 [2,1] cert2 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

theorem cert31 : Nat.Prime 31 :=
  step 31 3 [30,17,27,3,1] (by decide +kernel)
    (join (leaf 31 3 2 30 [17,27,3,1] cert2 (by decide +kernel) (by decide +kernel))
    (join (leaf 31 3 3 25 [26,9,3,1] cert3 (by decide +kernel) (by decide +kernel))
    (leaf 31 3 5 16 [27,3,1] cert5 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

private theorem cert11 : Nat.Prime 11 :=
  step 11 2 [10,4,2,1] (by decide +kernel)
    (join (leaf 11 2 2 10 [4,2,1] cert2 (by decide +kernel) (by decide +kernel))
    (leaf 11 2 5 4 [2,1] cert5 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

private theorem cert23 : Nat.Prime 23 :=
  step 23 5 [22,20,2,5,1] (by decide +kernel)
    (join (leaf 23 5 2 22 [20,2,5,1] cert2 (by decide +kernel) (by decide +kernel))
    (leaf 23 5 11 2 [5,1] cert11 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

theorem cert47 : Nat.Prime 47 :=
  step 47 5 [46,13,23,25,5,1] (by decide +kernel)
    (join (leaf 47 5 2 46 [13,23,25,5,1] cert2 (by decide +kernel) (by decide +kernel))
    (leaf 47 5 23 25 [5,1] cert23 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

private theorem cert13 : Nat.Prime 13 :=
  step 13 2 [12,8,2,1] (by decide +kernel)
    (join (many 2 (leaf 13 2 2 12 [8,2,1] cert2 (by decide +kernel) (by decide +kernel)))
    (leaf 13 2 3 3 [4,2,1] cert3 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

theorem cert79 : Nat.Prime 79 :=
  step 79 3 [78,37,12,2,9,3,1] (by decide +kernel)
    (join (leaf 79 3 2 78 [37,12,2,9,3,1] cert2 (by decide +kernel) (by decide +kernel))
    (join (leaf 79 3 3 23 [24,18,27,3,1] cert3 (by decide +kernel) (by decide +kernel))
    (leaf 79 3 13 18 [27,3,1] cert13 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

private theorem cert7 : Nat.Prime 7 :=
  step 7 3 [6,3,1] (by decide +kernel)
    (join (leaf 7 3 2 6 [3,1] cert2 (by decide +kernel) (by decide +kernel))
    (leaf 7 3 3 2 [3,1] cert3 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

theorem cert281 : Nat.Prime 281 :=
  step 281 3 [280,228,60,150,98,81,9,3,1] (by decide +kernel)
    (join (many 3 (leaf 281 3 2 280 [228,60,150,98,81,9,3,1] cert2 (by decide +kernel) (by decide +kernel)))
    (join (leaf 281 3 5 86 [128,68,220,27,3,1] cert5 (by decide +kernel) (by decide +kernel))
    (leaf 281 3 7 249 [116,39,243,9,3,1] cert7 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

private theorem cert19 : Nat.Prime 19 :=
  step 19 2 [18,16,4,2,1] (by decide +kernel)
    (join (leaf 19 2 2 18 [16,4,2,1] cert2 (by decide +kernel) (by decide +kernel))
    (many 2 (leaf 19 2 3 7 [8,2,1] cert3 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

theorem cert457 : Nat.Prime 457 :=
  step 457 13 [456,348,207,165,58,132,369,13,1] (by decide +kernel)
    (join (many 3 (leaf 457 13 2 456 [348,207,165,58,132,369,13,1] cert2 (by decide +kernel) (by decide +kernel)))
    (join (leaf 457 13 3 323 [324,18,240,372,227,169,13,1] cert3 (by decide +kernel) (by decide +kernel))
    (leaf 457 13 19 347 [168,432,369,13,1] cert19 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

private theorem cert29 : Nat.Prime 29 :=
  step 29 2 [28,12,8,2,1] (by decide +kernel)
    (join (many 2 (leaf 29 2 2 28 [12,8,2,1] cert2 (by decide +kernel) (by decide +kernel)))
    (leaf 29 2 7 16 [4,2,1] cert7 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

private theorem cert233 : Nat.Prime 233 :=
  step 233 3 [232,144,221,178,90,27,3,1] (by decide +kernel)
    (join (many 3 (leaf 233 3 2 232 [144,221,178,90,27,3,1] cert2 (by decide +kernel) (by decide +kernel)))
    (leaf 233 3 29 37 [81,9,3,1] cert29 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

theorem cert467 : Nat.Prime 467 :=
  step 467 2 [466,63,159,240,39,128,8,2,1] (by decide +kernel)
    (join (leaf 467 2 2 466 [63,159,240,39,128,8,2,1] cert2 (by decide +kernel) (by decide +kernel))
    (leaf 467 2 233 4 [2,1] cert233 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

private theorem cert163 : Nat.Prime 163 :=
  step 163 2 [162,9,160,46,32,4,2,1] (by decide +kernel)
    (join (leaf 163 2 2 162 [9,160,46,32,4,2,1] cert2 (by decide +kernel) (by decide +kernel))
    (many 4 (leaf 163 2 3 104 [105,42,64,8,2,1] cert3 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

theorem cert653 : Nat.Prime 653 :=
  step 653 2 [652,149,75,574,511,371,32,4,2,1] (by decide +kernel)
    (join (many 2 (leaf 653 2 2 652 [149,75,574,511,371,32,4,2,1] cert2 (by decide +kernel) (by decide +kernel)))
    (leaf 653 2 163 16 [4,2,1] cert163 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

private theorem cert89 : Nat.Prime 89 :=
  step 89 3 [88,34,37,65,9,3,1] (by decide +kernel)
    (join (many 3 (leaf 89 3 2 88 [34,37,65,9,3,1] cert2 (by decide +kernel) (by decide +kernel)))
    (leaf 89 3 11 64 [81,9,3,1] cert11 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

private theorem cert179 : Nat.Prime 179 :=
  step 179 2 [178,39,155,79,32,4,2,1] (by decide +kernel)
    (join (leaf 179 2 2 178 [39,155,79,32,4,2,1] cert2 (by decide +kernel) (by decide +kernel))
    (leaf 179 2 89 4 [2,1] cert89 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

private theorem cert359 : Nat.Prime 359 :=
  step 359 7 [358,271,180,170,336,293,49,7,1] (by decide +kernel)
    (join (leaf 359 7 2 358 [271,180,170,336,293,49,7,1] cert2 (by decide +kernel) (by decide +kernel))
    (leaf 359 7 179 49 [7,1] cert179 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

theorem cert719 : Nat.Prime 719 :=
  step 719 11 [718,705,674,363,130,275,714,121,11,1] (by decide +kernel)
    (join (leaf 719 11 2 718 [705,674,363,130,275,714,121,11,1] cert2 (by decide +kernel) (by decide +kernel))
    (leaf 719 11 359 121 [11,1] cert359 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

private theorem cert41 : Nat.Prime 41 :=
  step 41 6 [40,32,27,36,6,1] (by decide +kernel)
    (join (many 3 (leaf 41 6 2 40 [32,27,36,6,1] cert2 (by decide +kernel) (by decide +kernel)))
    (leaf 41 6 5 10 [25,36,6,1] cert5 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

theorem cert739 : Nat.Prime 739 :=
  step 739 3 [738,279,292,164,131,526,243,9,3,1] (by decide +kernel)
    (join (leaf 739 3 2 738 [279,292,164,131,526,243,9,3,1] cert2 (by decide +kernel) (by decide +kernel))
    (join (many 2 (leaf 739 3 3 320 [321,139,504,483,709,27,3,1] cert3 (by decide +kernel) (by decide +kernel)))
    (leaf 739 3 41 478 [469,81,9,3,1] cert41 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

private theorem cert419 : Nat.Prime 419 :=
  step 419 2 [418,48,116,148,231,64,8,2,1] (by decide +kernel)
    (join (leaf 419 2 2 418 [48,116,148,231,64,8,2,1] cert2 (by decide +kernel) (by decide +kernel))
    (join (leaf 419 2 11 334 [119,93,16,4,2,1] cert11 (by decide +kernel) (by decide +kernel))
    (leaf 419 2 19 114 [372,32,4,2,1] cert19 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

theorem cert839 : Nat.Prime 839 :=
  step 839 11 [838,485,493,386,35,670,432,492,11,1] (by decide +kernel)
    (join (leaf 839 11 2 838 [485,493,386,35,670,432,492,11,1] cert2 (by decide +kernel) (by decide +kernel))
    (leaf 839 11 419 121 [11,1] cert419 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

private theorem cert17 : Nat.Prime 17 :=
  step 17 3 [16,13,9,3,1] (by decide +kernel)
    (many 4 (leaf 17 3 2 16 [13,9,3,1] cert2 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

theorem cert1021 : Nat.Prime 1021 :=
  step 1021 10 [1020,374,912,341,931,920,326,1000,10,1] (by decide +kernel)
    (join (many 2 (leaf 1021 10 2 1020 [374,912,341,931,920,326,1000,10,1] cert2 (by decide +kernel) (by decide +kernel)))
    (join (leaf 1021 10 3 652 [653,171,686,383,301,963,100,10,1] cert3 (by decide +kernel) (by decide +kernel))
    (join (leaf 1021 10 5 802 [432,637,229,491,441,1000,10,1] cert5 (by decide +kernel) (by decide +kernel))
    (leaf 1021 10 17 81 [1012,920,326,1000,10,1] cert17 (by decide +kernel) (by decide +kernel))))) (by decide +kernel)

private theorem cert37 : Nat.Prime 37 :=
  step 37 2 [36,31,16,4,2,1] (by decide +kernel)
    (join (many 2 (leaf 37 2 2 36 [31,16,4,2,1] cert2 (by decide +kernel) (by decide +kernel)))
    (many 2 (leaf 37 2 3 26 [27,8,2,1] cert3 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

private theorem cert149 : Nat.Prime 149 :=
  step 149 2 [148,105,53,65,16,4,2,1] (by decide +kernel)
    (join (many 2 (leaf 149 2 2 148 [105,53,65,16,4,2,1] cert2 (by decide +kernel) (by decide +kernel)))
    (leaf 149 2 37 16 [4,2,1] cert37 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

theorem cert1193 : Nat.Prime 1193 :=
  step 1193 3 [1192,186,524,226,388,897,595,81,9,3,1] (by decide +kernel)
    (join (many 3 (leaf 1193 3 2 1192 [186,524,226,388,897,595,81,9,3,1] cert2 (by decide +kernel) (by decide +kernel)))
    (leaf 1193 3 149 596 [81,9,3,1] cert149 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

theorem cert1303 : Nat.Prime 1303 :=
  step 1303 6 [1302,384,8,201,485,132,461,1261,36,6,1] (by decide +kernel)
    (join (leaf 1303 6 2 1302 [384,8,201,485,132,461,1261,36,6,1] cert2 (by decide +kernel) (by decide +kernel))
    (join (leaf 1303 6 3 1207 [1208,380,1111,1078,548,1051,216,6,1] cert3 (by decide +kernel) (by decide +kernel))
    (join (leaf 1303 6 7 426 [116,262,1149,160,1261,36,6,1] cert7 (by decide +kernel) (by decide +kernel))
    (leaf 1303 6 31 521 [792,461,1261,36,6,1] cert31 (by decide +kernel) (by decide +kernel))))) (by decide +kernel)

theorem cert1667 : Nat.Prime 1667 :=
  step 1667 2 [1666,1617,1167,1080,1319,445,1524,64,8,2,1] (by decide +kernel)
    (join (leaf 1667 2 2 1666 [1617,1167,1080,1319,445,1524,64,8,2,1] cert2 (by decide +kernel) (by decide +kernel))
    (join (many 2 (leaf 1667 2 7 712 [697,465,226,1381,128,8,2,1] cert7 (by decide +kernel) (by decide +kernel)))
    (leaf 1667 2 17 642 [790,528,762,64,8,2,1] cert17 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

private theorem cert53 : Nat.Prime 53 :=
  step 53 2 [52,30,11,8,2,1] (by decide +kernel)
    (join (many 2 (leaf 53 2 2 52 [30,11,8,2,1] cert2 (by decide +kernel) (by decide +kernel)))
    (leaf 53 2 13 16 [4,2,1] cert13 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

private theorem cert107 : Nat.Prime 107 :=
  step 107 2 [106,69,60,64,8,2,1] (by decide +kernel)
    (join (leaf 107 2 2 106 [69,60,64,8,2,1] cert2 (by decide +kernel) (by decide +kernel))
    (leaf 107 2 53 4 [2,1] cert53 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

theorem cert2141 : Nat.Prime 2141 :=
  step 2141 2 [2140,419,1931,559,1799,659,1306,256,16,4,2,1] (by decide +kernel)
    (join (many 2 (leaf 2141 2 2 2140 [419,1931,559,1799,659,1306,256,16,4,2,1] cert2 (by decide +kernel) (by decide +kernel)))
    (join (leaf 2141 2 5 893 [335,1041,1693,1360,1769,64,8,2,1] cert5 (by decide +kernel) (by decide +kernel))
    (leaf 2141 2 107 1627 [1024,32,4,2,1] cert107 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

private theorem cert71 : Nat.Prime 71 :=
  step 71 7 [70,62,27,58,49,7,1] (by decide +kernel)
    (join (leaf 71 7 2 70 [62,27,58,49,7,1] cert2 (by decide +kernel) (by decide +kernel))
    (join (leaf 71 7 5 54 [14,59,7,1] cert5 (by decide +kernel) (by decide +kernel))
    (leaf 71 7 7 45 [51,49,7,1] cert7 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

theorem cert5113 : Nat.Prime 5113 :=
  step 5113 19 [5112,3088,909,3336,3899,1689,511,3719,4354,2496,361,19,1] (by decide +kernel)
    (join (many 3 (leaf 5113 19 2 5112 [3088,909,3336,3899,1689,511,3719,4354,2496,361,19,1] cert2 (by decide +kernel) (by decide +kernel)))
    (join (many 2 (leaf 5113 19 3 5041 [5042,2477,1918,4315,1834,3115,2459,1168,1746,19,1] cert3 (by decide +kernel) (by decide +kernel)))
    (leaf 5113 19 71 5017 [1403,3425,4354,2496,361,19,1] cert71 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

theorem cert8209 : Nat.Prime 8209 :=
  step 8209 7 [8208,6270,5826,1201,1240,6306,6760,4406,4537,2083,2401,49,7,1] (by decide +kernel)
    (join (many 4 (leaf 8209 7 2 8208 [6270,5826,1201,1240,6306,6760,4406,4537,2083,2401,49,7,1] cert2 (by decide +kernel) (by decide +kernel)))
    (join (many 3 (leaf 8209 7 3 3265 [3266,1696,6499,4123,3395,1764,8167,3559,389,49,7,1] cert3 (by decide +kernel) (by decide +kernel)))
    (leaf 8209 7 19 477 [4595,7158,1658,560,5805,2723,343,7,1] cert19 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

private theorem cert73 : Nat.Prime 73 :=
  step 73 5 [72,27,10,41,25,5,1] (by decide +kernel)
    (join (many 3 (leaf 73 5 2 72 [27,10,41,25,5,1] cert2 (by decide +kernel) (by decide +kernel)))
    (many 2 (leaf 73 5 3 8 [9,3,52,5,1] cert3 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

private theorem cert293 : Nat.Prime 293 :=
  step 293 2 [292,138,77,202,219,16,4,2,1] (by decide +kernel)
    (join (many 2 (leaf 293 2 2 292 [138,77,202,219,16,4,2,1] cert2 (by decide +kernel) (by decide +kernel)))
    (leaf 293 2 73 16 [4,2,1] cert73 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

theorem cert12893 : Nat.Prime 12893 :=
  step 12893 3 [12892,9158,7201,6763,8624,3698,11070,6020,11772,2828,729,27,3,1] (by decide +kernel)
    (join (many 2 (leaf 12893 3 2 12892 [9158,7201,6763,8624,3698,11070,6020,11772,2828,729,27,3,1] cert2 (by decide +kernel) (by decide +kernel)))
    (join (leaf 12893 3 11 1621 [11178,6770,1879,9430,9092,11625,6790,81,9,3,1] cert11 (by decide +kernel) (by decide +kernel))
    (leaf 12893 3 293 9594 [436,9538,243,9,3,1] cert293 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

private theorem cert20879 : Nat.Prime 20879 :=
  step 20879 11 [20878,2129,18547,1226,12482,8467,19843,7051,3880,17903,6634,14898,121,11,1] (by decide +kernel)
    (join (leaf 20879 11 2 20878 [2129,18547,1226,12482,8467,19843,7051,3880,17903,6634,14898,121,11,1] cert2 (by decide +kernel) (by decide +kernel))
    (join (leaf 20879 11 11 9425 [13085,6104,10233,14515,1826,12184,20165,7064,1331,11,1] cert11 (by decide +kernel) (by decide +kernel))
    (join (leaf 20879 11 13 3933 [20441,14826,2235,13252,16992,10548,9312,17725,1331,11,1] cert13 (by decide +kernel) (by decide +kernel))
    (leaf 20879 11 73 18874 [19392,8206,9903,10100,15067,14641,121,11,1] cert73 (by decide +kernel) (by decide +kernel))))) (by decide +kernel)

theorem cert41759 : Nat.Prime 41759 :=
  step 41759 7 [41758,7825,30039,24854,26937,5382,6546,24084,7061,9688,28836,17373,16807,49,7,1] (by decide +kernel)
    (join (leaf 41759 7 2 41758 [7825,30039,24854,26937,5382,6546,24084,7061,9688,28836,17373,16807,49,7,1] cert2 (by decide +kernel) (by decide +kernel))
    (leaf 41759 7 20879 49 [7,1] cert20879 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

private theorem cert769 : Nat.Prime 769 :=
  step 769 11 [768,62,40,136,304,85,554,562,11,1] (by decide +kernel)
    (join (many 8 (leaf 769 11 2 768 [62,40,136,304,85,554,562,11,1] cert2 (by decide +kernel) (by decide +kernel)))
    (leaf 769 11 3 360 [361,750,605,243,131,30,121,11,1] cert3 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

theorem cert72287 : Nat.Prime 72287 :=
  step 72287 5 [72286,20155,63658,42535,38591,65075,62961,17830,36681,26717,2962,46155,29190,625,25,5,1] (by decide +kernel)
    (join (leaf 72287 5 2 72286 [20155,63658,42535,38591,65075,62961,17830,36681,26717,2962,46155,29190,625,25,5,1] cert2 (by decide +kernel) (by decide +kernel))
    (join (leaf 72287 5 47 65972 [62067,28427,63503,7604,70694,39241,27426,15625,125,5,1] cert47 (by decide +kernel) (by decide +kernel))
    (leaf 72287 5 769 23436 [57511,36763,34400,3125,25,5,1] cert769 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

private theorem cert761 : Nat.Prime 761 :=
  step 761 6 [760,39,62,538,174,199,166,36,6,1] (by decide +kernel)
    (join (many 3 (leaf 761 6 2 760 [39,62,538,174,199,166,36,6,1] cert2 (by decide +kernel) (by decide +kernel)))
    (join (leaf 761 6 5 67 [593,648,208,534,535,36,6,1] cert5 (by decide +kernel) (by decide +kernel))
    (leaf 761 6 19 498 [487,160,166,36,6,1] cert19 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

theorem cert105019 : Nat.Prime 105019 :=
  step 105019 2 [105018,34753,83647,68006,20910,30795,38707,21120,87435,98009,66608,53371,4096,64,8,2,1] (by decide +kernel)
    (join (leaf 105019 2 2 105018 [34753,83647,68006,20910,30795,38707,21120,87435,98009,66608,53371,4096,64,8,2,1] cert2 (by decide +kernel) (by decide +kernel))
    (join (leaf 105019 2 3 6696 [6697,16016,9717,74242,80000,104819,40073,47537,4268,21012,26053,256,16,4,2,1] cert3 (by decide +kernel) (by decide +kernel))
    (join (leaf 105019 2 23 13057 [79354,49502,18869,99330,101836,34144,42024,26053,256,16,4,2,1] cert23 (by decide +kernel) (by decide +kernel))
    (leaf 105019 2 761 85129 [8536,21012,26053,256,16,4,2,1] cert761 (by decide +kernel) (by decide +kernel))))) (by decide +kernel)

private theorem cert601 : Nat.Prime 601 :=
  step 601 7 [600,476,59,449,363,63,598,49,7,1] (by decide +kernel)
    (join (many 3 (leaf 601 7 2 600 [476,59,449,363,63,598,49,7,1] cert2 (by decide +kernel) (by decide +kernel)))
    (join (leaf 601 7 3 576 [577,481,295,574,454,343,7,1] cert3 (by decide +kernel) (by decide +kernel))
    (many 2 (leaf 601 7 5 423 [569,416,355,173,343,7,1] cert5 (by decide +kernel) (by decide +kernel))))) (by decide +kernel)

private theorem cert12641 : Nat.Prime 12641 :=
  step 12641 3 [12640,12482,2696,1831,340,9900,748,8631,3900,519,729,27,3,1] (by decide +kernel)
    (join (many 5 (leaf 12641 3 2 12640 [12482,2696,1831,340,9900,748,8631,3900,519,729,27,3,1] cert2 (by decide +kernel) (by decide +kernel)))
    (join (leaf 12641 3 5 7540 [11657,5162,9144,3010,11054,3657,10004,7042,81,9,3,1] cert5 (by decide +kernel) (by decide +kernel))
    (leaf 12641 3 79 1808 [7880,10971,4730,8485,243,9,3,1] cert79 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

theorem cert15194483 : Nat.Prime 15194483 :=
  step 15194483 2 [15194482,8783635,13440259,370206,12494048,3920467,12744936,669231,6151609,10537458,7763328,285388,6025745,3554860,12901760,10751238,6144543,13842954,10129245,16384,128,8,2,1] (by decide +kernel)
    (join (leaf 15194483 2 2 15194482 [8783635,13440259,370206,12494048,3920467,12744936,669231,6151609,10537458,7763328,285388,6025745,3554860,12901760,10751238,6144543,13842954,10129245,16384,128,8,2,1] cert2 (by decide +kernel) (by decide +kernel))
    (join (leaf 15194483 2 601 14516572 [938959,10409148,1796660,14695475,13843183,12970420,2475560,13483829,10618988,1582733,4096,64,8,2,1] cert601 (by decide +kernel) (by decide +kernel))
    (leaf 15194483 2 12641 7009511 [14194619,6422066,3035112,9736418,4854737,262144,512,16,4,2,1] cert12641 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

private theorem cert191 : Nat.Prime 191 :=
  step 191 19 [190,157,63,33,166,170,19,1] (by decide +kernel)
    (join (leaf 191 19 2 190 [157,63,33,166,170,19,1] cert2 (by decide +kernel) (by decide +kernel))
    (join (leaf 191 19 5 39 [82,53,59,170,19,1] cert5 (by decide +kernel) (by decide +kernel))
    (leaf 191 19 19 52 [166,170,19,1] cert19 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

private theorem cert2293 : Nat.Prime 2293 :=
  step 2293 2 [2292,1693,847,1069,2252,122,371,256,16,4,2,1] (by decide +kernel)
    (join (many 2 (leaf 2293 2 2 2292 [1693,847,1069,2252,122,371,256,16,4,2,1] cert2 (by decide +kernel) (by decide +kernel)))
    (join (leaf 2293 2 3 1303 [1304,2180,2042,2131,814,2048,32,4,2,1] cert3 (by decide +kernel) (by decide +kernel))
    (leaf 2293 2 191 1803 [64,8,2,1] cert191 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

private theorem cert82549 : Nat.Prime 82549 :=
  step 82549 2 [82548,12002,47276,12195,52093,25493,38168,71539,60670,53088,57178,57988,1024,32,4,2,1] (by decide +kernel)
    (join (many 2 (leaf 82549 2 2 82548 [12002,47276,12195,52093,25493,38168,71539,60670,53088,57178,57988,1024,32,4,2,1] cert2 (by decide +kernel) (by decide +kernel)))
    (join (many 2 (leaf 82549 2 3 59576 [59577,8286,69205,37386,79687,9932,35874,79684,19150,79076,8192,64,8,2,1] cert3 (by decide +kernel) (by decide +kernel)))
    (leaf 82549 2 2293 75804 [14497,512,16,4,2,1] cert2293 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

private theorem cert825491 : Nat.Prime 825491 :=
  step 825491 2 [825490,226713,244168,245903,26091,52493,71846,427558,88283,624992,323894,414013,574239,394931,534792,4096,64,8,2,1] (by decide +kernel)
    (join (leaf 825491 2 2 825490 [226713,244168,245903,26091,52493,71846,427558,88283,624992,323894,414013,574239,394931,534792,4096,64,8,2,1] cert2 (by decide +kernel) (by decide +kernel))
    (join (leaf 825491 2 5 430103 [647360,562008,322658,167137,477985,8799,355468,213832,620211,131597,541977,541308,223085,1024,32,4,2,1] cert5 (by decide +kernel) (by decide +kernel))
    (leaf 825491 2 82549 1024 [32,4,2,1] cert82549 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

theorem cert16509821 : Nat.Prime 16509821 :=
  step 16509821 2 [16509820,16109949,8054975,7939127,7852918,8822840,6410064,14843103,2956944,2546552,9039707,7159405,12394721,14937846,2129044,2382154,14599935,6061715,1206918,32768,128,8,2,1] (by decide +kernel)
    (join (many 2 (leaf 16509821 2 2 16509820 [16109949,8054975,7939127,7852918,8822840,6410064,14843103,2956944,2546552,9039707,7159405,12394721,14937846,2129044,2382154,14599935,6061715,1206918,32768,128,8,2,1] cert2 (by decide +kernel) (by decide +kernel)))
    (join (leaf 16509821 2 5 5471620 [7332839,12601658,9327469,2997563,522582,13287092,13171550,9393311,1838850,1748978,13444019,16387194,1647342,15566854,11788192,714917,534790,4096,64,8,2,1] cert5 (by decide +kernel) (by decide +kernel))
    (leaf 16509821 2 825491 1048576 [1024,32,4,2,1] cert825491 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

private theorem cert241 : Nat.Prime 241 :=
  step 241 7 [240,177,30,111,46,102,7,1] (by decide +kernel)
    (join (many 4 (leaf 241 7 2 240 [177,30,111,46,102,7,1] cert2 (by decide +kernel) (by decide +kernel)))
    (join (leaf 241 7 3 15 [16,237,113,178,49,7,1] cert3 (by decide +kernel) (by decide +kernel))
    (leaf 241 7 5 91 [36,235,41,102,7,1] cert5 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

private theorem cert14461 : Nat.Prime 14461 :=
  step 14461 2 [14460,13691,7615,3524,11013,3369,11811,1114,10374,1923,128,8,2,1] (by decide +kernel)
    (join (many 2 (leaf 14461 2 2 14460 [13691,7615,3524,11013,3369,11811,1114,10374,1923,128,8,2,1] cert2 (by decide +kernel) (by decide +kernel)))
    (join (leaf 14461 2 3 7959 [7960,11427,11613,12774,9697,5964,4301,1846,512,16,4,2,1] cert3 (by decide +kernel) (by decide +kernel))
    (join (leaf 14461 2 5 9283 [7026,13668,9792,9387,2398,2020,614,2048,32,4,2,1] cert5 (by decide +kernel) (by decide +kernel))
    (leaf 14461 2 241 3363 [12574,3846,128,8,2,1] cert241 (by decide +kernel) (by decide +kernel))))) (by decide +kernel)

private theorem cert86767 : Nat.Prime 86767 :=
  step 86767 3 [86766,16499,48654,54166,76603,3172,71120,77174,80375,25951,29004,70751,59049,243,9,3,1] (by decide +kernel)
    (join (leaf 86767 3 2 86766 [16499,48654,54166,76603,3172,71120,77174,80375,25951,29004,70751,59049,243,9,3,1] cert2 (by decide +kernel) (by decide +kernel))
    (join (leaf 86767 3 3 62018 [62019,8249,52693,38862,16955,43497,22251,25930,70868,26876,10784,2187,27,3,1] cert3 (by decide +kernel) (by decide +kernel))
    (leaf 86767 3 14461 729 [27,3,1] cert14461 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

theorem cert18047537 : Nat.Prime 18047537 :=
  step 18047537 3 [18047536,3265802,6746449,12453394,14732014,10912281,14754125,11878,3927538,14768063,10786609,5814163,11834760,15924194,7467966,10653624,10979207,1053211,13431020,2807404,6561,81,9,3,1] (by decide +kernel)
    (join (many 4 (leaf 18047537 3 2 18047536 [3265802,6746449,12453394,14732014,10912281,14754125,11878,3927538,14768063,10786609,5814163,11834760,15924194,7467966,10653624,10979207,1053211,13431020,2807404,6561,81,9,3,1] cert2 (by decide +kernel) (by decide +kernel)))
    (join (leaf 18047537 3 13 6790651 [200631,15068888,6885536,8344892,606053,3426401,6310763,5046890,5114653,14309911,5246893,14702450,14010675,8230820,12846586,10829280,59049,243,9,3,1] cert13 (by decide +kernel) (by decide +kernel))
    (leaf 18047537 3 86767 9042314 [3638377,3981530,14622175,1594323,729,27,3,1] cert86767 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

private theorem cert433 : Nat.Prime 433 :=
  step 433 5 [432,179,354,238,350,37,125,5,1] (by decide +kernel)
    (join (many 4 (leaf 433 5 2 432 [179,354,238,350,37,125,5,1] cert2 (by decide +kernel) (by decide +kernel)))
    (many 3 (leaf 433 5 3 198 [199,64,425,295,192,25,5,1] cert3 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

private theorem cert1733 : Nat.Prime 1733 :=
  step 1733 2 [1732,1323,662,1177,492,344,1260,64,8,2,1] (by decide +kernel)
    (join (many 2 (leaf 1733 2 2 1732 [1323,662,1177,492,344,1260,64,8,2,1] cert2 (by decide +kernel) (by decide +kernel)))
    (leaf 1733 2 433 16 [4,2,1] cert433 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

private theorem cert3467 : Nat.Prime 3467 :=
  step 3467 2 [3466,515,3018,2057,1699,110,3224,1258,64,8,2,1] (by decide +kernel)
    (join (leaf 3467 2 2 3466 [515,3018,2057,1699,110,3224,1258,64,8,2,1] cert2 (by decide +kernel) (by decide +kernel))
    (leaf 3467 2 1733 4 [2,1] cert1733 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

private theorem cert48539 : Nat.Prime 48539 :=
  step 48539 2 [48538,35684,41203,37719,23795,33974,6917,38577,2742,7217,39900,2048,32,4,2,1] (by decide +kernel)
    (join (leaf 48539 2 2 48538 [35684,41203,37719,23795,33974,6917,38577,2742,7217,39900,2048,32,4,2,1] cert2 (by decide +kernel) (by decide +kernel))
    (join (leaf 48539 2 7 43151 [37068,7208,14967,36093,33136,26353,1535,7393,8192,64,8,2,1] cert7 (by decide +kernel) (by decide +kernel))
    (leaf 48539 2 3467 16384 [128,8,2,1] cert3467 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

theorem cert38734123 : Nat.Prime 38734123 :=
  step 38734123 5 [38734122,14819143,23935468,30397642,37152406,10399,33840502,24055218,31248696,15239796,13822298,23041010,38248932,14847595,24661401,4175736,20903066,10659902,17879434,37272149,5896093,1953125,625,25,5,1] (by decide +kernel)
    (join (leaf 38734123 5 2 38734122 [14819143,23935468,30397642,37152406,10399,33840502,24055218,31248696,15239796,13822298,23041010,38248932,14847595,24661401,4175736,20903066,10659902,17879434,37272149,5896093,1953125,625,25,5,1] cert2 (by decide +kernel) (by decide +kernel))
    (join (leaf 38734123 5 3 9150581 [9150582,19295018,8480918,36302666,20380311,6428759,26605513,14918164,32473235,23009522,36855701,15286425,23984391,3489676,14202931,15842999,30852286,23772111,16708631,11735887,15625,125,5,1] cert3 (by decide +kernel) (by decide +kernel))
    (join (leaf 38734123 5 7 25795136 [35366887,11976210,38351579,5710373,19695557,36488036,19482777,38726493,567857,21979663,23455654,3707887,34092922,14640042,11869024,19971401,9788820,1063288,9765625,3125,25,5,1] cert7 (by decide +kernel) (by decide +kernel))
    (join (leaf 38734123 5 19 28852891 [5385729,11841164,1981959,30611390,27819099,32054147,3554532,7467756,31822611,1920039,22029440,5520575,8210935,35053267,17729766,21851775,33823324,78125,125,5,1] cert19 (by decide +kernel) (by decide +kernel))
    (leaf 38734123 5 48539 4760255 [33588540,8733745,38059061,23772111,16708631,11735887,15625,125,5,1] cert48539 (by decide +kernel) (by decide +kernel)))))) (by decide +kernel)

private theorem cert43 : Nat.Prime 43 :=
  step 43 3 [42,10,28,9,3,1] (by decide +kernel)
    (join (leaf 43 3 2 42 [10,28,9,3,1] cert2 (by decide +kernel) (by decide +kernel))
    (join (leaf 43 3 3 36 [37,27,3,1] cert3 (by decide +kernel) (by decide +kernel))
    (leaf 43 3 7 41 [27,3,1] cert7 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

private theorem cert61 : Nat.Prime 61 :=
  step 61 2 [60,11,6,8,2,1] (by decide +kernel)
    (join (many 2 (leaf 61 2 2 60 [11,6,8,2,1] cert2 (by decide +kernel) (by decide +kernel)))
    (join (leaf 61 2 3 47 [48,32,4,2,1] cert3 (by decide +kernel) (by decide +kernel))
    (leaf 61 2 5 9 [3,8,2,1] cert5 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

theorem cert45168061 : Nat.Prime 45168061 :=
  step 45168061 26 [45168060,33449515,5837101,5092833,44817598,25821125,13308448,32707764,29290146,35049643,30878804,17928178,38164,8280543,31891686,2094652,33423034,32581700,16182187,29429737,26437943,12173562,11881376,676,26,1] (by decide +kernel)
    (join (many 2 (leaf 45168061 26 2 45168060 [33449515,5837101,5092833,44817598,25821125,13308448,32707764,29290146,35049643,30878804,17928178,38164,8280543,31891686,2094652,33423034,32581700,16182187,29429737,26437943,12173562,11881376,676,26,1] cert2 (by decide +kernel) (by decide +kernel)))
    (join (leaf 45168061 26 3 42300896 [42300897,25089797,28546795,34817365,6210505,20922607,23387563,3352151,43669641,8915395,30205210,2330369,16832583,28501042,40733468,18276775,25636904,4052056,17778578,36939630,37063379,17576,26,1] cert3 (by decide +kernel) (by decide +kernel))
    (join (leaf 45168061 26 5 39637109 [12035929,20739092,18699962,25841947,12560343,18453852,40118907,26001946,13290378,5967410,38312272,30935659,39322528,14255766,15379097,35887818,16894661,35011304,5228066,15118573,456976,676,26,1] cert5 (by decide +kernel) (by decide +kernel))
    (join (leaf 45168061 26 7 24782363 [11466542,24115492,5248665,4211999,20099433,19485967,5589459,18982839,25663312,2012511,28276312,30204371,32541714,7558755,21328620,12879774,26205329,29442661,8740810,37907410,17576,26,1] cert7 (by decide +kernel) (by decide +kernel))
    (join (leaf 45168061 26 41 24004486 [39260421,11308725,17128758,15953859,19172449,20986694,12861033,1416403,41766523,17627635,23412115,17165432,26312386,5861494,22193386,38420208,15118573,456976,676,26,1] cert41 (by decide +kernel) (by decide +kernel))
    (join (leaf 45168061 26 43 29637120 [39460969,39196700,4347986,3002613,5662356,26776256,32100791,5228502,19430293,6753919,22281358,17906228,16266885,32961505,4328058,38420208,15118573,456976,676,26,1] cert43 (by decide +kernel) (by decide +kernel))
    (leaf 45168061 26 61 17788743 [28518538,6063279,4276615,9919160,1285472,4894552,7087934,17750514,38513781,8056412,34534790,29083132,1307653,20555372,9865603,336185,11881376,676,26,1] cert61 (by decide +kernel) (by decide +kernel)))))))) (by decide +kernel)

private theorem cert643 : Nat.Prime 643 :=
  step 643 11 [642,533,479,196,629,581,301,121,11,1] (by decide +kernel)
    (join (leaf 643 11 2 642 [533,479,196,629,581,301,121,11,1] cert2 (by decide +kernel) (by decide +kernel))
    (join (leaf 643 11 3 465 [466,353,585,425,96,45,11,1] cert3 (by decide +kernel) (by decide +kernel))
    (leaf 643 11 107 96 [45,11,1] cert107 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

private theorem cert237911 : Nat.Prime 237911 :=
  step 237911 7 [237910,40729,136657,85647,105780,177108,197812,96675,140059,36195,24188,201423,160348,192887,109810,343,7,1] (by decide +kernel)
    (join (leaf 237911 7 2 237910 [40729,136657,85647,105780,177108,197812,96675,140059,36195,24188,201423,160348,192887,109810,343,7,1] cert2 (by decide +kernel) (by decide +kernel))
    (join (leaf 237911 7 5 134868 [99249,216025,34515,38939,199168,105844,188965,181884,177418,44722,64431,48422,16807,49,7,1] cert5 (by decide +kernel) (by decide +kernel))
    (join (leaf 237911 7 37 189773 [195848,69183,123625,131486,163116,74818,79661,64276,101043,117649,343,7,1] cert37 (by decide +kernel) (by decide +kernel))
    (leaf 237911 7 643 26995 [181884,177418,44722,64431,48422,16807,49,7,1] cert643 (by decide +kernel) (by decide +kernel))))) (by decide +kernel)

private theorem cert1903289 : Nat.Prime 1903289 :=
  step 1903289 3 [1903288,957032,1872797,726528,1723877,1532611,1216951,1010996,1195497,1434605,1021420,1519586,1671653,192452,930079,969724,976391,2187,27,3,1] (by decide +kernel)
    (join (many 3 (leaf 1903289 3 2 1903288 [957032,1872797,726528,1723877,1532611,1216951,1010996,1195497,1434605,1021420,1519586,1671653,192452,930079,969724,976391,2187,27,3,1] cert2 (by decide +kernel) (by decide +kernel)))
    (leaf 1903289 3 237911 6561 [81,9,3,1] cert237911 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

theorem cert45678937 : Nat.Prime 45678937 :=
  step 45678937 10 [45678936,32232095,43518739,19275031,397654,20313279,10872937,11569083,19533886,20162418,25864694,41658180,3245270,43141167,24655868,27689421,22069727,18498910,14935337,30617445,28328557,41991734,100000,100,10,1] (by decide +kernel)
    (join (many 3 (leaf 45678937 10 2 45678936 [32232095,43518739,19275031,397654,20313279,10872937,11569083,19533886,20162418,25864694,41658180,3245270,43141167,24655868,27689421,22069727,18498910,14935337,30617445,28328557,41991734,100000,100,10,1] cert2 (by decide +kernel) (by decide +kernel)))
    (join (leaf 45678937 10 3 14398348 [14398349,34911414,27204234,20737917,11771281,25496917,1450491,18289989,23293283,22485704,21906997,2877930,5654279,25826957,26077279,20142603,33638016,33106986,1083399,36551096,10000000,1000,10,1] cert3 (by decide +kernel) (by decide +kernel))
    (leaf 45678937 10 1903289 7616060 [42390133,1000000,1000,10,1] cert1903289 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

private theorem cert317 : Nat.Prime 317 :=
  step 317 2 [316,203,215,287,195,16,4,2,1] (by decide +kernel)
    (join (many 2 (leaf 317 2 2 316 [203,215,287,195,16,4,2,1] cert2 (by decide +kernel) (by decide +kernel)))
    (leaf 317 2 79 16 [4,2,1] cert79 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

private theorem cert97 : Nat.Prime 97 :=
  step 97 5 [96,22,64,8,28,5,1] (by decide +kernel)
    (join (many 5 (leaf 97 5 2 96 [22,64,8,28,5,1] cert2 (by decide +kernel) (by decide +kernel)))
    (leaf 97 5 3 35 [36,6,43,25,5,1] cert3 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

private theorem cert389 : Nat.Prime 389 :=
  step 389 2 [388,115,58,35,206,64,8,2,1] (by decide +kernel)
    (join (many 2 (leaf 389 2 2 388 [115,58,35,206,64,8,2,1] cert2 (by decide +kernel) (by decide +kernel)))
    (leaf 389 2 97 16 [4,2,1] cert97 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

theorem cert97663897 : Nat.Prime 97663897 :=
  step 97663897 5 [97663896,8984936,84911207,20993180,12257334,12758578,54925860,1100341,41335773,80247833,93839370,11380695,26142985,87553911,90420278,3284501,84342354,47907418,13880749,57409663,80026416,48679787,48828125,3125,25,5,1] (by decide +kernel)
    (join (many 3 (leaf 97663897 5 2 97663896 [8984936,84911207,20993180,12257334,12758578,54925860,1100341,41335773,80247833,93839370,11380695,26142985,87553911,90420278,3284501,84342354,47907418,13880749,57409663,80026416,48679787,48828125,3125,25,5,1] cert2 (by decide +kernel) (by decide +kernel)))
    (join (many 2 (leaf 97663897 5 3 88784462 [88784463,6051345,44224970,89330009,52975066,74883458,48799147,76403584,13135755,79935196,15024071,17020727,28187971,92593638,90501331,64422707,69127129,70579971,59304522,88059284,46442261,78125,125,5,1] cert3 (by decide +kernel) (by decide +kernel)))
    (join (leaf 97663897 5 11 10879807 [73384206,8323743,79341027,74848813,2694134,46413817,85754647,14787536,5205139,74958456,58410288,86836332,446026,64417265,90243800,31660241,58218641,52876366,36883511,390625,625,25,5,1] cert11 (by decide +kernel) (by decide +kernel))
    (join (leaf 97663897 5 317 72259960 [70085949,66213580,82868848,21927183,74798982,60060958,68968423,41737866,17654990,11303283,39067427,32240793,37331564,43112702,1953125,625,25,5,1] cert317 (by decide +kernel) (by decide +kernel))
    (leaf 97663897 5 389 79079793 [38506561,11805521,32454061,89445274,49813557,32742490,97616158,32717672,96224157,53682177,30169090,89992022,76210195,46442261,78125,125,5,1] cert389 (by decide +kernel) (by decide +kernel)))))) (by decide +kernel)

private theorem cert877 : Nat.Prime 877 :=
  step 877 2 [876,151,76,712,771,299,64,8,2,1] (by decide +kernel)
    (join (many 2 (leaf 877 2 2 876 [151,76,712,771,299,64,8,2,1] cert2 (by decide +kernel) (by decide +kernel)))
    (join (leaf 877 2 3 594 [595,637,102,798,512,16,4,2,1] cert3 (by decide +kernel) (by decide +kernel))
    (leaf 877 2 73 588 [64,8,2,1] cert73 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

private theorem cert17711893 : Nat.Prime 17711893 :=
  step 17711893 5 [17711892,15905915,11341552,10673338,8496610,5382779,6716030,2910304,17440860,16469863,6305575,3086154,5144966,9550058,11365323,1972399,10793966,5966174,15606316,17644323,390625,625,25,5,1] (by decide +kernel)
    (join (many 2 (leaf 17711893 5 2 17711892 [15905915,11341552,10673338,8496610,5382779,6716030,2910304,17440860,16469863,6305575,3086154,5144966,9550058,11365323,1972399,10793966,5966174,15606316,17644323,390625,625,25,5,1] cert2 (by decide +kernel) (by decide +kernel)))
    (join (many 3 (leaf 17711893 5 3 541694 [541695,6460663,14698986,7711925,8255784,7587212,9668584,10150182,17123319,17510032,5320818,17368250,8254500,2733266,12275588,14318975,8577448,6932330,13404339,3125,25,5,1] cert3 (by decide +kernel) (by decide +kernel)))
    (join (leaf 17711893 5 11 133515 [13359477,13904935,13557992,14751800,17517516,14857904,2032193,112363,10291741,15399148,8383086,5656115,4179923,4647547,11913314,13901213,13886016,15625,125,5,1] cert11 (by decide +kernel) (by decide +kernel))
    (join (leaf 17711893 5 17 6967243 [880396,11854571,5311248,8275021,12247787,6431621,6175183,1649767,4763129,4940736,14388730,10837070,2436640,8001152,9834437,17698379,78125,125,5,1] cert17 (by decide +kernel) (by decide +kernel))
    (leaf 17711893 5 877 13590222 [4866947,15474154,14188752,9291690,9059258,15342547,6235038,3538637,9056569,9265643,1953125,625,25,5,1] cert877 (by decide +kernel) (by decide +kernel)))))) (by decide +kernel)

theorem cert106271359 : Nat.Prime 106271359 :=
  step 106271359 17 [106271358,103187351,81683550,47303720,81756657,49747012,28174305,14681922,63581551,68486378,4330612,63703883,54072341,22824951,93107194,79868191,100393312,27573404,105467120,74532981,82391725,76515687,32376802,24137569,4913,17,1] (by decide +kernel)
    (join (leaf 106271359 17 2 106271358 [103187351,81683550,47303720,81756657,49747012,28174305,14681922,63581551,68486378,4330612,63703883,54072341,22824951,93107194,79868191,100393312,27573404,105467120,74532981,82391725,76515687,32376802,24137569,4913,17,1] cert2 (by decide +kernel) (by decide +kernel))
    (join (leaf 106271359 17 3 5758634 [5758635,28894428,73297268,61800726,19539706,59130842,41586831,74676102,69497770,3763975,25093268,82922122,38739668,378540,43900699,53918706,86886578,30422025,88699225,8384336,68150087,68119106,83521,289,17,1] cert3 (by decide +kernel) (by decide +kernel))
    (leaf 106271359 17 17711893 24137569 [4913,17,1] cert17711893 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

private theorem cert461 : Nat.Prime 461 :=
  step 461 2 [460,48,255,227,249,128,8,2,1] (by decide +kernel)
    (join (many 2 (leaf 461 2 2 460 [48,255,227,249,128,8,2,1] cert2 (by decide +kernel) (by decide +kernel)))
    (join (leaf 461 2 5 88 [347,252,204,32,4,2,1] cert5 (by decide +kernel) (by decide +kernel))
    (leaf 461 2 23 262 [102,32,4,2,1] cert23 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

private theorem cert83 : Nat.Prime 83 :=
  step 83 2 [82,37,28,32,4,2,1] (by decide +kernel)
    (join (leaf 83 2 2 82 [37,28,32,4,2,1] cert2 (by decide +kernel) (by decide +kernel))
    (leaf 83 2 41 4 [2,1] cert41 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

private theorem cert499 : Nat.Prime 499 :=
  step 499 7 [498,471,107,60,265,193,343,7,1] (by decide +kernel)
    (join (leaf 499 7 2 498 [471,107,60,265,193,343,7,1] cert2 (by decide +kernel) (by decide +kernel))
    (join (leaf 499 7 3 139 [140,399,280,331,340,49,7,1] cert3 (by decide +kernel) (by decide +kernel))
    (leaf 499 7 83 384 [343,7,1] cert83 (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

private theorem cert1997 : Nat.Prime 1997 :=
  step 1997 2 [1996,1585,1204,427,492,1710,816,128,8,2,1] (by decide +kernel)
    (join (many 2 (leaf 1997 2 2 1996 [1585,1204,427,492,1710,816,128,8,2,1] cert2 (by decide +kernel) (by decide +kernel)))
    (leaf 1997 2 499 16 [4,2,1] cert499 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

theorem cert115997743 : Nat.Prime 115997743 :=
  step 115997743 3 [115997742,104678194,7351836,29380595,25164469,40669056,18161267,77461639,50018190,64891514,96951979,15247778,21254758,81967417,30009878,62177846,69390752,64423474,78888328,99272302,36907255,21857910,1594323,729,27,3,1] (by decide +kernel)
    (join (leaf 115997743 3 2 115997742 [104678194,7351836,29380595,25164469,40669056,18161267,77461639,50018190,64891514,96951979,15247778,21254758,81967417,30009878,62177846,69390752,64423474,78888328,99272302,36907255,21857910,1594323,729,27,3,1] cert2 (by decide +kernel) (by decide +kernel))
    (join (many 2 (leaf 115997743 3 3 99018419 [99018420,110337969,97625138,106741146,27933932,28232111,48137150,78662707,10713135,94935886,60510175,51426143,839351,32362261,23954224,94182311,72167291,860717,40062149,109611486,39427260,19683,81,9,3,1] cert3 (by decide +kernel) (by decide +kernel)))
    (join (leaf 115997743 3 7 95439191 [27778059,26346438,15715309,65363539,26079771,113451477,1976045,10007129,8952539,103461579,96734101,48465247,86019357,64418987,46433153,65515163,94909897,61210414,30524565,14348907,2187,27,3,1] cert7 (by decide +kernel) (by decide +kernel))
    (join (leaf 115997743 3 461 22246063 [83077300,29142863,53226092,81653037,51141380,47256150,74107801,25775119,8321295,91417296,89960123,109910262,10174855,14348907,2187,27,3,1] cert461 (by decide +kernel) (by decide +kernel))
    (leaf 115997743 3 1997 1028354 [50095891,85337919,58009616,26362623,63941879,51204112,103201366,30236109,12404065,110721765,65573730,4782969,2187,27,3,1] cert1997 (by decide +kernel) (by decide +kernel)))))) (by decide +kernel)

#print axioms cert2
#print axioms cert3
#print axioms cert31
#print axioms cert47
#print axioms cert79
#print axioms cert281
#print axioms cert457
#print axioms cert467
#print axioms cert653
#print axioms cert719
#print axioms cert739
#print axioms cert839
#print axioms cert1021
#print axioms cert1193
#print axioms cert1303
#print axioms cert1667
#print axioms cert2141
#print axioms cert5113
#print axioms cert8209
#print axioms cert12893
#print axioms cert41759
#print axioms cert72287
#print axioms cert105019
#print axioms cert15194483
#print axioms cert16509821
#print axioms cert18047537
#print axioms cert38734123
#print axioms cert45168061
#print axioms cert45678937
#print axioms cert97663897
#print axioms cert106271359
#print axioms cert115997743

end Erdos302.LocalPrimes
