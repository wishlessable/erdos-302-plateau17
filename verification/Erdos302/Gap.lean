import Erdos302.Smoke
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos302

/-- Distinct divisors are separated by a factor strictly larger than 12. -/
def Sparse (s : ℕ) : Prop :=
  ∀ d e : ℕ, d ∣ s → e ∣ s → d ≤ 12*e → e ≤ 12*d → d = e

lemma sparse_mul {t p : ℕ} (ht : 0 < t) (st : Sparse t)
    (hp : Nat.Prime p) (large : 12*t < p) : Sparse (p*t) := by
  have classify : ∀ d : ℕ, d ∣ p*t → d ∣ t ∨ ∃ u, u ∣ t ∧ d = p*u := by
    intro d hd
    obtain ⟨x,y,hx,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    rcases (Nat.dvd_prime hp).mp hx with h|h
    · left; simpa [h] using hy
    · right; exact ⟨y,hy,by rw [h]⟩
  intro d e hd he de ed
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.mul_pos hp.pos ht)
  have he0 : 0 < e := Nat.pos_of_dvd_of_pos he (Nat.mul_pos hp.pos ht)
  rcases classify d hd with a|⟨u,hu,rfl⟩ <;> rcases classify e he with b|⟨v,hv,rfl⟩
  · exact st d e a b de ed
  · have := Nat.le_of_dvd ht a
    have : p ≤ p*v := Nat.le_of_dvd he0 (dvd_mul_right p v)
    omega
  · have := Nat.le_of_dvd ht b
    have : p ≤ p*u := Nat.le_of_dvd hd0 (dvd_mul_right p u)
    omega
  · rw [mul_left_comm 12 p v] at de
    rw [mul_left_comm 12 p u] at ed
    exact congrArg (p * ·) (st u v hu hv (Nat.le_of_mul_le_mul_left de hp.pos)
        (Nat.le_of_mul_le_mul_left ed hp.pos))

/-- A bounded factorisation carrying s^2 must split s equally. -/
theorem split_square {s A B : ℕ} (hs : 0 < s) (st : Sparse s)
    (a : 0 < A) (b : 0 < B) (ha : A ≤ 12*s) (hb : B ≤ 12*s)
    (h : s*s ∣ A*B) : s ∣ A ∧ s ∣ B := by
  obtain ⟨d,e,⟨u,rfl⟩,⟨v,rfl⟩,hsplit⟩ :=
    exists_dvd_and_dvd_of_dvd_mul (dvd_trans (dvd_mul_right s s) h)
  have hd : 0 < d := Nat.pos_of_dvd_of_pos (dvd_mul_right d u) a
  have he : 0 < e := Nat.pos_of_dvd_of_pos (dvd_mul_right e v) b
  rw [mul_mul_mul_comm d u e v, ← hsplit] at h
  have hrest : s ∣ u*v := (Nat.mul_dvd_mul_iff_left hs).mp h
  obtain ⟨x,y,hx,hy,hsplit'⟩ := exists_dvd_and_dvd_of_dvd_mul hrest
  have hu : 0 < u := Nat.pos_of_dvd_of_pos (dvd_mul_left u d) a
  have hv : 0 < v := Nat.pos_of_dvd_of_pos (dvd_mul_left v e) b
  have xe : x ≤ 12*e := by
    rw [hsplit, mul_left_comm 12 d e] at ha
    exact (Nat.le_of_dvd hu hx).trans (Nat.le_of_mul_le_mul_left ha hd)
  have yd : y ≤ 12*d := by
    rw [hsplit, mul_comm d e, mul_left_comm 12 e d] at hb
    exact (Nat.le_of_dvd hv hy).trans (Nat.le_of_mul_le_mul_left hb he)
  have ex : e ≤ 12*x := by
    apply Nat.le_of_mul_le_mul_left _ hd
    calc
      d*e = x*y := hsplit.symm.trans hsplit'
      _ ≤ x*(12*d) := Nat.mul_le_mul_left x yd
      _ = d*(12*x) := by ring
  have eq : x = e := st x e (by rw [hsplit']; exact dvd_mul_right x y)
      (by rw [hsplit]; exact dvd_mul_left e d) xe ex
  subst x
  have yd' : y = d := Nat.eq_of_mul_eq_mul_left he
      (hsplit'.symm.trans (hsplit.trans (mul_comm d e)))
  subst y
  constructor
  · rw [hsplit]; exact Nat.mul_dvd_mul_left d hx
  · rw [hsplit, mul_comm d e]; exact Nat.mul_dvd_mul_left e hy

#print axioms split_square
end Erdos302
