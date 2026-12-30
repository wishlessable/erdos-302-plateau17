import Erdos302.Isolation

/-!
A scale s whose distinct divisors have ratio at least k cannot put all
of s² into a pair of positive factors < k*s except by putting s into
each factor. We use the strict upper bound so that ratio k is allowed.
-/
namespace Erdos302.Scale

def Separated (k s : ℕ) : Prop :=
  ∀ d e : ℕ, d ∣ s → e ∣ s → d < k*e → e < k*d → d = e

theorem separated_prime {k p : ℕ} (hp : Nat.Prime p) (big : k ≤ p) :
    Separated k p := by
  intro d e hd he de ed
  rcases (Nat.dvd_prime hp).mp hd with rfl|rfl <;>
    rcases (Nat.dvd_prime hp).mp he with rfl|rfl <;> simp at * <;> omega

theorem separated_power {k p : ℕ} (hp : Nat.Prime p) (big : k ≤ p) (j : ℕ) :
    Separated k (p^j) := by
  have growth (u v : ℕ) (lt : u < v) : k*p^u ≤ p^v := by
    calc
      k*p^u ≤ p*p^u := Nat.mul_le_mul_right _ big
      _ = p^(u+1) := (pow_succ' p u).symm
      _ ≤ p^v := Nat.pow_le_pow_right hp.pos lt
  intro d e hd he de ed
  obtain ⟨u,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  obtain ⟨v,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp he
  rcases lt_trichotomy u v with lt|eq|gt
  · exact False.elim (Nat.not_lt_of_ge (growth u v lt) ed)
  · rw [eq]
  · exact False.elim (Nat.not_lt_of_ge (growth v u gt) de)

theorem separated_mul {k t p : ℕ} (ht : 0 < t) (st : Separated k t)
    (hp : Nat.Prime p) (big : k*t ≤ p) : Separated k (p*t) := by
  have classify : ∀ d : ℕ, d ∣ p*t → d ∣ t ∨ ∃ u, u ∣ t ∧ d = p*u := by
    intro d hd
    obtain ⟨x,y,hx,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    rcases (Nat.dvd_prime hp).mp hx with h|h
    · left; simpa [h] using hy
    · right; exact ⟨y,hy,by rw [h]⟩
  intro d e hd he de ed
  have hd0 := Nat.pos_of_dvd_of_pos hd (Nat.mul_pos hp.pos ht)
  have he0 := Nat.pos_of_dvd_of_pos he (Nat.mul_pos hp.pos ht)
  rcases classify d hd with a|⟨u,hu,rfl⟩ <;> rcases classify e he with b|⟨v,hv,rfl⟩
  · exact st d e a b de ed
  · have kd := Nat.mul_le_mul_left k (Nat.le_of_dvd ht a)
    have : p ≤ p*v := Nat.le_of_dvd he0 (dvd_mul_right p v)
    omega
  · have ke := Nat.mul_le_mul_left k (Nat.le_of_dvd ht b)
    have : p ≤ p*u := Nat.le_of_dvd hd0 (dvd_mul_right p u)
    omega
  · rw [mul_left_comm k p v] at de
    rw [mul_left_comm k p u] at ed
    exact congrArg (p * ·) (st u v hu hv (Nat.lt_of_mul_lt_mul_left de)
      (Nat.lt_of_mul_lt_mul_left ed))

theorem split {k s A B : ℕ} (hs : 0 < s) (sep : Separated k s)
    (a : 0 < A) (b : 0 < B) (ha : A < k*s) (hb : B < k*s)
    (h : s*s ∣ A*B) : s ∣ A ∧ s ∣ B := by
  obtain ⟨d,e,⟨u,rfl⟩,⟨v,rfl⟩,hsplit⟩ :=
    exists_dvd_and_dvd_of_dvd_mul (dvd_trans (dvd_mul_right s s) h)
  have he : 0 < e := Nat.pos_of_dvd_of_pos (dvd_mul_right e v) b
  rw [mul_mul_mul_comm d u e v, ← hsplit] at h
  have hrest : s ∣ u*v := (Nat.mul_dvd_mul_iff_left hs).mp h
  obtain ⟨x,y,hx,hy,hsplit'⟩ := exists_dvd_and_dvd_of_dvd_mul hrest
  have hu : 0 < u := Nat.pos_of_dvd_of_pos (dvd_mul_left u d) a
  have hv : 0 < v := Nat.pos_of_dvd_of_pos (dvd_mul_left v e) b
  have xe : x < k*e := by
    rw [hsplit,mul_left_comm k d e] at ha
    exact lt_of_le_of_lt (Nat.le_of_dvd hu hx) (Nat.lt_of_mul_lt_mul_left ha)
  have yd : y < k*d := by
    rw [hsplit,mul_comm d e,mul_left_comm k e d] at hb
    exact lt_of_le_of_lt (Nat.le_of_dvd hv hy) (Nat.lt_of_mul_lt_mul_left hb)
  have ex : e < k*x := by
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    calc
      d*e = x*y := hsplit.symm.trans hsplit'
      _ < x*(k*d) := Nat.mul_lt_mul_of_pos_left yd (Nat.pos_of_dvd_of_pos hx hu)
      _ = d*(k*x) := by ring
  have eq : x = e := sep x e (by rw [hsplit']; exact dvd_mul_right x y)
      (by rw [hsplit]; exact dvd_mul_left e d) xe ex
  subst x
  have yd' : y = d := Nat.eq_of_mul_eq_mul_left he
    (hsplit'.symm.trans (hsplit.trans (mul_comm d e)))
  subst y
  constructor
  · rw [hsplit]; exact Nat.mul_dvd_mul_left d hx
  · rw [hsplit, mul_comm d e]; exact Nat.mul_dvd_mul_left e hy

theorem same_block {k s a b c : ℕ} (hs : 0 < s) (sep : Separated k s)
    (h : Triple a b c)
    (hit : (s ∣ a ∧ c < k*s) ∨ ((s ∣ b ∨ s ∣ c) ∧ b+c < k*s)) :
    s ∣ a ∧ s ∣ b ∧ s ∣ c := by
  obtain ⟨p1,p2,p3⟩ := three_products h
  obtain ⟨ha,ab,bc,eq⟩ := h
  rcases hit with ⟨d,le⟩|⟨(d|d),le⟩
  · have ⟨i,j⟩ := split (A := b-a) (B := c-a) hs sep
      (by omega) (by omega) (by omega) (by omega) (p1.symm ▸ Nat.mul_dvd_mul d d)
    exact ⟨d,Nat.sub_add_cancel ab.le ▸ Nat.dvd_add i d,
      Nat.sub_add_cancel (ab.trans bc).le ▸ Nat.dvd_add j d⟩
  · have ⟨i,j⟩ := split (A := b-a) (B := b+c) hs sep
      (by omega) (by omega) (by omega) (by omega) (p2.symm ▸ Nat.mul_dvd_mul d d)
    have dal : s ∣ (b-a)+a := by rwa [Nat.sub_add_cancel ab.le]
    exact ⟨(Nat.dvd_add_right i).mp dal,d,(Nat.dvd_add_right d).mp j⟩
  · have ⟨i,j⟩ := split (A := c-a) (B := b+c) hs sep
      (by omega) (by omega) (by omega) (by omega) (p3.symm ▸ Nat.mul_dvd_mul d d)
    have dal : s ∣ (c-a)+a := by rwa [Nat.sub_add_cancel (ab.trans bc).le]
    exact ⟨(Nat.dvd_add_right i).mp dal,(Nat.dvd_add_left d).mp j,d⟩

#print axioms separated_power
#print axioms split
#print axioms same_block
end Erdos302.Scale
