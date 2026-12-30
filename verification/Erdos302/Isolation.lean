import Erdos302.Gap

namespace Erdos302

lemma three_products {a b c : ℕ} (h : Triple a b c) :
    (b-a)*(c-a) = a*a ∧ (b-a)*(b+c) = b*b ∧ (c-a)*(b+c) = c*c := by
  obtain ⟨_,ab,bc,eq⟩ := h
  have e1 := Nat.sub_add_cancel ab.le
  have e2 := Nat.sub_add_cancel (ab.trans bc).le
  refine ⟨?_,?_,?_⟩
  · nlinarith only [eq, congrArg (fun x => x*(c-a)) e1, congrArg (fun x => b*x) e2,
      congrArg (fun x => a*x) e2]
  · nlinarith only [eq, congrArg (fun x => x*(b+c)) e1]
  · nlinarith only [eq, congrArg (fun x => x*(b+c)) e2]

lemma small {a b c : ℕ} (h : Triple a b c) (cap : c ≤ 9) :
    a = 2 ∧ b = 3 ∧ c = 6 := by
  have f : ∀ a b c : Fin 10,
      0 < a.val → a.val < b.val → b.val < c.val → b.val*c.val=a.val*(b.val+c.val) →
      a.val = 2 ∧ b.val = 3 ∧ c.val = 6 := by decide
  obtain ⟨ha,hab,hbc,he⟩ := h
  exact f ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ha hab hbc he

theorem isolated {s a b c : ℕ} (hs : 0 < s) (st : Sparse s)
    (h : Triple a b c) (cap : c ≤ 9*s)
    (hit : (s ∣ a ∧ a ≤ 3*s) ∨ (s ∣ b ∧ b ≤ 3*s) ∨ (s ∣ c ∧ c ≤ 3*s)) :
    a = 2*s ∧ b = 3*s ∧ c = 6*s := by
  obtain ⟨p1,p2,p3⟩ := three_products h
  obtain ⟨ha,ab,bc,eq⟩ := h
  have all : s ∣ a ∧ s ∣ b ∧ s ∣ c := by
    rcases hit with ⟨d,_⟩|⟨d,l⟩|⟨d,l⟩
    · have ⟨i,j⟩ := split_square (A:=b-a) (B:=c-a) hs st
          (by omega) (by omega) (by omega) (by omega) (p1.symm ▸ Nat.mul_dvd_mul d d)
      exact ⟨d, Nat.sub_add_cancel ab.le ▸ Nat.dvd_add i d, Nat.sub_add_cancel (ab.trans bc).le ▸ Nat.dvd_add j d⟩
    · have ⟨i,j⟩ := split_square (A:=b-a) (B:=b+c) hs st
          (by omega) (by omega) (by omega) (by omega) (p2.symm ▸ Nat.mul_dvd_mul d d)
      have dal : s ∣ (b-a)+a := by rwa [Nat.sub_add_cancel ab.le]
      exact ⟨(Nat.dvd_add_right i).mp dal,d,(Nat.dvd_add_right d).mp j⟩
    · have ⟨i,j⟩ := split_square (A:=c-a) (B:=b+c) hs st
          (by omega) (by omega) (by omega) (by omega) (p3.symm ▸ Nat.mul_dvd_mul d d)
      have dal : s ∣ (c-a)+a := by rwa [Nat.sub_add_cancel (ab.trans bc).le]
      exact ⟨(Nat.dvd_add_right i).mp dal,(Nat.dvd_add_left d).mp j,d⟩
  obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩⟩ := all
  have hh : Triple u v w := by
    refine ⟨Nat.pos_of_dvd_of_pos (dvd_mul_left u s) ha,
      Nat.lt_of_mul_lt_mul_left ab, Nat.lt_of_mul_lt_mul_left bc,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hs hs)
    calc
      s*s*(v*w) = s*v*(s*w) := by ring
      _ = s*u*(s*v+s*w) := eq
      _ = s*s*(u*(v+w)) := by ring
  rw [mul_comm 9 s] at cap
  obtain ⟨rfl,rfl,rfl⟩ := small hh (Nat.le_of_mul_le_mul_left cap hs)
  simp only [mul_comm s, and_self]

#print axioms isolated
end Erdos302

namespace Erdos302

lemma middle_divisor {p q D : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (lt : q < p) (lo : p*q < D) (hi : D < 2*(p*q))
    (hd : D ∣ (p*q)*(p*q)) : D = p*p := by
  rw [mul_mul_mul_comm] at hd
  obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  rw [← pow_two] at hu hv
  obtain ⟨i,hi',rfl⟩ := (Nat.dvd_prime_pow hp).mp hu
  obtain ⟨j,hj',rfl⟩ := (Nat.dvd_prime_pow hq).mp hv
  have l1 := Nat.mul_le_mul_right q lt.le
  have l2 := Nat.mul_le_mul_left (p*q) hq.two_le
  have l3 := Nat.mul_le_mul_left (p*q) hp.two_le
  have l4 := Nat.mul_le_mul_left (p*q) (show 2 ≤ p*q by
    exact hp.two_le.trans (Nat.le_of_dvd (Nat.mul_pos hp.pos hq.pos) (dvd_mul_right p q)))
  have ii : i=0 ∨ i=1 ∨ i=2 := by omega
  have jj : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases ii with rfl|rfl|rfl <;> rcases jj with rfl|rfl|rfl <;>
    simp only [pow_zero, pow_one, pow_two, one_mul, mul_one] at * <;>
    nlinarith [hp.two_le,hq.two_le]

theorem last_edge {p q t a b : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (rel : p = q + 6*t) (ht : 0 < t) (h : Triple a b (p*q)) :
    b = 6*(p*t) := by
  have hprod := (three_products h).2.2
  obtain ⟨_,ab,bc,_⟩ := h
  have hdiv : b+p*q ∣ (p*q)*(p*q) := by
    rw [← hprod]; exact dvd_mul_left _ _
  have last := middle_divisor hp hq (by omega) (by omega) (by omega) hdiv
  nlinarith [congrArg (fun x => p*x) rel]
#print axioms last_edge
end Erdos302
