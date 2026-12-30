import Erdos302.Divisors
import Erdos302.ExtendFamily

/-!
A local exchange certificate. Each of the listed triples costs at
least one deletion. We retain two vertices per triple and certify
that every edge touching a retained vertex meets a removed vertex.
No enumeration of the whole interval or assumption on its optimum.
-/
namespace Erdos302.Local
open Finset Scale

def blocked (C : Finset ℕ) (x y z : ℕ) : Prop := x ∈ C ∨ y ∈ C ∨ z ∈ C

instance (C : Finset ℕ) (x y z : ℕ) : Decidable (blocked C x y z) := by
  unfold blocked
  infer_instance

def protectedAt (N : ℕ) (C : Finset ℕ) (x : ℕ) : Prop :=
  ∀ a b c : ℕ, Triple a b c → c < N → (a = x ∨ b = x ∨ c = x) → blocked C a b c

def testFactor (N : ℕ) (C : Finset ℕ) (x d : ℕ) : Bool :=
  decide (d ≤ x) ||
  ((decide (N ≤ x+d) || decide (blocked C x (x+x*x/d) (x+d))) &&
   (decide (d = 2*x) || decide (N ≤ d-x) || decide (blocked C x (x-x*x/d) (d-x))))

theorem primes_append {ps qs : List ℕ} (hp : PrimeList ps) (hq : PrimeList qs) :
    PrimeList (ps ++ qs) := by
  induction ps with
  | nil => exact hq
  | cons p ps ih =>
    have h : p.Prime ∧ PrimeList ps := hp
    exact ⟨h.1, ih h.2⟩

theorem protect {N x : ℕ} {C : Finset ℕ} (ps : List ℕ)
    (hp : PrimeList ps) (heq : ps.prod = x)
    (ok : (allDivisors (ps ++ ps)).all (testFactor N C x) = true) :
    protectedAt N C x := by
  have test (d : ℕ) (gt : x < d) (dvd : d ∣ x*x) :
      (x+d < N → blocked C x (x+x*x/d) (x+d)) ∧
      (d ≠ 2*x → d-x < N → blocked C x (x-x*x/d) (d-x)) := by
    have mem : d ∈ allDivisors (ps ++ ps) := divisor_mem (primes_append hp hp)
      (by rw [List.prod_append, heq]; exact dvd)
    have h := List.all_eq_true.mp ok d mem
    simp only [testFactor, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with bad|⟨u,v⟩
    · omega
    constructor
    · intro sm
      exact u.resolve_left (by omega)
    · intro ne sm
      exact v.resolve_left (by omega)
  intro a b c tri small hit
  obtain ⟨p1,p2,p3⟩ := three_products tri
  obtain ⟨_,ab,bc,_⟩ := tri
  rcases hit with rfl|rfl|rfl
  · have hca : a < c-a := by
      by_contra! le
      have h := Nat.mul_lt_mul_of_pos_right
        (show b-a < a from by omega) (show 0 < c-a from by omega)
      have hh := Nat.mul_le_mul_left a le
      omega
    have h := (test (c-a) hca (p1 ▸ dvd_mul_left (c-a) (b-a))).1
      (by omega)
    have div : a*a/(c-a) = b-a := by
      rw [← p1, Nat.mul_div_cancel _ (show 0 < c-a from by omega)]
    rwa [div, Nat.add_sub_of_le ab.le, Nat.add_sub_of_le (ab.trans bc).le] at h
  · have h := (test (b+c) (by omega) (p2 ▸ dvd_mul_left (b+c) (b-a))).2
      (by omega) (by omega)
    have div : b*b/(b+c) = b-a := by
      rw [← p2, Nat.mul_div_cancel _ (show 0 < b+c from by omega)]
    rw [div, Nat.sub_sub_self ab.le, Nat.add_sub_cancel_left] at h
    unfold blocked at *
    tauto
  · have h := (test (b+c) (by omega) (p3 ▸ dvd_mul_left (b+c) (c-a))).2
      (by omega) (by omega)
    have div : c*c/(b+c) = c-a := by
      rw [← p3, Nat.mul_div_cancel _ (show 0 < b+c from by omega)]
    rw [div, Nat.sub_sub_self (ab.trans bc).le, Nat.add_sub_cancel] at h
    unfold blocked at *
    tauto

abbrev Row := ℕ × ℕ × ℕ
def pts (e : Row) : Finset ℕ := {e.1, e.2.1, e.2.2}
def verts : List Row → Finset ℕ
  | [] => ∅
  | e :: es => pts e ∪ verts es

def valid (e : Row) : Bool :=
  decide (0 < e.1 ∧ e.1 < e.2.1 ∧ e.2.1 < e.2.2 ∧
    e.2.1*e.2.2 = e.1*(e.2.1+e.2.2) ∧ (pts e).card = 3)

theorem cost {N : ℕ} (es : List Row) (ok : es.all valid = true)
    {S : Finset ℕ} (h : Good N S) :
    S.card ≤ (S \ verts es).card + 2*es.length := by
  induction es generalizing S with
  | nil => simp [verts]
  | cons e es ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    have good := ok.1
    simp only [valid, decide_eq_true_eq] at good
    obtain ⟨a,b,c,d,sz⟩ := good
    have proper : S ∩ pts e ⊂ pts e := by
      refine ⟨inter_subset_right, ?_⟩
      intro sub
      exact h.2 _ _ _ ⟨a,b,c,d⟩
        (mem_inter.mp (sub (show e.1 ∈ pts e by simp [pts]))).1
        (mem_inter.mp (sub (show e.2.1 ∈ pts e by simp [pts]))).1
        (mem_inter.mp (sub (show e.2.2 ∈ pts e by simp [pts]))).1
    have hcard := card_lt_card proper
    have eq := card_sdiff_add_card_inter S (pts e)
    have sub : S \ pts e ⊆ S := sdiff_subset
    have prior := ih ok.2 (S := S \ pts e)
      ⟨fun x hx => h.1 x (sub hx),fun i j k t x y z => h.2 i j k t (sub x) (sub y) (sub z)⟩
    have id : (S \ pts e) \ verts es = S \ (pts e ∪ verts es) := by
      ext v
      simp only [mem_sdiff, mem_union]
      tauto
    rw [id] at prior
    rw [verts, List.length_cons]
    omega

theorem flat_of_exchange {N : ℕ} (es : List Row) (C X : Finset ℕ)
    (ok : es.all valid = true) (cover : C ⊆ verts es) (inside : X ⊆ verts es)
    (dis : Disjoint X C) (top : N ∈ C) (sz : 2*es.length ≤ X.card)
    (rangeX : ∀ x ∈ X, 0 < x ∧ x < N)
    (protectX : ∀ x ∈ X, protectedAt N C x) :
    f N = f (N-1) := by
  obtain ⟨S,h,eq⟩ := optimum N
  let R := S \ verts es
  let T := R ∪ X
  have safe : ∀ x ∈ T, x ∉ C := by
    intro x hx xc
    rcases mem_union.mp hx with u|v
    · exact (mem_sdiff.mp u).2 (cover xc)
    · exact disjoint_left.mp dis v xc
  have rng : ∀ x ∈ T, 0 < x ∧ x ≤ N-1 := by
    intro x hx
    have ne : x ≠ N := fun e => safe x hx (e ▸ top)
    rcases mem_union.mp hx with u|v
    · have := h.1 x (mem_sdiff.mp u).1
      omega
    · have := rangeX x v
      omega
  have next : Good (N-1) T := by
    refine ⟨rng,?_⟩
    intro a b c tri ha hb hc
    have lt : c < N := by have := rng c hc; omega
    have avoid : ¬ blocked C a b c := by
      intro hbad
      rcases hbad with u|u|u
      · exact safe _ ha u
      · exact safe _ hb u
      · exact safe _ hc u
    have old (x : ℕ) (hx : x ∈ T) (hit : a=x ∨ b=x ∨ c=x) : x ∈ S := by
      rcases mem_union.mp hx with u|u
      · exact (mem_sdiff.mp u).1
      · exact (avoid (protectX x u a b c tri lt hit)).elim
    exact h.2 _ _ _ tri (old _ ha (.inl rfl)) (old _ hb (.inr (.inl rfl)))
      (old _ hc (.inr (.inr rfl)))
  have dx : Disjoint R X := disjoint_left.mpr fun _ hr hx => (mem_sdiff.mp hr).2 (inside hx)
  have count : T.card = R.card + X.card := card_union_of_disjoint dx
  have upper := bound next
  have cst : S.card ≤ R.card + 2*es.length := cost es ok h
  exact le_antisymm (by omega) (monotone_step _)

#print axioms protect
#print axioms flat_of_exchange
end Erdos302.Local
