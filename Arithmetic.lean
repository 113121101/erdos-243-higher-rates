-- Adapted for Lean 4.37.1. For credits and changes see NOTICE.
module

public import Mathlib.Algebra.CharP.CharAndCard
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fin.Pigeonhole
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Polynomial.IntegralNormalization
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.Tactic
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Vandermonde

@[expose] public section

-- Binomial bound

open Finset
namespace Rates
set_option maxHeartbeats 2000000

theorem carry {p n a b i : ℕ} (hp : p.Prime) (hi : 0 < i)
    (hn : n < p^i) (ha : a < p^i) (h : p^i ≤ n + a)
    (hb : Nat.log p (n+a) < b) : 1 ≤ (Nat.choose (n+a) a).factorization p := by
  rw [Nat.factorization_choose' hp hb]
  apply Finset.card_pos.mpr
  exact ⟨i, mem_filter.mpr ⟨mem_Ico.mpr ⟨hi,lt_of_le_of_lt ((Nat.le_log_iff_pow_le hp.one_lt
    (by have := pow_pos hp.pos i; omega)).mpr h) hb⟩, by
      rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt ha, add_comm]; exact h⟩⟩

theorem cover (n : ℕ) : ∃ u : ℕ, 0 < u ∧ u ≤ 4^n ∧
    ∀ p : ℕ, p.Prime → ∀ i : ℕ, p^i ≤ n → i ≤ u.factorization p := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ 1
    · refine ⟨1, by decide, show 0 < 4^n by positivity, fun p hp i hi => ?_⟩
      by_cases h : i = 0
      · omega
      have hh := Nat.pow_le_pow_right hp.pos (show 1 ≤ i by omega)
      rw [pow_one] at hh
      have := hp.two_le
      omega
    let a := n/2
    let b := n-a
    have hab : a ≤ b := by unfold b a; omega
    have he : b+a=n := by unfold b a; omega
    obtain ⟨u,hu,hub,huv⟩ := ih b (by unfold b a; omega)
    have hc : 0 < n.choose a := Nat.choose_pos (by omega)
    refine ⟨u*n.choose a, Nat.mul_pos hu hc,?_,?_⟩
    · have cn : n.choose a ≤ 2^(n-1) := by
        simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using Nat.choose_succ_le_two_pow (n-1) a
      apply le_trans (Nat.mul_le_mul hub cn)
      rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold b a; omega)
    intro p hp i hi
    rw [Nat.factorization_mul hu.ne' hc.ne', add_apply]
    by_cases h : p^i ≤ b
    · exact (huv p hp i h).trans (Nat.le_add_right _ _)
    have hb : 1 ≤ (n.choose a).factorization p := by
      rw [← he]
      exact carry hp (i:=i) (by by_contra! e; rw [show i = 0 by omega, pow_zero] at h; omega)
        (by omega) (by omega) (by omega) (Nat.lt_succ_self _)
    cases i with
    | zero => omega
    | succ i =>
      have h1 := Nat.mul_le_mul_left (p^i) hp.two_le
      rw [pow_succ] at hi
      have := huv p hp i (by omega)
      omega

theorem carry_case {k q : ℕ} (h : q ≤ 2*k % q + 4*k % q) (hq : 0 < q) :
    q ≤ k ∨ q ≤ k%q + 2*k%q ∨ (4*k < q ∧ q ≤ 6*k) := by
  by_cases h₀ : q ≤ k
  · exact .inl h₀
  rw [Nat.mod_eq_of_lt (by omega : k < q)]
  by_cases h₁ : 2*k < q
  · rw [Nat.mod_eq_of_lt h₁] at h ⊢
    by_cases h₂ : 4*k < q
    · rw [Nat.mod_eq_of_lt h₂] at h
      omega
    rw [Nat.mod_eq_sub_mod (by omega : q ≤ 4*k)] at h
    rw [Nat.mod_eq_of_lt (by omega : 4*k-q < q)] at h
    omega
  have he : 2*k % q = 2*k-q := by
    rw [Nat.mod_eq_sub_mod (by omega : q ≤ 2*k), Nat.mod_eq_of_lt (by omega)]
  rw [he] at h ⊢
  by_cases h₃ : 2*q ≤ 3*k
  · omega
  have he' : 4*k % q = 4*k-q-q := by
    rw [Nat.mod_eq_sub_mod (by omega : q ≤ 4*k), Nat.mod_eq_sub_mod (by omega : q ≤ 4*k-q),
      Nat.mod_eq_of_lt (by omega)]
  rw [he'] at h
  omega

theorem compare {k p u v w : ℕ} (hk : 500 ≤ k) (hp : p.Prime)
    (hu : ∀ i : ℕ, p^i ≤ k → i ≤ u.factorization p)
    (hv : ∀ i : ℕ, p^i ≤ k/8 → i ≤ v.factorization p)
    (hw : 4*k < p → p ≤ 6*k → 1 ≤ w.factorization p) :
    ((6*k).choose (2*k)).factorization p ≤
    ((3*k).choose k).factorization p + u.factorization p +
      (v.factorization p + w.factorization p) := by
  let B := 6*k+1
  rw [Nat.factorization_choose (b:=B) hp (by omega) (by
        exact Nat.lt_succ_of_le (Nat.log_le_self _ _)),
      Nat.factorization_choose (b:=B) hp (by omega) (by
        exact Nat.lt_succ_of_le ((Nat.log_le_self _ _).trans (by omega))),
      show 6*k-2*k = 4*k by omega, show 3*k-k = 2*k by omega]
  let A := (Ico 1 B).filter fun i => p^i ≤ k % p^i + 2*k % p^i
  let U := Icc 1 (u.factorization p)
  let V := (Icc 1 (v.factorization p + w.factorization p)).image (fun j => if 4*k < p then j else Nat.log p (6*k))
  have hs : {i ∈ Ico 1 B | p^i ≤ 2*k % p^i + 4*k % p^i} ⊆ A ∪ U ∪ V := by
    intro i hi
    obtain ⟨hib, hc⟩ := mem_filter.mp hi
    have hi1 := (mem_Ico.mp hib).1
    rcases carry_case hc (pow_pos hp.pos _) with h | h | ⟨h1,h2⟩
    · exact mem_union_left _ (mem_union_right _ (mem_Icc.mpr ⟨hi1,hu i h⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hib,h⟩))
    apply mem_union_right
    have hil : i ≤ Nat.log p (6*k) := (Nat.le_log_iff_pow_le hp.one_lt (by omega)).mpr h2
    have he : Nat.log p (6*k) = i := by
      apply le_antisymm _ hil
      exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow hp.one_lt (by omega)).mpr (by
        rw [pow_succ]; nlinarith [hp.two_le]))
    by_cases hi2 : i = 1
    · rw [hi2] at h1 h2 ⊢
      rw [pow_one] at h1 h2
      exact mem_image.mpr ⟨1,mem_Icc.mpr ⟨le_rfl, by have := hw h1 h2; omega⟩,ite_eq_left h1⟩
    have hpp : p^2 ≤ 6*k := (Nat.pow_le_pow_right hp.pos (show 2 ≤ i by omega)).trans h2
    have hpk : p ≤ k/8 := by
      by_contra! h
      have : k < 8*p := by omega
      nlinarith
    have hv1 := hv 1 (by simpa using hpk)
    exact mem_image.mpr ⟨1,mem_Icc.mpr ⟨le_rfl, by omega⟩,by rw [ite_eq_right (by omega : ¬4*k < p),he]⟩
  apply (card_le_card hs).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · apply (card_union_le _ _).trans
    simp [U,A,Nat.card_Icc]
  · apply card_image_le.trans
    simp [Nat.card_Icc]

theorem vand (k l : ℕ) :
    (3*k).choose k * (3*l).choose l ≤ (3*(k+l)).choose (k+l) := by
  rw [mul_add,Nat.add_choose_eq]
  exact Finset.single_le_sum (f:=fun ij : ℕ × ℕ => (3*k).choose ij.1 * (3*l).choose ij.2)
    (fun _ _ => Nat.zero_le _) (show (k,l) ∈ Finset.antidiagonal (k+l) from
      Finset.mem_antidiagonal.mpr rfl)

theorem block (k : ℕ) : 2^(24*(k/10)) ≤ (3*k).choose k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h : k < 10
    · rw [Nat.div_eq_of_lt h,mul_zero,pow_zero]
      exact Nat.choose_pos (by omega)
    let j := k-10
    have v := vand j 10
    rw [show j+10=k by unfold j; omega] at v
    apply le_trans _ v
    rw [show 24*(k/10) = 24*(j/10)+24 by unfold j;omega,pow_add]
    exact Nat.mul_le_mul (ih j (by unfold j;omega))
      (by rw [Nat.choose_eq_fast_choose]; decide +kernel)

theorem growth (j : ℕ) (hj : 200 ≤ j) : 2^22 * (100*j)^8 < 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide +kernel
  | succ j hj ih =>
    rw [pow_succ _ j]
    have hh : 100*(j+1) ≤ 101*j := by omega
    have hv := Nat.pow_le_pow_left hh 8
    rw [mul_pow 101] at hv
    have hx : 101^8 < 100^8*2 := by decide
    rw [mul_pow] at ih
    nlinarith only [ih, hv, Nat.mul_le_mul_right (j^8) hx.le]

theorem bigbound {k d : ℕ} (hk : 2000 ≤ k) (hd : d ≤ 6*k+7) :
    4^k * 4^(k/8) * (2*d^3*(4*k+1)*(4*k+2)*(4*k+3)*(4*k+4)) <
      (3*k).choose k := by
  let j := k/10
  have hj : 200 ≤ j := by unfold j;omega
  have h : 2*d^3*(4*k+1)*(4*k+2)*(4*k+3)*(4*k+4) ≤ (100*j)^8 := by
    have he : (100*j)^8 = (100*j)*(100*j)^3*(100*j)*(100*j)*(100*j)*(100*j) := by ring
    rw [he]; gcongr <;> unfold j <;> omega
  apply lt_of_lt_of_le _ (block k)
  have hu : 4^k*4^(k/8) ≤ 2^(23*j+22) := by
    rw [show (4:ℕ)=2^2 by decide, ← pow_mul, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold j; omega)
  apply lt_of_le_of_lt (Nat.mul_le_mul hu h)
  rw [pow_add, mul_assoc,show 24*(k/10)=23*j+j by unfold j; omega,pow_add]
  exact Nat.mul_lt_mul_of_pos_left (growth j hj) (by positivity)

theorem large {m d : ℕ} (hm : 0 < m) (hd : 12002 ≤ d) (hb : m ≤ 2*d^3)
    (force : ∀ p : ℕ, p.Prime → 2*d < 3*p → p+2 ≤ d → p ∣ m) : False := by
  let k := (d-2)/6
  have hk : 2000 ≤ k := by unfold k;omega
  have de : 6*k+2 ≤ d := by unfold k;omega
  have df : d ≤ 6*k+7 := by unfold k;omega
  let w := m*(4*k+1)*(4*k+2)*(4*k+3)*(4*k+4)
  have hw : 0 < w := by unfold w; positivity
  obtain ⟨u,hu,hu1,hu2⟩ := cover k
  obtain ⟨v,hv,hv1,hv2⟩ := cover (k/8)
  have ha : 0 < (3*k).choose k := Nat.choose_pos (by omega)
  have hc : 0 < (6*k).choose (2*k) := Nat.choose_pos (by omega)
  have hdv : (6*k).choose (2*k) ∣ (3*k).choose k * u * (v*w) := by
    apply (Nat.factorization_le_iff_dvd hc.ne' (by positivity)).mp
    intro p
    by_cases hp : p.Prime
    · rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul ha.ne' hu.ne', Nat.factorization_mul hv.ne' hw.ne']
      simp only [add_apply]
      apply compare (by omega) hp (hu2 p hp) (hv2 p hp)
      intro hl hh
      have hdw : p ∣ w := by
        unfold w
        rw [hp.dvd_mul,hp.dvd_mul,hp.dvd_mul,hp.dvd_mul]
        by_cases he : 4*k+5 ≤ p
        · exact .inl (.inl (.inl (.inl (force p hp (by omega) (by omega)))))
        have : p = 4*k+1 ∨ p = 4*k+2 ∨ p = 4*k+3 ∨ p = 4*k+4 := by omega
        rcases this with h|h|h|h <;> simp [← h]
      simpa only [hp.factorization_self] using
        (Nat.factorization_le_factorization_of_dvd_right (a:=p) hdw hp.ne_zero hw.ne')
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  have v1 := vand k k
  rw [show 3*(k+k)=6*k by omega,show k+k=2*k by omega] at v1
  have vle := v1.trans (Nat.le_of_dvd (by positivity) hdv)
  rw [mul_assoc,← mul_assoc u] at vle
  have v2 := Nat.le_of_mul_le_mul_left vle ha
  have he := bigbound hk df
  exact (not_lt_of_ge v2) (lt_of_le_of_lt (by unfold w; gcongr) he)
end Rates



-- Arithmetic and certificates
open Finset
namespace Rates
set_option maxHeartbeats 1400000

def P {R : Type*} [CommRing R] (d : ℕ) (x : R) := ∏ i ∈ range d, (x + (i:R))
def Q {R : Type*} [CommRing R] (d : ℕ) (m c x : R) := m * P d x + (d.factorial:R)*c
theorem mapP {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (d : ℕ) (x : R) :
    f (P d x) = P d (f x) := by simp [P,map_prod]
theorem mapQ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (d : ℕ) (m c x : R) :
    f (Q d m c x) = Q d (f m) (f c) (f x) := by simp only [Q,map_add,map_mul,mapP,map_natCast]

theorem Qcast (d m : ℕ) (c x : ℤ) {R : Type*} [CommRing R] :
    (↑(Q d (m:ℤ) c x) : R) = Q d (m:R) c x := by
  simpa using mapQ (Int.castRingHom R) d m c x

theorem value (d i m : ℕ) (c : ℤ) :
    Q d (m:ℤ) c ((i:ℤ)+1-d) = d.factorial*((m:ℤ)*i.choose d+c) := by
  have e : P d ((i:ℤ)+1-d) = (d.factorial:ℤ)*i.choose d := by
    by_cases h : i < d
    · rw [Nat.choose_eq_zero_of_lt h,Nat.cast_zero,mul_zero]
      exact Finset.prod_eq_zero (mem_range.mpr (show d-1-i < d by omega)) (show
        (i:ℤ)+1-d+↑(d-1-i : ℕ) = 0 by omega)
    let n := i+1-d
    rw [show (i:ℤ)+1-d = (n:ℤ) by unfold n;omega]
    have e := Nat.ascFactorial_eq_factorial_mul_choose' n d
    rw [show n+d-1=i by unfold n;omega,Nat.ascFactorial_eq_prod_range] at e
    unfold P
    exact_mod_cast e
  rw [Q,e]
  ring

def Orbit (d m : ℕ) (c : ℤ) : Prop :=
  ∃ (a : ℕ → ℕ) (N : ℕ), ∀ n : ℕ, N ≤ n →
    Q d (m:ℤ) c ((n:ℤ)+2) + (a n : ℤ)^2 * Q d (m:ℤ) c n =
      ((a n:ℤ) + a (n+1)) * Q d (m:ℤ) c ((n:ℤ)+1)

theorem window {d m : ℕ} {c : ℤ} (h : Orbit d m c) (p : ℕ) [NeZero p]
    (r : ZMod p) :
    ∃ a : ℕ → ℕ, ∀ i : ℕ,
      Q d (m:ZMod p) c (r+i+2) + (a i : ZMod p)^2 * Q d (m:ZMod p) c (r+i) =
      ((a i:ZMod p) + a (i+1)) * Q d (m:ZMod p) c (r+i+1) := by
  obtain ⟨a,N,H⟩ := h
  let b := r.val + p*N
  have hb : N ≤ b := by
    exact le_trans (Nat.le_mul_of_pos_left N (NeZero.pos p)) (Nat.le_add_left _ _)
  have he : (b : ZMod p) = r := by
    simp [b]
  refine ⟨fun i => a (b+i), fun i => ?_⟩
  have hw := congrArg (Int.cast : ℤ → ZMod p) (H (b+i) (by omega))
  simp only [Qcast, Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_natCast,
    Int.cast_ofNat, Int.cast_one, Nat.cast_add, he, Nat.add_assoc] at hw ⊢
  exact hw

def Step {R : Type*} [CommRing R] (x y z a b : R) := z + a^2*x = (a+b)*y
def V {R : Type*} [CommRing R] (d : ℕ) (m c : R) (i : ℕ) : R := m * (i.choose d : R) + c

theorem low {d m : ℕ} {c : ℤ} (h : Orbit d m c) (p : ℕ) [NeZero p] :
    ∃ a : ℕ → ZMod p, ∀ i : ℕ, let v := V d (m:ZMod p) c; Step (v i) (v (i+1)) (v (i+2)) (a i) (a (i+1)) := by
  let F := d.factorial
  have hf : F ≠ 0 := Nat.factorial_ne_zero d
  letI : NeZero (F*p) := ⟨Nat.mul_ne_zero hf (NeZero.ne p)⟩
  obtain ⟨a,ha⟩ := window h (F*p) (1-d)
  have aux (i : ℕ) : Q d (m:ZMod (F*p)) c (1-d+i) = F * V d (m:ZMod (F*p)) c i := by
    have e := congrArg (Int.cast : ℤ → ZMod (F*p)) (value d i m c)
    simp only [Qcast,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_one] at e
    rw [show (1:ZMod (F*p))-d+i=i+1-d by ring]
    exact e
  refine ⟨fun i => a i, fun i => ?_⟩
  let v := V d (m:ℤ) c
  have he := ha i
  have haux (j : ℕ) : Q d (m:ZMod (F*p)) c (1-d+i+j) = F * V d (m:ZMod (F*p)) c (i+j) := by
    simpa only [Nat.cast_add,add_assoc] using aux (i+j)
  have e1 := haux 1
  have e2 := haux 2
  norm_num only [Nat.cast_one,Nat.cast_ofNat] at e1 e2
  rw [e2,aux i,e1] at he
  have em : (F:ℤ)*(v (i+2)+(a i:ℤ)^2*v i) ≡ (F:ℤ)*(((a i:ℤ)+a (i+1))*v (i+1)) [ZMOD (F:ℤ)*p] := by
    rw [← Nat.cast_mul, ← ZMod.intCast_eq_intCast_iff]
    unfold v V
    push_cast
    unfold V at he
    linear_combination he
  have e := (ZMod.intCast_eq_intCast_iff _ _ _).mpr
    (Int.ModEq.mul_left_cancel' (by exact_mod_cast hf : (F:ℤ) ≠ 0) em)
  unfold v V at e
  push_cast at e
  exact e

theorem unit {d m : ℕ} {c : ℤ} (hd : 2 ≤ d) (h : Orbit d m c)
    (hc : Nat.Coprime c.natAbs m) : c = 1 ∨ c = -1 := by
  suffices c.natAbs = 1 by omega
  by_contra hne
  obtain ⟨p,hp,hdp⟩ := Nat.exists_prime_and_dvd hne
  letI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨a,ha⟩ := low h p
  have H := ha (d-2)
  have hz : (c : ZMod p) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natCast_dvd.mpr hdp
  simp [Step,V,hz,show d-2+2=d by omega,Nat.choose_eq_zero_of_lt (by omega : d-2<d),
    Nat.choose_eq_zero_of_lt (by omega : d-2+1<d)] at H
  have hm := (ZMod.natCast_eq_zero_iff _ _).mp H
  exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hdp hm : p ∣ 1)
section
/- Copyright (c) 2023 Gareth Ma. Apache-2.0. 
Adapted from Mathlib.Data.Nat.Choose.Lucas v4.29.1. -/
open Finset hiding choose

open Nat Polynomial

namespace Choose

variable {n k a b p : ℕ} [Fact p.Prime]

/-- For primes `p`, `choose n k` is congruent to `choose (n % p) (k % p) * choose (n / p) (k / p)`
modulo `p`. Also see `choose_modEq_choose_mod_mul_choose_div_nat` for the version with `MOD`. -/
theorem choose_modEq_choose_mod_mul_choose_div :
    choose n k ≡ choose (n % p) (k % p) * choose (n / p) (k / p) [ZMOD p] := by
  have decompose : ((X : (ZMod p)[X]) + 1) ^ n = (X + 1) ^ (n % p) * (X ^ p + 1) ^ (n / p) := by
    simpa using add_pow_eq_mul_pow_add_pow_div_char (X : (ZMod p)[X]) 1 p _
  simp only [← ZMod.intCast_eq_intCast_iff,
    ← coeff_X_add_one_pow _ n k, ← eq_intCast (Int.castRingHom (ZMod p)), ← coeff_map,
    Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one, map_X, decompose]
  simp only [add_pow, one_pow, mul_one, ← pow_mul, sum_mul_sum]
  conv_lhs =>
    enter [1, 1, 2, k, 2, k']
    rw [← mul_assoc, mul_right_comm _ _ (X ^ (p * k')), ← pow_add, mul_assoc, ← cast_mul]
  have h_iff : ∀ x ∈ range (n % p + 1) ×ˢ range (n / p + 1),
      k = x.1 + p * x.2 ↔ (k % p, k / p) = x := by
    intro ⟨x₁, x₂⟩ hx
    rw [Prod.mk.injEq]
    constructor <;> intro h
    · simp only [mem_product, mem_range] at hx
      have h' : x₁ < p := lt_of_lt_of_le hx.left <| mod_lt _ Fin.pos'
      rw [h, add_mul_mod_self_left, add_mul_div_left _ _ Fin.pos', eq_comm (b := x₂)]
      exact ⟨mod_eq_of_lt h', right_eq_add.mpr (div_eq_of_lt h')⟩
    · rw [← h.left, ← h.right, mod_add_div]
  simp only [finsetSum_coeff, coeff_mul_natCast, coeff_X_pow, ite_mul, zero_mul, ← cast_mul]
  rw [← sum_product', sum_congr rfl (fun a ha ↦ if_congr (h_iff a ha) rfl rfl), sum_ite_eq]
  split_ifs with h
  · simp
  · rw [mem_product, mem_range, mem_range, not_and_or, Nat.lt_succ_iff, not_le, not_lt] at h
    cases h <;> simp [choose_eq_zero_of_lt (by tauto)]

/-- For primes `p`, `choose n k` is congruent to `choose (n % p) (k % p) * choose (n / p) (k / p)`
modulo `p`. Also see `choose_modEq_choose_mod_mul_choose_div` for the version with `ZMOD`. -/
theorem choose_modEq_choose_mod_mul_choose_div_nat :
    choose n k ≡ choose (n % p) (k % p) * choose (n / p) (k / p) [MOD p] := by
  rw [← Int.natCast_modEq_iff]
  exact_mod_cast choose_modEq_choose_mod_mul_choose_div


end Choose
end

def Good (d : ℕ) (t : ℤ) : Prop :=
  ∀ p : ℕ, [NeZero p] → ∃ a : ℕ → ZMod p, ∀ i : ℕ, let v := V d (t:ZMod p) 1; Step (v i) (v (i+1)) (v (i+2)) (a i) (a (i+1))

theorem good {d m : ℕ} {c : ℤ} (h : Orbit d m c) (hc : c = 1 ∨ c = -1) :
    Good d (c*m) := by
  intro p hp
  obtain ⟨a,ha⟩ := low h p
  refine ⟨a,fun i => ?_⟩
  have H := ha i
  rcases hc with rfl|rfl
  · simpa [Step,V] using H
  · simp only [Step,V,Int.cast_neg,Int.cast_one,Int.cast_mul,Int.cast_natCast] at H ⊢
    linear_combination -H

theorem fnz {p : ℕ} [Fact p.Prime] (n : ℕ) (h : n < p) :
    (n.factorial:ZMod p) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ,Nat.cast_mul]
    exact mul_ne_zero (fun e => (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) h)
      ((ZMod.natCast_eq_zero_iff _ _).mp e)) (ih (by omega))

theorem sq_at {d b p : ℕ} {t : ℤ} [Fact p.Prime]
    (hd : d = p+b) (hb : 2 ≤ b) (hbp : 2*b < p) (h : Good d t)
    (ht : (t:ZMod p) ≠ 0) {l : ℕ} (hl : b ≤ l) (hlp : l < p) :
    ∃ s : ZMod p, s^2 * ((l:ZMod p)+1-b) = l := by
  have he := Nat.choose_mul_factorial_mul_factorial hl
  have hx : (l.choose b : ZMod p) ≠ 0 := by
    intro e
    apply fnz l hlp
    rw [← he,Nat.cast_mul,Nat.cast_mul,e,zero_mul,zero_mul]
  let x : ZMod p := -((t:ZMod p)*l.choose b)⁻¹
  let i := l+p*x.val
  have hi : 1 ≤ i := by unfold i;omega
  have hlc : (i:ZMod p) = l := by simp [i]
  have hdc : (d:ZMod p) = b := by simp [hd]
  have hv : (t:ZMod p)*i.choose d = -1 := by
    have hu := (ZMod.natCast_eq_natCast_iff _ _ p).mpr
      (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=i) (k:=d) (p:=p))
    have hh : d = b+p*1 := by omega
    have hp : 0 < p := by omega
    unfold i at hu ⊢
    rw [hh,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ hp,Nat.add_mul_div_left _ _ hp,
      Nat.mod_eq_of_lt hlp,Nat.mod_eq_of_lt (by omega : b<p),
      Nat.div_eq_of_lt hlp,Nat.div_eq_of_lt (by omega : b<p),zero_add,zero_add,
      Nat.choose_one_right,Nat.cast_mul,ZMod.natCast_zmod_val] at hu
    rw [hh,hu,← mul_assoc]
    unfold x
    rw [mul_neg,mul_inv_cancel₀ (mul_ne_zero ht hx)]
  have hid : d ≤ i := by
    by_contra! hbad
    rw [Nat.choose_eq_zero_of_lt hbad,Nat.cast_zero,mul_zero] at hv
    exact neg_ne_zero.mpr one_ne_zero hv.symm
  have left : (i.choose d:ZMod p)*((i:ZMod p)-d) = ((i-1).choose d:ZMod p)*i := by
    have e := Nat.choose_mul_succ_eq (i-1) d
    rw [Nat.sub_add_cancel hi] at e
    have ee := congrArg (Nat.cast : ℕ → ZMod p) e
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hid] at ee
    exact ee.symm
  have right : ((i+1).choose d:ZMod p)*((i:ZMod p)+1-d) = (i.choose d:ZMod p)*(i+1) := by
    have e := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_mul_succ_eq i d)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at e
    exact e.symm
  rw [hlc,hdc] at left right
  obtain ⟨a,ha⟩ := h p
  have e := ha (i-1)
  simp only [Step,V,Nat.sub_add_cancel hi,show i-1+2=i+1 by omega,hv,neg_add_cancel,mul_zero] at e
  have L : ((t:ZMod p)*(i-1).choose d+1)*l = b := by
    linear_combination -(t:ZMod p)*left + ((l:ZMod p)-b)*hv
  have R : ((t:ZMod p)*(i+1).choose d+1)*((l:ZMod p)+1-b) = -(b:ZMod p) := by
    linear_combination (t:ZMod p)*right + ((l:ZMod p)+1)*hv
  refine ⟨a (i-1),?_⟩
  apply mul_left_cancel₀ (show (b:ZMod p) ≠ 0 from fun ez =>
    Nat.not_dvd_of_pos_of_lt (by omega : 0 < b) (by omega : b < p)
      ((ZMod.natCast_eq_zero_iff _ _).mp ez))
  linear_combination (l:ZMod p)*((l:ZMod p)+1-b)*e -
    (a (i-1))^2*((l:ZMod p)+1-b)*L - (l:ZMod p)*R

theorem force {d : ℕ} {t : ℤ} (h : Good d t) (p : ℕ) (hp : p.Prime)
    (h1 : 2*d < 3*p) (h2 : p+2 ≤ d) : p ∣ t.natAbs := by
  letI : Fact p.Prime := ⟨hp⟩
  by_contra hn
  have ht : (t:ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun e => hn (Int.natCast_dvd.mp e)
  let b := d-p
  have hb : 2 ≤ b := by unfold b;omega
  have hbp : 2*b < p := by unfold b;omega
  let S := Ico b p
  have ex : ∀ l ∈ S, ∃ s : ZMod p, s^2*((l:ZMod p)+1-b) = l := by
    intro l hl
    exact sq_at (by unfold b;omega : d = p+b) hb hbp h ht (mem_Ico.mp hl).1 (mem_Ico.mp hl).2
  classical
  let f (l : ℕ) := if hl : l ∈ S then (ex l hl).choose else 0
  have hf (l : ℕ) (hl : l ∈ S) : (f l)^2*((l:ZMod p)+1-b) = l := by
    rw [show f l = _ from dite_eq_left hl]
    exact (ex l hl).choose_spec
  have inj (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) (eq : (f i)^2 = (f j)^2) : i = j := by
    have hi' := hf i hi
    rw [eq] at hi'
    have hmul : ((i:ZMod p)-j)*((b:ZMod p)-1) = 0 := by
      linear_combination ((j:ZMod p)+1-b)*hi' - ((i:ZMod p)+1-b)*hf j hj
    have hne : (b:ZMod p) - 1 ≠ 0 := by
      intro e
      have he := congrArg ZMod.val (sub_eq_zero.mp e)
      rw [ZMod.val_natCast_of_lt (by omega : b < p),ZMod.val_one] at he
      omega
    have he := congrArg ZMod.val (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne))
    rwa [ZMod.val_natCast_of_lt (mem_Ico.mp hi).2,ZMod.val_natCast_of_lt (mem_Ico.mp hj).2] at he
  let g (i : ℕ) := -f i
  have e1 : (S.image f).card = S.card := card_image_iff.mpr
    (fun i hi j hj e => inj i hi j hj (congrArg (· ^ 2) e))
  have e2 : (S.image g).card = S.card := card_image_iff.mpr
    (fun i hi j hj e => inj i hi j hj (congrArg (· ^ 2) (neg_injective e)))
  have dis : Disjoint (S.image f) (S.image g) := by
    rw [disjoint_left]
    intro x hfx hgx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hfx
    obtain ⟨j,hj,hji⟩ := mem_image.mp hgx
    change -f j = f i at hji
    have hx := inj i hi j hj (by rw [← hji,neg_sq])
    subst j
    have hz : (2:ZMod p)*f i = 0 := by rw [two_mul,← neg_eq_iff_add_eq_zero];exact hji
    have h2p : (2:ZMod p) ≠ 0 := by
      exact_mod_cast (show ((2:ℕ):ZMod p) ≠ 0 from fun e =>
        Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p) ((ZMod.natCast_eq_zero_iff _ _).mp e))
    have hz' := (mul_eq_zero.mp hz).resolve_left h2p
    have he := hf i hi
    rw [hz',zero_pow (by decide : 2 ≠ 0),zero_mul] at he
    obtain ⟨hi1,hi2⟩ := mem_Ico.mp hi
    exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < i) hi2 ((ZMod.natCast_eq_zero_iff _ _).mp he.symm)
  have hc := card_le_univ (S.image f ∪ S.image g)
  rw [card_union_of_disjoint dis,e1,e2,ZMod.card] at hc
  unfold S at hc
  rw [Nat.card_Ico] at hc
  omega
end Rates

namespace Rates
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def upto (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && upto f n

theorem upto_spec {f : ℕ → Bool} {n : ℕ} (h : upto f n = true) :
    ∀ i < n, f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [upto,Bool.and_eq_true] at h
    intro i hi
    by_cases he : i = n
    · exact he.symm ▸ h.1
    exact ih h.2 _ (by omega)

def bin (d i : ℕ) := Nat.descFactorial i d / Nat.factorial d
def val (d p t i : ℕ) := (t*bin d i + 1)%p
def cert (d p t j : ℕ) :=
  let x := val d p t j
  let y := val d p t (j+1)
  let z := val d p t (j+2)
  (y == 0) && upto (fun s => (z+s*s*x)%p != 0) p

def extra (d p t j : ℕ) :=
  let x := val d p t j
  let y := val d p t (j+1)
  let z := val d p t (j+2)
  let w := val d p t (j+3)
  (z == 0) && upto (fun s => (w+s*s*y)%p != 0 ||
    upto (fun a => (z+a*a*x)%p != ((a+s)*y)%p) p) p

theorem val_cast (d p r i : ℕ) (t : ℤ) (hr : (r:ZMod p) = t) :
    (val d p r i:ZMod p) = V d (t:ZMod p) 1 i := by
  have he : bin d i = i.choose d := by rw [Nat.choose_eq_fast_choose];rfl
  simp [val,he,V,hr]

theorem no_cert {d p r j : ℕ} {t : ℤ} [NeZero p] (h : Good d t) (hr : (r:ZMod p) = t)
    (e : cert d p r j = true) : False := by
  obtain ⟨a,H⟩ := h p
  have E := H j
  unfold cert at e
  simp only [Bool.and_eq_true,beq_iff_eq] at e
  have hx := upto_spec e.2 (a j).val (ZMod.val_lt _)
  simp only [bne_iff_ne] at hx
  apply hx
  rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff] 
  have ey := val_cast d p r (j+1) t hr
  rw [e.1,Nat.cast_zero] at ey
  simp only [Step,← ey,mul_zero] at E
  simp only [Nat.cast_add,Nat.cast_mul,val_cast d p r _ t hr,ZMod.natCast_zmod_val]
  simpa only [sq] using E

theorem no_extra {d p r j : ℕ} {t : ℤ} [NeZero p] (h : Good d t) (hr : (r:ZMod p) = t)
    (e : extra d p r j = true) : False := by
  obtain ⟨a,H⟩ := h p
  have E := H j
  have F := H (j+1)
  unfold extra at e
  simp only [Bool.and_eq_true,beq_iff_eq] at e
  have hx := upto_spec e.2 (a (j+1)).val (ZMod.val_lt _)
  rw [Bool.or_eq_true] at hx
  have ez := val_cast d p r (j+2) t hr
  rw [e.1,Nat.cast_zero] at ez
  rcases hx with hh|hh
  · simp only [bne_iff_ne] at hh
    apply hh
    rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
    simp only [Step,show j+1+1=j+2 by omega,show j+1+2=j+3 by omega,← ez,mul_zero] at F
    simp only [Nat.cast_add,Nat.cast_mul,val_cast d p r _ t hr,ZMod.natCast_zmod_val]
    simpa only [sq] using F
  · have ee := upto_spec hh (a j).val (ZMod.val_lt _)
    simp only [bne_iff_ne] at ee
    apply ee
    change _ ≡ _ [MOD p]
    rw [← ZMod.natCast_eq_natCast_iff]
    simp only [Nat.cast_add,Nat.cast_mul,val_cast d p r _ t hr,ZMod.natCast_zmod_val]
    simpa only [Step,sq] using E

-- Packed witnesses. Each 12-bit slot is zero (unused), j+1 (one step),
-- or 2049+j (two steps). The checker does not assume primality here.
def digit (w r : ℕ) := (w >>> (12*r)) % 4096
def ok (d p r x : ℕ) := if x < 2049 then cert d p r (x-1) else extra d p r (x-2049)
theorem no_ok {d p r x : ℕ} {t : ℤ} [NeZero p] (h : Good d t) (hr : (r:ZMod p) = t)
    (e : ok d p r x = true) : False := by
  unfold ok at e
  split at e
  · exact no_cert h hr e
  · exact no_extra h hr e

theorem hard {d : ℕ} {t : ℤ} (h : Good d t) (p w : ℕ)
    (hp : p ≠ 0) (e : upto (fun i => ok d p (i+1) (digit w (i+1))) (p-1) = true) :
    p ∣ t.natAbs := by
  letI : NeZero p := ⟨hp⟩
  let r := (t:ZMod p).val
  have hr : (r:ZMod p) = t := ZMod.natCast_zmod_val _
  by_cases he : r=0
  · rw [he,Nat.cast_zero] at hr
    exact Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hr.symm)
  have hl : r < p := ZMod.val_lt _
  have hv := upto_spec e (r-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hv
  exact (no_ok h hr hv).elim

def valid (d : ℕ) (z : ℕ × ℕ) : Bool :=
  (z.1 != 0) && upto (fun r => digit z.2 r == 0 || ok d z.1 r (digit z.2 r)) z.1
def residue (neg : Bool) (m p : ℕ) : ℕ :=
  if neg then (p-m%p)%p else m%p
def hit (L : List (ℕ × ℕ)) (neg : Bool) (m : ℕ) :=
  L.any (fun z => digit z.2 (residue neg m z.1) != 0)

theorem no_hit {d : ℕ} {t : ℤ} (h : Good d t) {L : List (ℕ × ℕ)}
    (vl : L.all (valid d) = true) (neg : Bool) (m : ℕ)
    (ht : t = if neg then -(m:ℤ) else (m:ℤ)) (hh : hit L neg m = true) : False := by
  obtain ⟨⟨p,w⟩,hl,he⟩ := List.any_eq_true.mp hh
  have hv := List.all_eq_true.mp vl (p,w) hl
  simp only [valid,Bool.and_eq_true,bne_iff_ne] at hv
  letI : NeZero p := ⟨hv.1⟩
  let r := residue neg m p
  have hr : (r:ZMod p) = t := by
    rw [ht]
    cases neg
    · simp [r,residue]
    · simp [r,residue,Nat.cast_sub (Nat.mod_lt m (NeZero.pos p)).le]
  have hb : r < p := by unfold r residue;split <;> exact Nat.mod_lt _ (NeZero.pos p)
  have ho := upto_spec hv.2 r hb
  simp only [Bool.or_eq_true,beq_iff_eq] at ho
  exact no_ok h hr (ho.resolve_left (bne_iff_ne.mp he))

def sweep (L : List (ℕ × ℕ)) (u lo n : ℕ) :=
  upto (fun i => hit L false ((lo+i+1)*u) && hit L true ((lo+i+1)*u)) n

theorem exclude {d : ℕ} {t : ℤ} (h : Good d t)
    (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*d^3)
    (u : ℕ) (hu : u ∣ t.natAbs) (L : List (ℕ × ℕ))
    (vl : L.all (valid d) = true) (e : sweep L u 0 (2*d^3/u) = true) : False := by
  have hz : 0 < u := Nat.pos_of_dvd_of_pos hu ht
  let k := t.natAbs / u
  have hk : k*u = t.natAbs := Nat.div_mul_cancel hu
  have hk1 : k ≤ 2*d^3/u := (Nat.le_div_iff_mul_le hz).mpr (by rw [hk]; exact hb)
  have hk0 : 0 < k := by
    apply Nat.pos_of_ne_zero; intro he;rw [he,zero_mul] at hk;exact ht.ne hk
  have hh := upto_spec e (k-1) (by omega)
  rw [zero_add,Nat.sub_add_cancel hk0,hk,Bool.and_eq_true] at hh
  by_cases hs : t < 0
  · exact no_hit h vl true t.natAbs (by simp [abs_of_neg hs]) hh.2
  · exact no_hit h vl false t.natAbs (by simp [abs_of_nonneg (le_of_not_gt hs)]) hh.1

theorem combine {a b m : ℕ} (ha : a ∣ m) (hb : b ∣ m) (hc : Nat.Coprime a b) :
    a*b ∣ m := hc.mul_dvd_of_dvd_of_dvd ha hb

private theorem d4 {t : ℤ} (h : Good 4 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*4^3) : False := by
  have hd : 2 ∣ t.natAbs := (hard h 2 8413184 (by decide) (by decide +kernel))
  exact exclude h ht hb 2 hd
    [(7, 1407374883553280),
     (9, 39691454879421316992585433088),
     (11, 633825300122185151280750526464),
     (13, 45917234375737605010486334003182068579788914688),
     (17, 81603092175097300592911887474245161723404235723865417842688),
     (19, 1263747587928162959983278330425931244258830105207524655675113209856),
     (23, 137529608675284657830434294160328034424274251368456504481609623448224018726912),
     (29, 7482888383134222941202866343507369066830824107671552),
     (31, 9946464728195732843107644962936455114397644663168413307484958295592780408728722100715520),
     (37, 3499601159652819078996003563388194184565071089429139898281232970255924798719001477157621083236886118400),
     (41, 58305953137686682876248817524516311022306968596895425618013004642656452608),
     (43, 300373176926377980336799927430093266116005323456404295773802726099999648937902586072703321505792),
     (71, 1811317006460931749870978406831780193183093434958441548915091283433242327461983186419471849722216448),
     (97, 760134492889199928267563826254264688248345694892410587095696703662609997879781235992317975138796800219573783466049876118309815249485841335633083009112386966723439660596604896329921593128224184571518368291379033552147476638180800245768216362006579317800563626642133648672382630019369300656128)] (by decide +kernel) (by decide +kernel)

private theorem d5 {t : ℤ} (h : Good 5 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*5^3) : False := by
  have hd : 30 ∣ t.natAbs := (combine (combine (hard h 2 8404992 (by decide) (by decide +kernel)) (hard h 3 83918848 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 5 2534580695433216 (by decide) (by decide +kernel)) (by decide +kernel))
  exact exclude h ht hb 30 hd
    [(7, 23611832414348226093056),
     (11, 10633823966279326983230456482242785280),
     (13, 554597137611379578200876122112),
     (17, 2244866514940266882360859903052211296342145341849600),
     (19, 11193950012150754128354124634470503713603584),
     (29, 123029094814648457637544171571730902094099358708510749892151912409904403447808)] (by decide +kernel) (by decide +kernel)

private theorem d6 {t : ℤ} (h : Good 6 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*6^3) : False := by
  have hd : 2 ∣ t.natAbs := (hard h 2 28672 (by decide) (by decide +kernel))
  exact exclude h ht hb 2 hd
    [(3, 134217728),
     (7, 28334198897217871282176),
     (11, 13294876106278426142852335850968055808),
     (13, 267608942382367477698475842936609034523901952),
     (17, 100433627766187226732550608730669785693411776837809223008256),
     (19, 1474372083359800613770852452905600502631595083318105923584708837376),
     (23, 411376139330303428759733849253220264114888328016756640336314368),
     (29, 2550405062092853970394419304528684892705104036551818481295552463289267717035289214976),
     (31, 70456277483215197122135683063021287543543617557471138272926501693629767713770348327994951501394532882253348864),
     (37, 399264457112675622058181489730912738584026613596018066744605371888661245726705815183009966999668903658567892577879750332746257399808),
     (41, 124869942012639689255263889192829908464505078277721772652113566489837078975750481460400707173198904767212187850117195800630007249178776300597280768),
     (43, 4651767835491884099515672370483229019864364475029228001712495561033386051317481662069664161657626091240348620374831282051264483651689238528),
     (47, 73107501700451173055290217745960214836702930698385998476289622202591290486816472604332309212796199255387322454176076538933551104),
     (53, 5319393762672285005659098481499026239432361038049909501984393777063906817651842923278933866485041332224),
     (59, 174817918817695564957369444868417313121921495989238384558112732461083066032402941900843562468334843642910865677150355147281908221217986723671179264),
     (61, 10726246343954077679659219998564676901983492656473914702178849154977411224058837581441499438533522742152025486549188840683003106249557255957146922503402160128),
     (67, 421445793506363858655918955989748722922338435457124119425912896253422438786455094702076109727829215870803464066133342918004071989248),
     (71, 2118899139633542801735861532520195697685882886177799547787465274959641967974395425622778390241083392),
     (73, 1087770609288739018116276647019455748771006705104961378712461595034426490595025393129804804639189577049885346787832834079429794483512744426310696916513970896780966442670885312576979206144),
     (79, 2442924384176457711161300486208904055914943834768857693412794191063234749832827057907684507802864769730010935399022592),
     (83, 5412138851817993176987319358709359314891335948793948284812018502754548671233574396134478077611664130899990884587880480878279061427708558648879146866007070564299922189635285854171335649246693547470605853938183087419811730624310864691850679492648145608382183636992),
     (89, 1136540928072503445371901293125180388249157773568272903006152407742986324985439656982543539643660672646630600816228749704938855284864681303729911359763924365108471262922323445585058994432131639129426362368),
     (97, 29342070948177411925989875841359350870247414622351783499024862605154834696528667915321344),
     (103, 21798881246731038900497687566626399159889165499102615623135230315192376149032961531885392538090469564307169245224238462980723760147382873300878120079084252061129145286199446661987202417894734977158324496288521719005943266898904302702044740192831981990213226208726057703056514270968817189705452721810550760314724760137763848801880078543585306223593914368)] (by decide +kernel) (by decide +kernel)

private theorem d7 {t : ℤ} (h : Good 7 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*7^3) : False := by
  have hd : 70 ∣ t.natAbs := (combine (combine (force h 5 (by decide +kernel) (by decide) (by decide)) (hard h 2 8413184 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 7 61429975150310908428288 (by decide) (by decide +kernel)) (by decide +kernel))
  exact exclude h ht hb 70 hd
    [(9, 162734645804298949417139282407424),
     (11, 9304595970494411110905080499102851072),
     (13, 667210146321725350266168778304782336),
     (17, 62771017353866807638357894232076664161023554444640345194496),
     (23, 207499423913270622199039205135568730873059812520827890758707990542180328314765312),
     (31, 617064208995452265808113443459006439368568450910938275562651648),
     (37, 14907741003935464825470335819463565115177672429593827304294327456014998694577528097330548525343623281115136)] (by decide +kernel) (by decide +kernel)

private theorem d8 {t : ℤ} (h : Good 8 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*8^3) : False := by
  have hd : 10 ∣ t.natAbs := (combine (hard h 2 8445952 (by decide) (by decide +kernel)) (hard h 5 6756636710498304 (by decide) (by decide +kernel)) (by decide +kernel))
  exact exclude h ht hb 10 hd
    [(3, 134217728),
     (7, 34712059904),
     (11, 13292279957849201230336416429610369024),
     (13, 267608957003875431332503221213658001155555328),
     (17, 163131038073440750947975332626432),
     (19, 1895621250034029360562524498306067781740111717209887661752580046848),
     (23, 130266100391981208360682818479983948442072010364426558924626687456705167572992),
     (29, 3919553298811157368475523990994777486712879789642392523265017619650022593713325134530186827448635621376),
     (31, 35336941295567686591665950015371439902616262850199332274527167628074655744),
     (37, 399264435957432105213802455535930355113578823052844179757717979133493984711190575958348866240917448271180567929984566684424230404096),
     (41, 73107501700451173055290217747190543369393374905845559927065593549651304184440156771798768496397964227577787658351625724489629696),
     (43, 86645927941275464361825447453992757315771553400698833520133601662780782111356200377248397672825784379755346575649181286742884352),
     (47, 530713465990529252658968639626572788629852226883733576539432502476175417678678715544946919089439040233320919977709293867205755849814487084859772246766474458037349253120),
     (53, 3620100587712923452290968681280748731909910314589311468355072188274571360700244508335990389839222912440419393857069777576091499222562784534482074956025555973795835395934496848001686814326784),
     (61, 2016371761909339117780900490624057196184953069104680214830007277784175421136924679221676210068127744),
     (67, 1719097470976837430036211789795324275826383078555112353612924703340231507109156756317108604191972150963378546254379404044004596243814469744746156145351476713779917472387552667652997021035497073605265849964922889581361306093297472498380570624),
     (71, 2680059592704),
     (73, 23508360813898232994010914176846391143164791138974881518310285603715959479906969282717690169378788287184896),
     (79, 31026644564998203209132898853926292937975400754080957603916548775615950258286260413036992640446646413282309739175318323307705965289021781092756280395524628905340218875037012821954863624516037034125937452734156700180404223292087074030776722982436864)] (by decide +kernel) (by decide +kernel)

private theorem d9 {t : ℤ} (h : Good 9 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*9^3) : False := by
  have hd : 42 ∣ t.natAbs := (combine (combine (force h 7 (by decide +kernel) (by decide) (by decide)) (hard h 2 8421376 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 3 34636664832 (by decide) (by decide +kernel)) (by decide +kernel))
  exact exclude h ht hb 42 hd
    [(13, 3245185536584267270927784949579776),
     (17, 81602322560027184441043240461046786445116239718501106892800),
     (19, 216574959215466227738868369653745282579615402744287520788310254419968),
     (23, 414998847826543350643974552432225287315795848650405008237727414519698651466502144),
     (29, 717691644069425787684727293272969510892173850133992997389795512353410431006016900131794579600965632),
     (31, 42415113533348084165917006824177144332676558131996602489633850960577036288),
     (41, 1093625388872973654534570235048604631998726784778169256377554649894037817197624543331134474138157056),
     (43, 6698545683108313108628458587050098754768492072350535234359231873359045174466310184239262443787779984131630940263633373172005180803104374784),
     (59, 1449201571131471879260756959099495254112097748639913124496463219294319678358585159201072662468220966735923856011813316441511905456823163907720385838586041004640912562716672)] (by decide +kernel) (by decide +kernel)

private theorem d10 {t : ℤ} (h : Good 10 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*10^3) : False := by
  have hd : 14 ∣ t.natAbs := (combine (force h 7 (by decide +kernel) (by decide) (by decide)) (hard h 2 45056 (by decide) (by decide +kernel)) (by decide +kernel))
  exact exclude h ht hb 14 hd
    [(5, 6756705111113728),
     (9, 163012350574549283413644456165376),
     (11, 13292279957849158729038070602803445760),
     (17, 100433627766186892221373298955024645358268133630701710868480),
     (19, 1895621337913453655976434304675494727240847649853495247219682443264),
     (23, 652141046584564813036927926899231807568358849276225283244736902476140847841673216),
     (29, 3920373517832950997947163679329946594724887058697221640738640590664046970866715564202460443255169351680),
     (31, 800354920808329542767722648390901007237346757273653319402066791087373066149298176),
     (37, 923021741596682335409958110332057432335641358537909033888247960411457254548763128305821019013120000),
     (41, 6140333542849287011360687529037862306219562540490737976834174567544628755249690615265429074201997850304088829085191344376977357782546272256),
     (43, 84547532979857996281428668585126604263725510658375468847905128080333822203730481331432133747135360756204175360),
     (47, 116430465671088905236202939373195897702897260001132922590184308739104194018574346279396010189875655479344354107144749249802010624),
     (53, 25363485056899118749929233708612947918524670001910498758918013100844159057645646146174976),
     (73, 74520868431992884592357951504516030733227483403310144550615717278466160709630790275236192840129829789352386264091892367992955816661399555515942249479165274405171131276653661008838597330166829090104159591169478807146256371349081554944),
     (79, 10490390129728066145477171636398717149878840351148706381997981972736829346819035081975555657807303487292500195453574316032),
     (83, 281298265418201352235165138578976603576013768563340729997760739207026143258635006826561660099134237979523029571118132471649000273749605348298738686548504397320255203557174986209662049872062089631902516347205930169925632),
     (89, 205784078860529227859335427729369493614423064188048886438434031373741425188698776709998100453041609311915753938541671346681675776),
     (101, 4141884982722775851408319159577912986255818959483074343579829069874160850558742190577603317508269629926607423792236902960458516273484158982235204801933483825663772264508900780766003139612710008512199031216038532914030991721170344789158958066860659544243595766172868311448384546422572663663406609834542124121456640)] (by decide +kernel) (by decide +kernel)

private theorem d11 {t : ℤ} (h : Good 11 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*11^3) : False := by
  have hd : 42 ∣ t.natAbs := (combine (combine (hard h 2 8429568 (by decide) (by decide +kernel)) (hard h 3 193015808 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 7 122827648795724904271872 (by decide) (by decide +kernel)) (by decide +kernel))
  exact exclude h ht hb 42 hd
    [(11, 27913792190635750102042531337968025600),
     (13, 245308197183836854556892900999131976565833728),
     (17, 69048119089253800612646401503945317929047638060431101198336),
     (19, 1370157784997721485815954596784646091102469750784),
     (23, 326070523292282406801285059239198192279564752890157259501928379807012570030759936),
     (29, 36779894168251521822320907652160873242885227202455126016),
     (31, 35228138741607498418342208951840171202724475549820221631594373260890988679942280632430223497393510710111109120),
     (37, 13372133546906717338154839483161736818342764831295509492743117243154432),
     (41, 854394814368364032958008682467820845841081808952388862876891132952451616558815799788014721780842496),
     (43, 69259223195372526933127155406852399178336472645084358511366989337055776802386561842144083968),
     (61, 1230328624357063142511406384833717996433175052193509710456627244731918782996807446163377940328349696),
     (73, 22379545638440398896992201166606937804520526785880647284820878960192177365564001898987520)] (by decide +kernel) (by decide +kernel)

private theorem d12 {t : ℤ} (h : Good 12 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*12^3) : False := by
  have hd : 42 ∣ t.natAbs := (combine (combine (hard h 2 8445952 (by decide) (by decide +kernel)) (hard h 3 243335168 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 7 226711648849212133797888 (by decide) (by decide +kernel)) (by decide +kernel))
  exact exclude h ht hb 42 hd
    [(5, 6756705111113728),
     (11, 2386547514571455725568),
     (13, 45917234363774553048422043923382976340813676544),
     (17, 100433627766186892221372630771322662657637687111424552206336),
     (19, 1895634205972011198671621055375437282363594552471521376344832274432),
     (23, 503927172360800082483380954349838254527407935509256946431616711347348595386957824),
     (29, 3919553298811157368475524157493610636103926918442676670867503574019116606332917266013792559717228216320),
     (31, 70456281262784249261729023219363959280532705212780106360403137529980542137383533512440617913478971353328517120),
     (37, 250310980771981650512294955842996238885385988671670326126932763546552222937341405845572292706304),
     (41, 124892044236262531973698963978140539635657155711275631289220115247689434009574825922516059651719377283622151803261359756645830160509505141624274944),
     (43, 96774205059795759172829514123588155478206542423536852141336850146684728041068242767366399050599067476228572598797642676250535472115618478513192960),
     (47, 24081735467895750871913619400671912878363932386266951799244682813562690198929090484735194807656319708823552),
     (53, 3620100587712923452290968681280748731909910314589311468355072188274571360700244508335990389839222912422018434109907671816342356041130413450761999338158495144487056321208706334611410610290688),
     (59, 151630373897232062633194525695324890031680152559614968954635602064862102770620151259998600333820133177201081849451757834397024256),
     (67, 543443260047679712477369180092044405873541666773660048733413997800465776329902622115834983596411357307088677348435100078478935093248),
     (71, 1172111912029661884115598947587721097154352048844593231319654693474147170710130637572126754059452954495559315701841715593176651153875667422493974017508900404263126948859455621620015758464725199037815839806922511981731989513996397395761430528),
     (79, 1449548437904490504199821687722143497888727040),
     (83, 8377759597723456618340179473176454468160073716881822376577180695738361219608479793152),
     (109, 265568996408383549344794103276234313664796558863515961599722069100201779930426121369581251132614642834444664743123250507673289668826353619704759989383293675971915635417696609515864064)] (by decide +kernel) (by decide +kernel)

private theorem d13 {t : ℤ} (h : Good 13 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*13^3) : False := by
  have hd : 770 ∣ t.natAbs := (combine (combine (combine (force h 11 (by decide +kernel) (by decide) (by decide)) (hard h 2 8437760 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 5 6475161733791744 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 7 61429975150310908428288 (by decide) (by decide +kernel)) (by decide +kernel))
  exact exclude h ht hb 770 hd
    [(9, 166181322332651270309121049579520),
     (13, 14355223812243456),
     (29, 8627182933488204734293444827846281815563886215212983193953155279749120)] (by decide +kernel) (by decide +kernel)

private theorem d14 {t : ℤ} (h : Good 14 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*14^3) : False := by
  have hd : 66 ∣ t.natAbs := (combine (combine (force h 11 (by decide +kernel) (by decide) (by decide)) (hard h 2 61440 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 3 243335168 (by decide) (by decide +kernel)) (by decide +kernel))
  exact exclude h ht hb 66 hd
    [(7, 226673591177743658262528),
     (13, 9794188085615955074351104),
     (17, 100433627766186892221372630771322662657637687111424552206336),
     (19, 1895621250034029360562524498306067781740111717209884003677109223424),
     (23, 652141046584564812625551787568930297029616553636887657037738562295415458351808512),
     (29, 3920373517832950997947163679374117771344346666936804078257213553559726604362374807481744271435689455616),
     (31, 169481746855440380623599545128720004785877656252787852406784),
     (37, 399264435953397339779357420630285302543370778035484771141775819879434705750896502878302455616329575664124778726237212801958714277888),
     (41, 124869942012639689255263889191726652321558301297967348068205724031311847996307284619562180578892086318168985566959322648139044851004433901436272640),
     (43, 434840842567715821878068204526809307392945229684374491487775409534056530987160432289037918539872118731037601832486952699708514472545403882483283394560),
     (47, 1182060185891834376368371203004308415338103171904081241175815688616335829562400961318587363410593129465229287222149120),
     (53, 97509721732374409837001219426681925000928661165329265531801405195746500642103341377290359675120642806728789320963095490027585536),
     (59, 705439196734657310920490500350579730024164657013834835736429437093723074441613878844408707832346816598408484565849856138741380910490017096806537543928174258742177473126065333158416944957192803101645471744),
     (71, 241141779387515326118644864011968627635415765540982731534200498691994494323991749849100580775168549943235760874321532694971295111625069604669011220714621454497349632),
     (73, 46934973784107650525585986870326743827816732490463966569210064464482811177778105553588433941219785224178976053780438010822656),
     (83, 109999942724196528447318279288153681092459428775512029891708671141511872375654036939426758656),
     (109, 1905749303222241042832990782598404334463243819689948389645833560254566905457768609255170796215635531892533254508230165000863690108945946943629133289613767229539330354502420717609835818419479409876640518899113124611516176235513027136284637704670091606152163492183440093116165146184372974487223785136276636080395792639735202824712848295056083623451791541089389691292978645731635101696)] (by decide +kernel) (by decide +kernel)

private theorem d15 {t : ℤ} (h : Good 15 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*15^3) : False := by
  have hd : 858 ∣ t.natAbs := (combine (combine (combine (force h 11 (by decide +kernel) (by decide) (by decide)) (force h 13 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (hard h 2 8445952 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 3 293703680 (by decide) (by decide +kernel)) (by decide +kernel))
  exact exclude h ht hb 858 hd
    [(5, 5348024557600768),
     (7, 9869745949197593443565568),
     (19, 1579684375028357800468770415255056484783426431008236668814664736768),
     (23, 108890357414700308308279874378165827665920),
     (37, 37576681324381331646231689548629392438010920782533117931316655544515344401833735096096182433140491586346418176),
     (43, 1267650600228229401496703205376)] (by decide +kernel) (by decide +kernel)

private theorem d16 {t : ℤ} (h : Good 16 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*16^3) : False := by
  have hd : 286 ∣ t.natAbs := (combine (combine (force h 11 (by decide +kernel) (by decide) (by decide)) (force h 13 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (hard h 2 8511488 (by decide) (by decide +kernel)) (by decide +kernel))
  exact exclude h ht hb 286 hd
    [(7, 151160691393257881657344),
     (9, 163488145091538944984386950463488),
     (23, 5910974510923776),
     (31, 1901475900342344102245054808064),
     (37, 580284393415022003858964480),
     (71, 11871859270709017634904121008943065121686304756858168315875026692459066805113529624175187250939666159500688228448774688288865521646724058078442215444890872059997125063137558528),
     (79, 956301312)] (by decide +kernel) (by decide +kernel)

private theorem d17 {t : ℤ} (h : Good 17 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*17^3) : False := by
  have hd : 546 ∣ t.natAbs := (combine (combine (combine (force h 13 (by decide +kernel) (by decide) (by decide)) (hard h 2 8454144 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 3 293703680 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 7 212554344869430772826112 (by decide) (by decide +kernel)) (by decide +kernel))
  exact exclude h ht hb 546 hd
    [(5, 5348024557600768),
     (11, 39901507563378062020168383722816536576),
     (17, 207144357267760465571363748305099024564115308834168661606400)] (by decide +kernel) (by decide +kernel)

private theorem d18 {t : ℤ} (h : Good 18 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*18^3) : False := by
  have hd : 286 ∣ t.natAbs := (combine (combine (force h 13 (by decide +kernel) (by decide) (by decide)) (hard h 2 77824 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 11 23949800672169553278063352143428014080 (by decide) (by decide +kernel)) (by decide +kernel))
  exact exclude h ht hb 286 hd
    [(3, 34779168768),
     (5, 6755399441149952),
     (7, 188894672546377456680960),
     (17, 12962215083573495777320905159088784183606062343687989773729792),
     (23, 8627182933488204734293444827846281815563886215212983193953155279749120),
     (37, 4059537595508250903617014414196911445839870893742238495676476723665811183180415828421654912370657460224),
     (41, 5459377809058397763233765558885582927921510899509458241319526467318068876365323375955465549378830204928),
     (43, 53005411943351529887498925022287555474824516906268568743648186038778732544),
     (47, 5039425669900059473754245131278999625773702368777961453524975477168543068304740172042411770321836179456),
     (53, 2954937499648),
     (71, 4907658622599572745722770917970845738698542125224508406051645749458331407033777204639774099841463957986796414196766864968174158017431852699147430054515490913926035978522314715028825618431095122200518251876012539058524390555582675510296613748736),
     (79, 3452483940404132730109288087468021538179796463264760786337078446108036618538640135799407490890376936413621977629764345184293687062953984),
     (83, 8069530869021589342674747412509412107280330602591323477595810489189523818802628733217641729000430723237197412414835916800),
     (101, 43003099049813840842702891786914130139935593546905271070079790738504803926659090151312847870814856622899200)] (by decide +kernel) (by decide +kernel)

private theorem d19 {t : ℤ} (h : Good 19 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*19^3) : False := by
  have hd : 4862 ∣ t.natAbs := (combine (combine (combine (force h 13 (by decide +kernel) (by decide) (by decide)) (force h 17 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (hard h 2 8462336 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 11 85102074309285522607899789651188428800 (by decide) (by decide +kernel)) (by decide +kernel))
  exact exclude h ht hb 4862 hd
    [(7, 221951224694873325240320),
     (61, 5363123171977038839829609999282338450991746328236957351089424577488705612029418790720749724953625121178100824962167915259704898345113779608225467335226425344)] (by decide +kernel) (by decide +kernel)

private theorem d20 {t : ℤ} (h : Good 20 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*20^3) : False := by
  have hd : 442 ∣ t.natAbs := (combine (combine (force h 17 (by decide +kernel) (by decide) (by decide)) (hard h 2 8478720 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 13 446548551809092772116316983543937233863151616 (by decide) (by decide +kernel)) (by decide +kernel))
  exact exclude h ht hb 442 hd
    [(3, 335544320),
     (5, 6755399441055744),
     (7, 226673591177743658262528),
     (19, 794682746288854476355744405680482594239795384647942144),
     (23, 652141046584564812625551787568930297029616553636887656670225113132566746132119552),
     (29, 106496),
     (31, 4059537345197270134913617889161223061272074431502490436965291786397358210607179217793849877677175996416),
     (37, 9570149208162304),
     (41, 97476668933934897407053623661280286514122392173884606231427434785082881506188514407309060234955151421826611352788618919981088768),
     (53, 5319393762672285000073925416350055160538908055932292645388566851303733694586817495474943816233859940352),
     (59, 4253955120621476026934879788820830011177400721490996544585328482555685680830415402149177158029685518051498564848380771990261494426050328698009229567257844442558655026546565710607593695318223851716923025784832),
     (61, 215282957987871493811184832092845490433105888884749968999515331814193766097895274465477081441796581480243033728180720624102881271278523584254144900504730540751185641851693639911858788850064601573752832),
     (67, 169159158674824183993676247888992917893500611648152065404625105508060934177433717058320763188559041268663718737800187078062821569704001425235840467650292171937939456),
     (71, 577177825142497254086118751466947467847847743219708691425023829163755690012166171065638665843040756457128339701760),
     (73, 332115590114835940340253616853405774381056),
     (97, 5872543439313318669315109797043749773677038119370316708818758166808290988424827998891538938063165292062321072659856868468268064802083470462432027221460220065862189405262139717098539186913531622362757069965615480520459306695184035064548620687004802193110384829107977331675981049937502591818852388022713014796404438384208116153409099367304036526063616),
     (127, 2312272922630265630239385389461573893334493401397520733702172139890903212901411715930002373757792402970731222350258490779013533165759179204140164490554190949703441534910933906535120023155026438228832944128)] (by decide +kernel) (by decide +kernel)

private theorem d21 {t : ℤ} (h : Good 21 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*21^3) : False := by
  have hd : 1938 ∣ t.natAbs := (combine (combine (combine (force h 17 (by decide +kernel) (by decide) (by decide)) (force h 19 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (hard h 2 8470528 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 3 394366976 (by decide) (by decide +kernel)) (by decide +kernel))
  exact exclude h ht hb 1938 hd
    [(7, 127543094368637741629440),
     (11, 4278321290545114356968715190272)] (by decide +kernel) (by decide +kernel)

private theorem d22 {t : ℤ} (h : Good 22 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*22^3) : False := by
  have hd : 8398 ∣ t.natAbs := (combine (combine (combine (force h 17 (by decide +kernel) (by decide) (by decide)) (force h 19 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (hard h 2 94208 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 13 1382842271421116894033753351388963091125628928 (by decide) (by decide +kernel)) (by decide +kernel))
  exact exclude h ht hb 8398 hd
    [(5, 6755399441055744),
     (7, 2393465043563814322176),
     (9, 164239980892069971831416609046528),
     (11, 42535295865117307932921825928971026432)] (by decide +kernel) (by decide +kernel)

private theorem d23 {t : ℤ} (h : Good 23 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*23^3) : False := by
  have hd : 13566 ∣ t.natAbs := (combine (combine (combine (combine (force h 17 (by decide +kernel) (by decide) (by decide)) (force h 19 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (hard h 2 8478720 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 3 394366976 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 7 217283054814143749132288 (by decide) (by decide +kernel)) (by decide +kernel))
  exact exclude h ht hb 13566 hd
    [(5, 6473924464443392)] (by decide +kernel) (by decide +kernel)

private theorem d24 {t : ℤ} (h : Good 24 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*24^3) : False := by
  have hd : 49742 ∣ t.natAbs := (combine (combine (combine (combine (force h 17 (by decide +kernel) (by decide) (by decide)) (force h 19 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (hard h 2 8511488 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 7 226721446570251839000576 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 11 159539171505217587106869996193117990912 (by decide) (by decide +kernel)) (by decide +kernel))
  have := Nat.le_of_dvd ht hd
  norm_num at hb
  omega

private theorem d25 {t : ℤ} (h : Good 25 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*25^3) : False := by
  have hd : 74290 ∣ t.natAbs := (combine (combine (combine (combine (force h 17 (by decide +kernel) (by decide) (by decide)) (force h 19 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (force h 23 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (hard h 2 8486912 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 5 590119058775977984 (by decide) (by decide +kernel)) (by decide +kernel))
  have := Nat.le_of_dvd ht hd
  norm_num at hb
  omega

private theorem d26 {t : ℤ} (h : Good 26 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*26^3) : False := by
  have hd : 14858 ∣ t.natAbs := (combine (combine (combine (force h 19 (by decide +kernel) (by decide) (by decide)) (force h 23 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (hard h 2 110592 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 17 627881856073161481116577279683951590857161066434572446986240 (by decide) (by decide +kernel)) (by decide +kernel))
  exact exclude h ht hb 14858 hd
    [(3, 436207616),
     (7, 192512),
     (11, 5841155522560)] (by decide +kernel) (by decide +kernel)

private theorem d27 {t : ℤ} (h : Good 27 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*27^3) : False := by
  have hd : 13110 ∣ t.natAbs := (combine (combine (combine (combine (force h 19 (by decide +kernel) (by decide) (by decide)) (force h 23 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (hard h 2 8495104 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 3 35240865792 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 5 8308769717374976 (by decide) (by decide +kernel)) (by decide +kernel))
  exact exclude h ht hb 13110 hd
    [(7, 127543094368637741629440),
     (17, 37972632186161640250508931604938752)] (by decide +kernel) (by decide +kernel)

private theorem d28 {t : ℤ} (h : Good 28 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*28^3) : False := by
  have hd : 74290 ∣ t.natAbs := (combine (combine (combine (combine (force h 19 (by decide +kernel) (by decide) (by decide)) (force h 23 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (hard h 2 8511488 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 5 8025714200793088 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 17 841307911818024294552947279314546610540947532271249818923008 (by decide) (by decide +kernel)) (by decide +kernel))
  have := Nat.le_of_dvd ht hd
  norm_num at hb
  omega

private theorem d29 {t : ℤ} (h : Good 29 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*29^3) : False := by
  have hd : 1794 ∣ t.natAbs := (combine (combine (combine (force h 23 (by decide +kernel) (by decide) (by decide)) (hard h 2 8503296 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 3 495153152 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 13 2698983783681049779918902243653857457102913536 (by decide) (by decide +kernel)) (by decide +kernel))
  exact exclude h ht hb 1794 hd
    [(7, 586312376488296448),
     (11, 155550510555138911807483668899647946752),
     (17, 44149044471457299852070281566848181844462069088256000),
     (19, 35169575400730996697189001833429029219313463771267072),
     (43, 56539106072908298546665520023773392506479484700019806659891398441363832832)] (by decide +kernel) (by decide +kernel)

private theorem d30 {t : ℤ} (h : Good 30 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*30^3) : False := by
  have hd : 690 ∣ t.natAbs := (combine (combine (combine (force h 23 (by decide +kernel) (by decide) (by decide)) (hard h 2 126976 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 3 545398784 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 5 585893153966587904 (by decide) (by decide +kernel)) (by decide +kernel))
  exact exclude h ht hb 690 hd
    [(7, 188895245911318121865216),
     (11, 159539168335897710341941877799467225088),
     (13, 1071127270511480858743431772244486150366478336)] (by decide +kernel) (by decide +kernel)

private theorem d31 {t : ℤ} (h : Good 31 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*31^3) : False := by
  have hd : 121394 ∣ t.natAbs := (combine (combine (combine (combine (force h 23 (by decide +kernel) (by decide) (by decide)) (force h 29 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (hard h 2 8511488 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 7 214903426236113179836416 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 13 2788366453497807827184922566256070974018936832 (by decide) (by decide +kernel)) (by decide +kernel))
  have := Nat.le_of_dvd ht hd
  norm_num at hb
  omega

private theorem d32 {t : ℤ} (h : Good 32 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*32^3) : False := by
  have hd : 20010 ∣ t.natAbs := (combine (combine (combine (combine (force h 23 (by decide +kernel) (by decide) (by decide)) (force h 29 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (hard h 2 8642560 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 3 545398784 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 5 9713739167358976 (by decide) (by decide +kernel)) (by decide +kernel))
  exact exclude h ht hb 20010 hd
    [(7, 46130089508179279872),
     (11, 159539168333788781651771253632998047744),
     (13, 547794512012878844788736)] (by decide +kernel) (by decide +kernel)

private theorem d33 {t : ℤ} (h : Good 33 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*33^3) : False := by
  have hd : 124062 ∣ t.natAbs := (combine (combine (combine (combine (force h 23 (by decide +kernel) (by decide) (by decide)) (force h 29 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (force h 31 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (hard h 2 8519680 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 3 595841024 (by decide) (by decide +kernel)) (by decide +kernel))
  have := Nat.le_of_dvd ht hd
  norm_num at hb
  omega

private theorem d34 {t : ℤ} (h : Good 34 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*34^3) : False := by
  have hd : 41354 ∣ t.natAbs := (combine (combine (combine (force h 23 (by decide +kernel) (by decide) (by decide)) (force h 29 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (force h 31 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (hard h 2 143360 (by decide) (by decide +kernel)) (by decide +kernel))
  exact exclude h ht hb 41354 hd
    [(9, 164873806192184086532164969177088)] (by decide +kernel) (by decide +kernel)

private theorem d35 {t : ℤ} (h : Good 35 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*35^3) : False := by
  have hd : 296670 ∣ t.natAbs := (combine (combine (combine (combine (combine (force h 29 (by decide +kernel) (by decide) (by decide)) (force h 31 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (hard h 2 8527872 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 3 595841024 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 5 587300529269755904 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 11 130298425484379778563965334050688172032 (by decide) (by decide +kernel)) (by decide +kernel))
  have := Nat.le_of_dvd ht hd
  norm_num at hb
  omega

private theorem d36 {t : ℤ} (h : Good 36 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*36^3) : False := by
  have hd : 5394 ∣ t.natAbs := (combine (combine (combine (force h 29 (by decide +kernel) (by decide) (by decide)) (force h 31 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (hard h 2 8544256 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 3 35089760256 (by decide) (by decide +kernel)) (by decide +kernel))
  exact exclude h ht hb 5394 hd
    [(11, 33434841229047991028202773422276608),
     (17, 151717067680109134085586136473470315450735182158495744000)] (by decide +kernel) (by decide +kernel)

private theorem d37 {t : ℤ} (h : Good 37 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*37^3) : False := by
  have hd : 1681130 ∣ t.natAbs := (combine (combine (combine (combine (combine (force h 29 (by decide +kernel) (by decide) (by decide)) (force h 31 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (hard h 2 8536064 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 5 11121114470526976 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 11 99730724999708535449133496877571203072 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 17 935375570320838639700350944519811604647153777156916033150976 (by decide) (by decide +kernel)) (by decide +kernel))
  have := Nat.le_of_dvd ht hd
  norm_num at hb
  omega

private theorem d38 {t : ℤ} (h : Good 38 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*38^3) : False := by
  have hd : 458490 ∣ t.natAbs := (combine (combine (combine (combine (combine (force h 29 (by decide +kernel) (by decide) (by decide)) (force h 31 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (hard h 2 159744 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 3 646111232 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 5 10839707902701568 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 17 295249088723795042338996760905124249434606104380661599453184 (by decide) (by decide +kernel)) (by decide +kernel))
  have := Nat.le_of_dvd ht hd
  norm_num at hb
  omega

private theorem d39 {t : ℤ} (h : Good 39 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*39^3) : False := by
  have hd : 199578 ∣ t.natAbs := (combine (combine (combine (combine (force h 29 (by decide +kernel) (by decide) (by decide)) (force h 31 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (force h 37 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (hard h 2 8544256 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 3 696430592 (by decide) (by decide +kernel)) (by decide +kernel))
  have := Nat.le_of_dvd ht hd
  norm_num at hb
  omega

private theorem d40 {t : ℤ} (h : Good 40 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*40^3) : False := by
  have hd : 332630 ∣ t.natAbs := (combine (combine (combine (combine (force h 29 (by decide +kernel) (by decide) (by decide)) (force h 31 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (force h 37 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (hard h 2 8577024 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 5 588709965821313024 (by decide) (by decide +kernel)) (by decide +kernel))
  have := Nat.le_of_dvd ht hd
  norm_num at hb
  omega

private theorem d41 {t : ℤ} (h : Good 41 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*41^3) : False := by
  have hd : 199578 ∣ t.natAbs := (combine (combine (combine (combine (force h 29 (by decide +kernel) (by decide) (by decide)) (force h 31 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (force h 37 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (hard h 2 8552448 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 3 696430592 (by decide) (by decide +kernel)) (by decide +kernel))
  have := Nat.le_of_dvd ht hd
  norm_num at hb
  omega

private theorem d42 {t : ℤ} (h : Good 42 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*42^3) : False := by
  have hd : 199578 ∣ t.natAbs := (combine (combine (combine (combine (force h 29 (by decide +kernel) (by decide) (by decide)) (force h 31 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (force h 37 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (hard h 2 176128 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 3 746799104 (by decide) (by decide +kernel)) (by decide +kernel))
  have := Nat.le_of_dvd ht hd
  norm_num at hb
  omega

private theorem d43 {t : ℤ} (h : Good 43 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*43^3) : False := by
  have hd : 1363783 ∣ t.natAbs := (combine (combine (combine (force h 29 (by decide +kernel) (by decide) (by decide)) (force h 31 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (force h 37 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (force h 41 (by decide +kernel) (by decide) (by decide)) (by decide +kernel))
  have := Nat.le_of_dvd ht hd
  norm_num at hb
  omega

private theorem d44 {t : ℤ} (h : Good 44 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*44^3) : False := by
  have hd : 282162 ∣ t.natAbs := (combine (combine (combine (combine (force h 31 (by decide +kernel) (by decide) (by decide)) (force h 37 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (force h 41 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (hard h 2 8577024 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 3 746799104 (by decide) (by decide +kernel)) (by decide +kernel))
  have := Nat.le_of_dvd ht hd
  norm_num at hb
  omega

private theorem d45 {t : ℤ} (h : Good 45 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*45^3) : False := by
  have hd : 2022161 ∣ t.natAbs := (combine (combine (combine (force h 31 (by decide +kernel) (by decide) (by decide)) (force h 37 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (force h 41 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (force h 43 (by decide +kernel) (by decide) (by decide)) (by decide +kernel))
  have := Nat.le_of_dvd ht hd
  norm_num at hb
  omega

private theorem d46 {t : ℤ} (h : Good 46 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*46^3) : False := by
  have hd : 2022161 ∣ t.natAbs := (combine (combine (combine (force h 31 (by decide +kernel) (by decide) (by decide)) (force h 37 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (force h 41 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (force h 43 (by decide +kernel) (by decide) (by decide)) (by decide +kernel))
  have := Nat.le_of_dvd ht hd
  norm_num at hb
  omega

private theorem d47 {t : ℤ} (h : Good 47 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*47^3) : False := by
  have hd : 391386 ∣ t.natAbs := (combine (combine (combine (combine (force h 37 (by decide +kernel) (by decide) (by decide)) (force h 41 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (force h 43 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (hard h 2 8577024 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 3 797216768 (by decide) (by decide +kernel)) (by decide +kernel))
  have := Nat.le_of_dvd ht hd
  norm_num at hb
  omega

private theorem d48 {t : ℤ} (h : Good 48 t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*48^3) : False := by
  have hd : 391386 ∣ t.natAbs := (combine (combine (combine (combine (force h 37 (by decide +kernel) (by decide) (by decide)) (force h 41 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (force h 43 (by decide +kernel) (by decide) (by decide)) (by decide +kernel)) (hard h 2 8642560 (by decide) (by decide +kernel)) (by decide +kernel)) (hard h 3 847462400 (by decide) (by decide +kernel)) (by decide +kernel))
  have := Nat.le_of_dvd ht hd
  norm_num at hb
  omega

theorem small {d : ℕ} {t : ℤ} (h : Good d t) (ht : 0 < t.natAbs)
    (hb : t.natAbs ≤ 2*d^3) (hl : 4 ≤ d) (hu : d ≤ 48) : False := by
  have ec : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 17 ∨ d = 18 ∨ d = 19 ∨ d = 20 ∨ d = 21 ∨ d = 22 ∨ d = 23 ∨ d = 24 ∨ d = 25 ∨ d = 26 ∨ d = 27 ∨ d = 28 ∨ d = 29 ∨ d = 30 ∨ d = 31 ∨ d = 32 ∨ d = 33 ∨ d = 34 ∨ d = 35 ∨ d = 36 ∨ d = 37 ∨ d = 38 ∨ d = 39 ∨ d = 40 ∨ d = 41 ∨ d = 42 ∨ d = 43 ∨ d = 44 ∨ d = 45 ∨ d = 46 ∨ d = 47 ∨ d = 48 := by omega
  rcases ec with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact d4 h ht hb
  · exact d5 h ht hb
  · exact d6 h ht hb
  · exact d7 h ht hb
  · exact d8 h ht hb
  · exact d9 h ht hb
  · exact d10 h ht hb
  · exact d11 h ht hb
  · exact d12 h ht hb
  · exact d13 h ht hb
  · exact d14 h ht hb
  · exact d15 h ht hb
  · exact d16 h ht hb
  · exact d17 h ht hb
  · exact d18 h ht hb
  · exact d19 h ht hb
  · exact d20 h ht hb
  · exact d21 h ht hb
  · exact d22 h ht hb
  · exact d23 h ht hb
  · exact d24 h ht hb
  · exact d25 h ht hb
  · exact d26 h ht hb
  · exact d27 h ht hb
  · exact d28 h ht hb
  · exact d29 h ht hb
  · exact d30 h ht hb
  · exact d31 h ht hb
  · exact d32 h ht hb
  · exact d33 h ht hb
  · exact d34 h ht hb
  · exact d35 h ht hb
  · exact d36 h ht hb
  · exact d37 h ht hb
  · exact d38 h ht hb
  · exact d39 h ht hb
  · exact d40 h ht hb
  · exact d41 h ht hb
  · exact d42 h ht hb
  · exact d43 h ht hb
  · exact d44 h ht hb
  · exact d45 h ht hb
  · exact d46 h ht hb
  · exact d47 h ht hb
  · exact d48 h ht hb

private theorem block49 {d : ℕ} {t : ℤ} (h : Good d t)
    (hb : t.natAbs ≤ 2*d^3) (ht : 0 < t.natAbs)
    (hl : 49 ≤ d) (hu : d ≤ 55) : False := by
  have h37 := force h 37 (by norm_num) (by omega) (by omega)
  have h41 := force h 41 (by norm_num) (by omega) (by omega)
  have h43 := force h 43 (by norm_num) (by omega) (by omega)
  have h47 := force h 47 (by norm_num) (by omega) (by omega)
  have he : 3065857 ≤ t.natAbs := Nat.le_of_dvd ht (combine (combine (combine h37 h41 (by decide +kernel)) h43 (by decide +kernel)) h47 (by decide +kernel))
  have hle : 2*d^3 ≤ 2*55^3 := by gcongr
  exact (by decide : ¬ 3065857 ≤ 2*55^3) (he.trans (hb.trans hle))

private theorem block56 {d : ℕ} {t : ℤ} (h : Good d t)
    (hb : t.natAbs ≤ 2*d^3) (ht : 0 < t.natAbs)
    (hl : 56 ≤ d) (hu : d ≤ 61) : False := by
  have h41 := force h 41 (by norm_num) (by omega) (by omega)
  have h43 := force h 43 (by norm_num) (by omega) (by omega)
  have h47 := force h 47 (by norm_num) (by omega) (by omega)
  have h53 := force h 53 (by norm_num) (by omega) (by omega)
  have he : 4391633 ≤ t.natAbs := Nat.le_of_dvd ht (combine (combine (combine h41 h43 (by decide +kernel)) h47 (by decide +kernel)) h53 (by decide +kernel))
  have hle : 2*d^3 ≤ 2*61^3 := by gcongr
  exact (by decide : ¬ 4391633 ≤ 2*61^3) (he.trans (hb.trans hle))

private theorem block62 {d : ℕ} {t : ℤ} (h : Good d t)
    (hb : t.natAbs ≤ 2*d^3) (ht : 0 < t.natAbs)
    (hl : 62 ≤ d) (hu : d ≤ 64) : False := by
  have h43 := force h 43 (by norm_num) (by omega) (by omega)
  have h47 := force h 47 (by norm_num) (by omega) (by omega)
  have h53 := force h 53 (by norm_num) (by omega) (by omega)
  have h59 := force h 59 (by norm_num) (by omega) (by omega)
  have he : 6319667 ≤ t.natAbs := Nat.le_of_dvd ht (combine (combine (combine h43 h47 (by decide +kernel)) h53 (by decide +kernel)) h59 (by decide +kernel))
  have hle : 2*d^3 ≤ 2*64^3 := by gcongr
  exact (by decide : ¬ 6319667 ≤ 2*64^3) (he.trans (hb.trans hle))

private theorem block65 {d : ℕ} {t : ℤ} (h : Good d t)
    (hb : t.natAbs ≤ 2*d^3) (ht : 0 < t.natAbs)
    (hl : 65 ≤ d) (hu : d ≤ 70) : False := by
  have h47 := force h 47 (by norm_num) (by omega) (by omega)
  have h53 := force h 53 (by norm_num) (by omega) (by omega)
  have h59 := force h 59 (by norm_num) (by omega) (by omega)
  have h61 := force h 61 (by norm_num) (by omega) (by omega)
  have he : 8965109 ≤ t.natAbs := Nat.le_of_dvd ht (combine (combine (combine h47 h53 (by decide +kernel)) h59 (by decide +kernel)) h61 (by decide +kernel))
  have hle : 2*d^3 ≤ 2*70^3 := by gcongr
  exact (by decide : ¬ 8965109 ≤ 2*70^3) (he.trans (hb.trans hle))

private theorem block71 {d : ℕ} {t : ℤ} (h : Good d t)
    (hb : t.natAbs ≤ 2*d^3) (ht : 0 < t.natAbs)
    (hl : 71 ≤ d) (hu : d ≤ 79) : False := by
  have h53 := force h 53 (by norm_num) (by omega) (by omega)
  have h59 := force h 59 (by norm_num) (by omega) (by omega)
  have h61 := force h 61 (by norm_num) (by omega) (by omega)
  have h67 := force h 67 (by norm_num) (by omega) (by omega)
  have he : 12780049 ≤ t.natAbs := Nat.le_of_dvd ht (combine (combine (combine h53 h59 (by decide +kernel)) h61 (by decide +kernel)) h67 (by decide +kernel))
  have hle : 2*d^3 ≤ 2*79^3 := by gcongr
  exact (by decide : ¬ 12780049 ≤ 2*79^3) (he.trans (hb.trans hle))

private theorem block80 {d : ℕ} {t : ℤ} (h : Good d t)
    (hb : t.natAbs ≤ 2*d^3) (ht : 0 < t.natAbs)
    (hl : 80 ≤ d) (hu : d ≤ 91) : False := by
  have h61 := force h 61 (by norm_num) (by omega) (by omega)
  have h67 := force h 67 (by norm_num) (by omega) (by omega)
  have h71 := force h 71 (by norm_num) (by omega) (by omega)
  have h73 := force h 73 (by norm_num) (by omega) (by omega)
  have he : 21182921 ≤ t.natAbs := Nat.le_of_dvd ht (combine (combine (combine h61 h67 (by decide +kernel)) h71 (by decide +kernel)) h73 (by decide +kernel))
  have hle : 2*d^3 ≤ 2*91^3 := by gcongr
  exact (by decide : ¬ 21182921 ≤ 2*91^3) (he.trans (hb.trans hle))

private theorem block92 {d : ℕ} {t : ℤ} (h : Good d t)
    (hb : t.natAbs ≤ 2*d^3) (ht : 0 < t.natAbs)
    (hl : 92 ≤ d) (hu : d ≤ 109) : False := by
  have h73 := force h 73 (by norm_num) (by omega) (by omega)
  have h79 := force h 79 (by norm_num) (by omega) (by omega)
  have h83 := force h 83 (by norm_num) (by omega) (by omega)
  have h89 := force h 89 (by norm_num) (by omega) (by omega)
  have he : 42600829 ≤ t.natAbs := Nat.le_of_dvd ht (combine (combine (combine h73 h79 (by decide +kernel)) h83 (by decide +kernel)) h89 (by decide +kernel))
  have hle : 2*d^3 ≤ 2*109^3 := by gcongr
  exact (by decide : ¬ 42600829 ≤ 2*109^3) (he.trans (hb.trans hle))

private theorem block110 {d : ℕ} {t : ℤ} (h : Good d t)
    (hb : t.natAbs ≤ 2*d^3) (ht : 0 < t.natAbs)
    (hl : 110 ≤ d) (hu : d ≤ 145) : False := by
  have h97 := force h 97 (by norm_num) (by omega) (by omega)
  have h101 := force h 101 (by norm_num) (by omega) (by omega)
  have h103 := force h 103 (by norm_num) (by omega) (by omega)
  have h107 := force h 107 (by norm_num) (by omega) (by omega)
  have he : 107972737 ≤ t.natAbs := Nat.le_of_dvd ht (combine (combine (combine h97 h101 (by decide +kernel)) h103 (by decide +kernel)) h107 (by decide +kernel))
  have hle : 2*d^3 ≤ 2*145^3 := by gcongr
  exact (by decide : ¬ 107972737 ≤ 2*145^3) (he.trans (hb.trans hle))

private theorem block146 {d : ℕ} {t : ℤ} (h : Good d t)
    (hb : t.natAbs ≤ 2*d^3) (ht : 0 < t.natAbs)
    (hl : 146 ≤ d) (hu : d ≤ 190) : False := by
  have h127 := force h 127 (by norm_num) (by omega) (by omega)
  have h131 := force h 131 (by norm_num) (by omega) (by omega)
  have h137 := force h 137 (by norm_num) (by omega) (by omega)
  have h139 := force h 139 (by norm_num) (by omega) (by omega)
  have he : 316818391 ≤ t.natAbs := Nat.le_of_dvd ht (combine (combine (combine h127 h131 (by decide +kernel)) h137 (by decide +kernel)) h139 (by decide +kernel))
  have hle : 2*d^3 ≤ 2*190^3 := by gcongr
  exact (by decide : ¬ 316818391 ≤ 2*190^3) (he.trans (hb.trans hle))

private theorem block191 {d : ℕ} {t : ℤ} (h : Good d t)
    (hb : t.natAbs ≤ 2*d^3) (ht : 0 < t.natAbs)
    (hl : 191 ≤ d) (hu : d ≤ 250) : False := by
  have h167 := force h 167 (by norm_num) (by omega) (by omega)
  have h173 := force h 173 (by norm_num) (by omega) (by omega)
  have h179 := force h 179 (by norm_num) (by omega) (by omega)
  have h181 := force h 181 (by norm_num) (by omega) (by omega)
  have he : 936039509 ≤ t.natAbs := Nat.le_of_dvd ht (combine (combine (combine h167 h173 (by decide +kernel)) h179 (by decide +kernel)) h181 (by decide +kernel))
  have hle : 2*d^3 ≤ 2*250^3 := by gcongr
  exact (by decide : ¬ 936039509 ≤ 2*250^3) (he.trans (hb.trans hle))

private theorem block251 {d : ℕ} {t : ℤ} (h : Good d t)
    (hb : t.natAbs ≤ 2*d^3) (ht : 0 < t.natAbs)
    (hl : 251 ≤ d) (hu : d ≤ 343) : False := by
  have h229 := force h 229 (by norm_num) (by omega) (by omega)
  have h233 := force h 233 (by norm_num) (by omega) (by omega)
  have h239 := force h 239 (by norm_num) (by omega) (by omega)
  have h241 := force h 241 (by norm_num) (by omega) (by omega)
  have he : 3073309843 ≤ t.natAbs := Nat.le_of_dvd ht (combine (combine (combine h229 h233 (by decide +kernel)) h239 (by decide +kernel)) h241 (by decide +kernel))
  have hle : 2*d^3 ≤ 2*343^3 := by gcongr
  exact (by decide : ¬ 3073309843 ≤ 2*343^3) (he.trans (hb.trans hle))

private theorem block344 {d : ℕ} {t : ℤ} (h : Good d t)
    (hb : t.natAbs ≤ 2*d^3) (ht : 0 < t.natAbs)
    (hl : 344 ≤ d) (hu : d ≤ 469) : False := by
  have h313 := force h 313 (by norm_num) (by omega) (by omega)
  have h317 := force h 317 (by norm_num) (by omega) (by omega)
  have h331 := force h 331 (by norm_num) (by omega) (by omega)
  have h337 := force h 337 (by norm_num) (by omega) (by omega)
  have he : 11067804887 ≤ t.natAbs := Nat.le_of_dvd ht (combine (combine (combine h313 h317 (by decide +kernel)) h331 (by decide +kernel)) h337 (by decide +kernel))
  have hle : 2*d^3 ≤ 2*469^3 := by gcongr
  exact (by decide : ¬ 11067804887 ≤ 2*469^3) (he.trans (hb.trans hle))

private theorem block470 {d : ℕ} {t : ℤ} (h : Good d t)
    (hb : t.natAbs ≤ 2*d^3) (ht : 0 < t.natAbs)
    (hl : 470 ≤ d) (hu : d ≤ 685) : False := by
  have h457 := force h 457 (by norm_num) (by omega) (by omega)
  have h461 := force h 461 (by norm_num) (by omega) (by omega)
  have h463 := force h 463 (by norm_num) (by omega) (by omega)
  have h467 := force h 467 (by norm_num) (by omega) (by omega)
  have he : 45552791617 ≤ t.natAbs := Nat.le_of_dvd ht (combine (combine (combine h457 h461 (by decide +kernel)) h463 (by decide +kernel)) h467 (by decide +kernel))
  have hle : 2*d^3 ≤ 2*685^3 := by gcongr
  exact (by decide : ¬ 45552791617 ≤ 2*685^3) (he.trans (hb.trans hle))

private theorem block686 {d : ℕ} {t : ℤ} (h : Good d t)
    (hb : t.natAbs ≤ 2*d^3) (ht : 0 < t.natAbs)
    (hl : 686 ≤ d) (hu : d ≤ 991) : False := by
  have h661 := force h 661 (by norm_num) (by omega) (by omega)
  have h673 := force h 673 (by norm_num) (by omega) (by omega)
  have h677 := force h 677 (by norm_num) (by omega) (by omega)
  have h683 := force h 683 (by norm_num) (by omega) (by omega)
  have he : 205696023523 ≤ t.natAbs := Nat.le_of_dvd ht (combine (combine (combine h661 h673 (by decide +kernel)) h677 (by decide +kernel)) h683 (by decide +kernel))
  have hle : 2*d^3 ≤ 2*991^3 := by gcongr
  exact (by decide : ¬ 205696023523 ≤ 2*991^3) (he.trans (hb.trans hle))

private theorem block992 {d : ℕ} {t : ℤ} (h : Good d t)
    (hb : t.natAbs ≤ 2*d^3) (ht : 0 < t.natAbs)
    (hl : 992 ≤ d) (hu : d ≤ 1450) : False := by
  have h967 := force h 967 (by norm_num) (by omega) (by omega)
  have h971 := force h 971 (by norm_num) (by omega) (by omega)
  have h977 := force h 977 (by norm_num) (by omega) (by omega)
  have h983 := force h 983 (by norm_num) (by omega) (by omega)
  have he : 901765852187 ≤ t.natAbs := Nat.le_of_dvd ht (combine (combine (combine h967 h971 (by decide +kernel)) h977 (by decide +kernel)) h983 (by decide +kernel))
  have hle : 2*d^3 ≤ 2*1450^3 := by gcongr
  exact (by decide : ¬ 901765852187 ≤ 2*1450^3) (he.trans (hb.trans hle))

private theorem block1451 {d : ℕ} {t : ℤ} (h : Good d t)
    (hb : t.natAbs ≤ 2*d^3) (ht : 0 < t.natAbs)
    (hl : 1451 ≤ d) (hu : d ≤ 2143) : False := by
  have h1429 := force h 1429 (by norm_num) (by omega) (by omega)
  have h1433 := force h 1433 (by norm_num) (by omega) (by omega)
  have h1439 := force h 1439 (by norm_num) (by omega) (by omega)
  have h1447 := force h 1447 (by norm_num) (by omega) (by omega)
  have he : 4263907201381 ≤ t.natAbs := Nat.le_of_dvd ht (combine (combine (combine h1429 h1433 (by decide +kernel)) h1439 (by decide +kernel)) h1447 (by decide +kernel))
  have hle : 2*d^3 ≤ 2*2143^3 := by gcongr
  exact (by decide : ¬ 4263907201381 ≤ 2*2143^3) (he.trans (hb.trans hle))

private theorem block2144 {d : ℕ} {t : ℤ} (h : Good d t)
    (hb : t.natAbs ≤ 2*d^3) (ht : 0 < t.natAbs)
    (hl : 2144 ≤ d) (hu : d ≤ 3193) : False := by
  have h2129 := force h 2129 (by norm_num) (by omega) (by omega)
  have h2131 := force h 2131 (by norm_num) (by omega) (by omega)
  have h2137 := force h 2137 (by norm_num) (by omega) (by omega)
  have h2141 := force h 2141 (by norm_num) (by omega) (by omega)
  have he : 20757751121983 ≤ t.natAbs := Nat.le_of_dvd ht (combine (combine (combine h2129 h2131 (by decide +kernel)) h2137 (by decide +kernel)) h2141 (by decide +kernel))
  have hle : 2*d^3 ≤ 2*3193^3 := by gcongr
  exact (by decide : ¬ 20757751121983 ≤ 2*3193^3) (he.trans (hb.trans hle))

private theorem block3194 {d : ℕ} {t : ℤ} (h : Good d t)
    (hb : t.natAbs ≤ 2*d^3) (ht : 0 < t.natAbs)
    (hl : 3194 ≤ d) (hu : d ≤ 4753) : False := by
  have h3169 := force h 3169 (by norm_num) (by omega) (by omega)
  have h3181 := force h 3181 (by norm_num) (by omega) (by omega)
  have h3187 := force h 3187 (by norm_num) (by omega) (by omega)
  have h3191 := force h 3191 (by norm_num) (by omega) (by omega)
  have he : 102516737323313 ≤ t.natAbs := Nat.le_of_dvd ht (combine (combine (combine h3169 h3181 (by decide +kernel)) h3187 (by decide +kernel)) h3191 (by decide +kernel))
  have hle : 2*d^3 ≤ 2*4753^3 := by gcongr
  exact (by decide : ¬ 102516737323313 ≤ 2*4753^3) (he.trans (hb.trans hle))

private theorem block4754 {d : ℕ} {t : ℤ} (h : Good d t)
    (hb : t.natAbs ≤ 2*d^3) (ht : 0 < t.natAbs)
    (hl : 4754 ≤ d) (hu : d ≤ 7084) : False := by
  have h4723 := force h 4723 (by norm_num) (by omega) (by omega)
  have h4729 := force h 4729 (by norm_num) (by omega) (by omega)
  have h4733 := force h 4733 (by norm_num) (by omega) (by omega)
  have h4751 := force h 4751 (by norm_num) (by omega) (by omega)
  have he : 502237104399361 ≤ t.natAbs := Nat.le_of_dvd ht (combine (combine (combine h4723 h4729 (by decide +kernel)) h4733 (by decide +kernel)) h4751 (by decide +kernel))
  have hle : 2*d^3 ≤ 2*7084^3 := by gcongr
  exact (by decide : ¬ 502237104399361 ≤ 2*7084^3) (he.trans (hb.trans hle))

private theorem block7085 {d : ℕ} {t : ℤ} (h : Good d t)
    (hb : t.natAbs ≤ 2*d^3) (ht : 0 < t.natAbs)
    (hl : 7085 ≤ d) (hu : d ≤ 10564) : False := by
  have h7043 := force h 7043 (by norm_num) (by omega) (by omega)
  have h7057 := force h 7057 (by norm_num) (by omega) (by omega)
  have h7069 := force h 7069 (by norm_num) (by omega) (by omega)
  have h7079 := force h 7079 (by norm_num) (by omega) (by omega)
  have he : 2487182766296401 ≤ t.natAbs := Nat.le_of_dvd ht (combine (combine (combine h7043 h7057 (by decide +kernel)) h7069 (by decide +kernel)) h7079 (by decide +kernel))
  have hle : 2*d^3 ≤ 2*10564^3 := by gcongr
  exact (by decide : ¬ 2487182766296401 ≤ 2*10564^3) (he.trans (hb.trans hle))

private theorem block10565 {d : ℕ} {t : ℤ} (h : Good d t)
    (hb : t.natAbs ≤ 2*d^3) (ht : 0 < t.natAbs)
    (hl : 10565 ≤ d) (hu : d ≤ 15769) : False := by
  have h10513 := force h 10513 (by norm_num) (by omega) (by omega)
  have h10529 := force h 10529 (by norm_num) (by omega) (by omega)
  have h10531 := force h 10531 (by norm_num) (by omega) (by omega)
  have h10559 := force h 10559 (by norm_num) (by omega) (by omega)
  have he : 12308530120043533 ≤ t.natAbs := Nat.le_of_dvd ht (combine (combine (combine h10513 h10529 (by decide +kernel)) h10531 (by decide +kernel)) h10559 (by decide +kernel))
  have hle : 2*d^3 ≤ 2*15769^3 := by gcongr
  exact (by decide : ¬ 12308530120043533 ≤ 2*15769^3) (he.trans (hb.trans hle))

theorem medium {d : ℕ} {t : ℤ} (h : Good d t) (ht : 0 < t.natAbs)
    (hb : t.natAbs ≤ 2*d^3) (hl : 49 ≤ d) (hu : d < 12002) : False := by
  by_cases h49 : d ≤ 55
  · exact block49 h hb ht (by omega) h49
  by_cases h56 : d ≤ 61
  · exact block56 h hb ht (by omega) h56
  by_cases h62 : d ≤ 64
  · exact block62 h hb ht (by omega) h62
  by_cases h65 : d ≤ 70
  · exact block65 h hb ht (by omega) h65
  by_cases h71 : d ≤ 79
  · exact block71 h hb ht (by omega) h71
  by_cases h80 : d ≤ 91
  · exact block80 h hb ht (by omega) h80
  by_cases h92 : d ≤ 109
  · exact block92 h hb ht (by omega) h92
  by_cases h110 : d ≤ 145
  · exact block110 h hb ht (by omega) h110
  by_cases h146 : d ≤ 190
  · exact block146 h hb ht (by omega) h146
  by_cases h191 : d ≤ 250
  · exact block191 h hb ht (by omega) h191
  by_cases h251 : d ≤ 343
  · exact block251 h hb ht (by omega) h251
  by_cases h344 : d ≤ 469
  · exact block344 h hb ht (by omega) h344
  by_cases h470 : d ≤ 685
  · exact block470 h hb ht (by omega) h470
  by_cases h686 : d ≤ 991
  · exact block686 h hb ht (by omega) h686
  by_cases h992 : d ≤ 1450
  · exact block992 h hb ht (by omega) h992
  by_cases h1451 : d ≤ 2143
  · exact block1451 h hb ht (by omega) h1451
  by_cases h2144 : d ≤ 3193
  · exact block2144 h hb ht (by omega) h2144
  by_cases h3194 : d ≤ 4753
  · exact block3194 h hb ht (by omega) h3194
  by_cases h4754 : d ≤ 7084
  · exact block4754 h hb ht (by omega) h4754
  by_cases h7085 : d ≤ 10564
  · exact block7085 h hb ht (by omega) h7085
  by_cases h10565 : d ≤ 15769
  · exact block10565 h hb ht (by omega) h10565
  omega
end Rates

namespace Rates
theorem impossible {d m : ℕ} {c : ℤ} (hd : 4 ≤ d) (hm : 0 < m)
    (hc : Nat.Coprime c.natAbs m) (h : Orbit d m c) (hb : m ≤ 2*d^3) : False := by
  have hc1 := unit (by omega) h hc
  have hg := good h hc1
  have he : (c*(m:ℤ)).natAbs = m := by rcases hc1 with rfl|rfl <;> simp
  have ht : 0 < (c*(m:ℤ)).natAbs := by rw [he]; exact hm
  have hbt : (c*(m:ℤ)).natAbs ≤ 2*d^3 := by rw [he];exact hb
  by_cases hs : d ≤ 48
  · exact small hg ht hbt hd hs
  by_cases hm' : d < 12002
  · exact medium hg ht hbt (by omega) hm'
  exact large ht (by omega) hbt (force hg)

end Rates
