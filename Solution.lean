-- Adapted for Lean 4.37.1. For credits and changes see NOTICE.
module

public import TailTheory
public import Arithmetic

@[expose] public section

-- Real obstruction and the main theorem

noncomputable section
open Polynomial IntermediateField
open ErdosProblems.Erdos243.PaperCompleteR21
namespace Rates
set_option maxHeartbeats 2500000

theorem shift (d : ℕ) (x : ℝ) : x*P d (x+1) = (x+d)*P d x := by
  induction d with
  | zero => simp [P]
  | succ d ih =>
    simp only [P,Finset.prod_range_succ,Nat.cast_succ] at ih ⊢
    linear_combination (x+1+d)*ih

theorem Pzero (d : ℕ) (hd : 1 ≤ d) : P d (0:ℝ) = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr (show 0 < d by omega)) (by norm_num)
theorem Pneg (d : ℕ) (hd : 2 ≤ d) : P d (-1:ℝ) = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr (show 1 < d by omega)) (by norm_num)

theorem half (d : ℕ) (hd : 1 ≤ d) :
    (d.factorial:ℝ) ≤ 2*(d:ℝ)^2*(-P d (-1/2:ℝ)) := by
  induction d, hd using Nat.le_induction with
  | base => norm_num [P]
  | succ d hd ih =>
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hf : (0:ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
    have hn : 0 < -P d (-1/2:ℝ) := pos_of_mul_pos_right (hf.trans_le ih) (by positivity)
    have he : P (d+1) (-1/2:ℝ) = P d (-1/2:ℝ)*(-1/2+d) := by
      simp [P,Finset.prod_range_succ]
    rw [he,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    apply le_trans (mul_le_mul_of_nonneg_left ih (by positivity : (0:ℝ) ≤ d+1))
    have hh := mul_nonneg (show 0 ≤ (d:ℝ)-1 by linarith) (mul_nonneg
      (show (0:ℝ) ≤ d+1 by positivity) hn.le)
    linarith

theorem threehalf (d : ℕ) (hd : 4 ≤ d) :
    (d.factorial:ℝ) ≤ 2*(d:ℝ)^3*P d (-3/2:ℝ) := by
  have hd1 : (4:ℝ) ≤ d := by exact_mod_cast hd
  have h := shift d (-3/2)
  rw [show (-3/2:ℝ)+1 = -1/2 by norm_num] at h
  have hf : (0:ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have h1 := half d (by omega)
  have hn : 0 < -P d (-1/2:ℝ) := pos_of_mul_pos_right (hf.trans_le h1) (by positivity)
  have hp : 0 < P d (-3/2:ℝ) :=
    pos_of_mul_pos_right (show 0 < (-3/2+(d:ℝ))*P d (-3/2:ℝ) by linarith) (by linarith)
  exact h1.trans (mul_le_mul_of_nonneg_left
    (show -P d (-1/2:ℝ) ≤ (d:ℝ)*P d (-3/2:ℝ) by linarith)
    (by positivity : (0:ℝ) ≤ 2*(d:ℝ)^2) |>.trans_eq (by ring))

theorem real_root {d m : ℕ} {c : ℤ} (hd : 4 ≤ d) (hc : c = 1 ∨ c = -1)
    (hm : 2*d^3 < m) : ∃ x : ℝ, Q d (m:ℝ) c x = 0 ∧ x*(x+d-1)<0 := by
  have hd1 : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hm1 : 2*(d:ℝ)^3 < m := by exact_mod_cast hm
  have hf : (0:ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hcont : Continuous (fun x : ℝ => Q d (m:ℝ) c x) := by
    unfold Q P
    exact (continuous_const.mul (continuous_finsetProd _ (fun _ _ => continuous_id.add
      continuous_const))).add continuous_const
  rcases hc with rfl|rfl
  · have h1 : Q d (m:ℝ) (↑(1:ℤ)) (-1/2) < 0 := by
      have hh := half d (by omega)
      have hn : 0 < -P d (-1/2:ℝ) := pos_of_mul_pos_right (hf.trans_le hh) (by positivity)
      have hs : 2*(d:ℝ)^2 < m := by nlinarith [mul_nonneg (sq_nonneg (d:ℝ)) (show (0:ℝ) ≤ d-1 by linarith)]
      norm_num [Q]
      linarith [mul_lt_mul_of_pos_right hs hn]
    have h2 : 0 < Q d (m:ℝ) (↑(1:ℤ)) 0 := by
      simpa [Q,Pzero d (by omega)] using hf
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc (show (-1/2:ℝ) ≤ 0 by norm_num)
      hcont.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨h1.le,h2.le⟩)
    have hx0 : x ≠ 0 := by intro e; subst x; exact h2.ne he.symm
    exact ⟨x,he,mul_neg_of_neg_of_pos (lt_of_le_of_ne hx.2 hx0) (by linarith [hx.1])⟩
  · have h1 : 0 < Q d (m:ℝ) (↑(-1:ℤ)) (-3/2) := by
      have hh := threehalf d hd
      have hp : 0 < P d (-3/2:ℝ) := pos_of_mul_pos_right (hf.trans_le hh) (by positivity)
      norm_num [Q]
      linarith [mul_lt_mul_of_pos_right hm1 hp]
    have h2 : Q d (m:ℝ) (↑(-1:ℤ)) (-1) < 0 := by
      simpa [Q,Pneg d (by omega)] using hf
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc' (show (-3/2:ℝ) ≤ -1 by norm_num)
      hcont.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨h2.le,h1.le⟩)
    exact ⟨x,he,mul_neg_of_neg_of_pos (by linarith [hx.2]) (by linarith [hx.1])⟩

def G (d m : ℕ) (c : ℤ) : ℤ[X] := Q d (m:ℤ[X]) c X
def J (d m : ℕ) (c : ℤ) : ℤ[X] :=
  -(Q d (m:ℤ[X]) c (X-1)) * Q d (m:ℤ[X]) c (X+1)

theorem evalG {R : Type*} [CommRing R] (d m : ℕ) (c : ℤ) (x : R) :
    ((G d m c).map (Int.castRingHom R)).eval x = Q d (m:R) c x := by
  simp [G,Q,P,Polynomial.map_prod,Polynomial.eval_prod]

theorem evalJ {R : Type*} [CommRing R] (d m : ℕ) (c : ℤ) (x : R) :
    ((J d m c).map (Int.castRingHom R)).eval x =
      -Q d (m:R) c (x-1) * Q d (m:R) c (x+1) := by
  simp [J,Q,P,Polynomial.map_prod,Polynomial.eval_prod]

theorem bound {d m : ℕ} {c : ℤ} (hd : 4 ≤ d) (hc : c = 1 ∨ c = -1)
    (h : Orbit d m c) : m ≤ 2*d^3 := by
  by_contra! big
  obtain ⟨x,hx,hn⟩ := real_root hd hc big
  have hc0 : (c:ℝ) ≠ 0 := by
    rcases hc with rfl|rfl <;> norm_num
  let f := (G d m c).map (Int.castRingHom ℚ)
  let H := (J d m c).map (Int.castRingHom ℚ)
  have hf : f ≠ 0 := by
    intro e
    have u := evalG d m c (0:ℚ)
    rw [show (G d m c).map (Int.castRingHom ℚ) = 0 from e] at u
    have hz : P d (0:ℚ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr (show 0 < d by omega)) (by norm_num)
    have hf0 : (d.factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
    rcases hc with rfl|rfl <;> simp [Q,hz,hf0,Ne.symm hf0] at u
  have ha : aeval x f = 0 := by
    rw [aeval_def, show algebraMap ℚ ℝ = Rat.castHom ℝ from RingHom.ext_rat _ _]
    change ((G d m c).map (Int.castRingHom ℚ)).eval₂ _ _ = _
    rw [← eval_map_int_eq_eval₂, evalG, hx]
  have hint : IsIntegral ℚ x := (show IsAlgebraic ℚ x from ⟨f,hf,ha⟩).isIntegral
  let K := IntermediateField.adjoin ℚ ({x} : Set ℝ)
  letI : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hint
  letI : NumberField K := NumberField.of_module_finite ℚ K
  let y : K := ⟨x,IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton x)⟩
  let ι : K →+* ℝ := K.val.toRingHom
  have hy : ι y = x := rfl
  have hf' : f.eval₂ (Rat.castHom K) y = 0 := by
    unfold f
    rw [← eval_map_int_eq_eval₂, evalG]
    apply (map_eq_zero_iff ι ι.injective).mp
    rw [mapQ,map_natCast,map_intCast,hy,hx]
  have hnsq : ¬ IsSquare (H.eval₂ (Rat.castHom K) y) := by
    unfold H
    rw [← eval_map_int_eq_eval₂, evalJ]
    rintro ⟨z,hz⟩
    have u := congrArg ι hz
    simp only [map_mul,map_neg,mapQ,map_add,map_sub,map_natCast,map_intCast,map_one,hy] at u
    let D : ℝ := (d:ℝ)*d.factorial*(c:ℝ)
    have hd0 : (d:ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hf0 : (d.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
    have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hd0 hf0) hc0
    have l : Q d (m:ℝ) c (x-1) * (x+d-1) = D := by
      have hs := shift d (x-1)
      rw [sub_add_cancel] at hs
      unfold D
      unfold Q at hx ⊢
      linear_combination (x-1)*hx - (m:ℝ)*hs
    have r : Q d (m:ℝ) c (x+1) * x = -D := by
      unfold D
      unfold Q at hx ⊢
      linear_combination (x+d)*hx + (m:ℝ)*shift d x
    have eq : ι z * ι z * (x*(x+d-1)) = D^2 := by
      rw [← u]
      linear_combination -Q d (m:ℝ) c (x+1)*x*l - D*r
    have hle := mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg (ι z)) hn.le
    rw [eq] at hle
    exact (not_lt_of_ge hle) (sq_pos_of_ne_zero hD)
  refine false_of_modular_squares_allow_zero y f H hf hf' hnsq 1 (by decide)
    (G d m c) (J d m c) (by simp [f]) (by simp [H]) ⟨0,?_⟩
  intro p hp _ r e
  letI : NeZero p := ⟨hp.ne_zero⟩
  rw [evalG] at e
  rw [evalJ]
  obtain ⟨a,hw⟩ := window h p (r-1)
  have hb := hw 0
  rw [Nat.cast_zero, add_zero, show r-1+2 = r+1 by ring, sub_add_cancel, e, mul_zero] at hb
  refine ⟨(a 0:ZMod p) * Q d (m:ZMod p) c (r-1),?_⟩
  linear_combination -Q d (m:ZMod p) c (r-1)*hb

end Rates
end
open Filter ErdosProblems.Erdos243 ErdosProblems.Erdos243.PaperCompleteR21 ErdosProblems.Erdos243.PaperCompleteR7
namespace Rates

def Rate (d : ℕ) (a : ℕ → ℕ) : Prop :=
  Tendsto (fun n : ℕ => (n:ℝ)^d * ((a n:ℝ)^2/(a (n+1):ℝ) - (1 + (d:ℝ)/(n:ℝ))))
    atTop (nhds 0)

theorem no_profile {d : ℕ} (hd0 : 4 ≤ d) (a C D : ℕ → ℕ)
    (hc : ∀ n, C (n+1) + D n = a n * C n) (hd : ∀ n, D (n+1) = a n * D n)
    (A B : ℚ) (hA : 0 < A) (N : ℕ)
    (prof : ∀ n, N ≤ n → (C n:ℝ) = (A:ℝ)*risingPow d (n:ℝ) + (B:ℝ)) : False := by
  let q := B/(d.factorial*A)
  have ha : (A:ℝ) ≠ 0 := by exact_mod_cast hA.ne'
  have hf : (d.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  have hq : (q.den:ℝ)*(B:ℝ) = (q.num:ℝ)*(d.factorial*(A:ℝ)) := by
    have he : (B:ℝ)/(d.factorial*(A:ℝ)) = (q.num:ℝ)/(q.den:ℝ) := by
      rw [← Rat.cast_def]
      simp [q]
    have hn : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.pos.ne'
    rw [mul_comm]
    exact (div_eq_div_iff (mul_ne_zero hf ha) hn).mp he
  have scale (n : ℕ) (hn : N ≤ n) :
      (q.den:ℝ)*(C n:ℝ) = (A:ℝ)*Q d (q.den:ℝ) q.num n := by
    rw [prof n hn]
    change (q.den:ℝ)*((A:ℝ)*P d (n:ℝ) + (B:ℝ)) = _
    unfold Q
    linear_combination hq
  suffices H : Orbit d q.den q.num from
    impossible hd0 q.pos q.reduced H (bound hd0 (unit (by omega) H q.reduced) H)
  refine ⟨a,N,fun n hn => ?_⟩
  have u (k : ℕ) : (C (k+1):ℝ) + D k = (a k:ℝ) * C k := by exact_mod_cast hc k
  have v : (D (n+1):ℝ) = (a n:ℝ)*D n := by exact_mod_cast hd n
  have t : (C (n+2):ℝ) + (a n:ℝ)^2 * C n =
      ((a n:ℝ) + a (n+1)) * C (n+1) := by
    linear_combination u (n+1) - (a n:ℝ)*u n - v
  have e : Q d (q.den:ℝ) q.num ((n:ℝ)+2) + (a n:ℝ)^2 * Q d (q.den:ℝ) q.num n =
      ((a n:ℝ)+a (n+1)) * Q d (q.den:ℝ) q.num ((n:ℝ)+1) := by
    apply mul_left_cancel₀ ha
    have s1 := scale (n+1) (by omega)
    have s2 := scale (n+2) (by omega)
    push_cast at s1 s2
    linear_combination (q.den:ℝ)*t - s2 - (a n:ℝ)^2 * scale n hn + ((a n:ℝ)+a (n+1))*s1
  apply (Int.cast_injective (α:=ℝ))
  simp only [Qcast,Int.cast_add,Int.cast_pow,Int.cast_mul,Int.cast_natCast,
    Int.cast_ofNat,Int.cast_one]
  exact e

theorem rpow_rate {d : ℕ} {a : ℕ → ℕ} (h : Rate d a) :
    Tendsto (fun n : ℕ => (n:ℝ)^(d:ℝ) * ((a n:ℝ)^2/(a (n+1):ℝ) - (1 + (d:ℝ)/(n:ℝ))))
      atTop (nhds 0) := by
  simpa only [Real.rpow_natCast, Rate] using h

theorem from_zero {d : ℕ} (hd0 : 4 ≤ d) (a : ℕ → ℕ) (ha : StrictMono a) (hp : ∀ n, 0 < a n) (hr : Rate d a) :
    Summable (fun n : ℕ => 1 / (a n : ℝ)) ∧ Irrational (∑' n : ℕ, 1 / (a n : ℝ)) := by
  have hl : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hg := regular_rate_gives_quadratic_growth a d hl (rpow_rate hr)
  have hs := summable_reciprocal_of_quadratic_growth a ha hp hg
  refine ⟨hs,?_⟩
  rintro ⟨q,hq⟩
  have hs' : HasSum (fun n : ℕ => 1 / (a n : ℝ)) ((q.num:ℝ)/(q.den:ℝ)) := by
    rw [← Rat.cast_def, hq]
    exact hs.hasSum
  obtain ⟨hC,_,hc,hd,_⟩ := canonical_integer_tail a hp q.num q.den q.pos hs'
  have hpos : ∀ n, 0 < (canonicalNaturalNumerator a q.num q.den n : ℤ) := by
    intro n
    exact_mod_cast hC n
  have hcr := canonical_numerator_rate_error a ha hp q.num q.den q.pos d hl hs' (rpow_rate hr)
  obtain ⟨k,_,hld,A,B,hA,N,hN⟩ := regular_rate_extraction hl
    (fun n => (canonicalNaturalNumerator a q.num q.den n : ℤ)) hpos
    (by simpa only [Int.cast_natCast] using hcr)
  have hkd : k = d := by exact_mod_cast hld.symm
  subst k
  exact no_profile hd0 a _ _ hc hd A B hA N (by simpa only [Int.cast_natCast] using hN)

/-- The original one-based statement. A strictly increasing positive sequence
starting at 1 may always be extended by setting a 0 = 0. -/
theorem higher (d : ℕ) (hd0 : 4 ≤ d) (a : ℕ → ℕ) (ha : StrictMono a) (hr : Rate d a) :
    Summable (fun n : ℕ => 1 / (a (n+1) : ℝ)) ∧
    Irrational (∑' n : ℕ, 1 / (a (n+1) : ℝ)) := by
  let b (n : ℕ) := max (a n) (n+1)
  have hb : StrictMono b := by
    intro i j h
    exact max_lt (lt_of_lt_of_le (ha h) (le_max_left _ _))
      (lt_of_lt_of_le (Nat.succ_lt_succ h) (le_max_right _ _))
  have hp (n : ℕ) : 0 < b n := lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)
  have hg := regular_rate_gives_quadratic_growth a d (by exact_mod_cast (show 1 < d by omega)) (rpow_rate hr)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (hg.eventually (eventually_gt_nhds (by norm_num : (1:ℝ)/2 < 1)))
  have eq (k : ℕ) (hk : N+5 ≤ k) : b k = a k := by
    rcases k with _ | n
    · omega
    have hn : (n:ℝ) ≤ a n := by exact_mod_cast ha.id_le n
    have h4 : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
    have H : (1:ℝ)/2 < (a (n+1):ℝ)/(a n:ℝ)^2 := hN n (by omega)
    have hap : 0 < (a n:ℝ) := by linarith
    have H' := (lt_div_iff₀ (show 0 < (a n:ℝ)^2 by positivity)).mp H
    have e : (n:ℝ) + 1 + 1 ≤ a (n+1) := by
      nlinarith [sq_nonneg ((a n:ℝ) - 2)]
    exact max_eq_left (by exact_mod_cast e)
  have hbr : Rate d b := by
    apply Tendsto.congr' _ hr
    filter_upwards [eventually_ge_atTop (N+5)] with n hn
    rw [eq n hn, eq (n+1) (by omega)]
  obtain ⟨hs,hi⟩ := from_zero hd0 b hb hp hbr
  let f := fun n : ℕ => 1 / (a (n+1):ℝ)
  let g := fun n : ℕ => 1 / (b n:ℝ)
  let k := N+5
  have et : (fun n : ℕ => g (n+(k+1))) = (fun n : ℕ => f (n+k)) := by
    funext n
    unfold f g
    rw [eq _ (by unfold k; omega), ← Nat.add_assoc]
  have sf : Summable f := by
    apply (summable_nat_add_iff k).mp
    rw [← et]
    exact (summable_nat_add_iff (k+1)).mpr hs
  refine ⟨sf,?_⟩
  rintro ⟨q,hq⟩
  apply hi
  refine ⟨(∑ i ∈ Finset.range (k+1), 1 / (b i:ℚ)) + q -
    (∑ i ∈ Finset.range k, 1 / (a (i+1):ℚ)),?_⟩
  change (q:ℝ) = ∑' n, f n at hq
  change Summable g at hs
  change _ = ∑' n, g n
  push_cast
  rw [hq, ← sf.sum_add_tsum_nat_add k, ← hs.sum_add_tsum_nat_add (k+1), et]
  unfold f g
  ring

end Rates

open Filter
open scoped Topology

/-- For every fixed integer degree at least four, the stated limit implies
convergence and irrationality of the real reciprocal series. The series starts
at index one. The limit uses the original index, with no shift of the rate.
This is a special case of Erdős problem 243. -/
theorem Xuxu243.higher_integral_rate
    (d : ℕ) (hd : 4 ≤ d) (a : ℕ → ℕ) (ha : StrictMono a)
    (hr : Tendsto (fun n : ℕ => (n : ℝ) ^ d *
      ((a n : ℝ) ^ 2 / (a (n + 1) : ℝ) - (1 + (d : ℝ) / (n : ℝ))))
      atTop (𝓝 0)) :
    Summable (fun n : ℕ => 1 / (a (n + 1) : ℝ)) ∧
    Irrational (∑' n : ℕ, 1 / (a (n + 1) : ℝ)) := by
  exact Rates.higher d hd a ha hr
