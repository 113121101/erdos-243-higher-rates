-- Higher regular rates in Erdos problem 243. Anonymous research draft.
-- See NOTICE for the Cook and mathlib source attributions.
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.Pigeonhole
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde


-- Upstream reductions
-- Will Cook, Apache-2.0. Modified collection of modules for regular rates. See NOTICE.

-- ErdosProblems.Erdos243.PaperCompleteR20.CubicRateFiniteDifference
section Cook0


/-!
# Erdős 243: integer finite differences for the cubic-rate bridge

This file isolates the discrete integrality step in the proof of the paper's
cubic-rate theorem.  Once the analytic comparison with the rising-factorial
model shows that a sufficiently high finite difference tends to zero, its
integer values force it to vanish identically on a tail.
-/

noncomputable section

namespace ErdosProblems.Erdos243.PaperCompleteR20

open Filter

/-- The forward difference of an integer sequence. -/
def intForwardDiff (u : ℕ → ℤ) (n : ℕ) : ℤ := u (n + 1) - u n

/-- Iterated integer forward differences. -/
def iterIntForwardDiff : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, u => u
  | k + 1, u => intForwardDiff (iterIntForwardDiff k u)

@[simp] theorem iterIntForwardDiff_zero (u : ℕ → ℤ) :
    iterIntForwardDiff 0 u = u := rfl

@[simp] theorem iterIntForwardDiff_succ (k : ℕ) (u : ℕ → ℤ) :
    iterIntForwardDiff (k + 1) u = intForwardDiff (iterIntForwardDiff k u) := rfl

/-- An integer sequence whose real casts tend to zero is eventually zero. -/
theorem eventually_eq_zero_of_intCast_tendsto_zero
    (u : ℕ → ℤ)
    (h : Tendsto (fun n => (u n : ℝ)) atTop (nhds 0)) :
    ∀ᶠ n in atTop, u n = 0 := by
  have hlo : ∀ᶠ n in atTop, (-1 : ℝ) < (u n : ℝ) :=
    (tendsto_order.1 h).1 (-1) (by norm_num)
  have hhi : ∀ᶠ n in atTop, (u n : ℝ) < 1 :=
    (tendsto_order.1 h).2 1 (by norm_num)
  filter_upwards [hlo, hhi] with n hnlo hnhi
  have hnlo' : (-1 : ℤ) < u n := by exact_mod_cast hnlo
  have hnhi' : u n < (1 : ℤ) := by exact_mod_cast hnhi
  omega

/-- The exact integrality conclusion used after the analytic finite-difference
estimate in the cubic-rate argument. -/
theorem eventually_iterIntForwardDiff_eq_zero
    (u : ℕ → ℤ) (k : ℕ)
    (h : Tendsto (fun n => (iterIntForwardDiff k u n : ℝ)) atTop (nhds 0)) :
    ∀ᶠ n in atTop, iterIntForwardDiff k u n = 0 :=
  eventually_eq_zero_of_intCast_tendsto_zero (iterIntForwardDiff k u) h

/-- A vanishing forward difference makes an integer sequence constant on a
tail. -/
theorem eventually_constant_of_forwardDiff_eventually_zero
    (u : ℕ → ℤ) (h : ∀ᶠ n in atTop, intForwardDiff u n = 0) :
    ∃ N : ℕ, ∀ n, N ≤ n → u n = u N := by
  obtain ⟨N, hN⟩ := (eventually_atTop.1 h)
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => simp
  | succ d ih =>
      have hz := hN (N + d) (by omega)
      simp only [intForwardDiff] at hz
      have hstep : u (N + d + 1) = u (N + d) := by omega
      rw [show N + (d + 1) = N + d + 1 by omega, hstep, ih (by omega)]

/-- If the fourth integer difference tends to zero, the third difference is
constant on a tail.  This is the first exact algebraic output of the paper's
integer finite-difference extraction. -/
theorem third_difference_eventually_constant_of_fourth_tendsto_zero
    (C : ℕ → ℤ)
    (h : Tendsto (fun n => (iterIntForwardDiff 4 C n : ℝ)) atTop (nhds 0)) :
    ∃ N : ℕ, ∀ n, N ≤ n →
      iterIntForwardDiff 3 C n = iterIntForwardDiff 3 C N := by
  apply eventually_constant_of_forwardDiff_eventually_zero
  simpa [iterIntForwardDiff] using eventually_iterIntForwardDiff_eq_zero C 4 h




end ErdosProblems.Erdos243.PaperCompleteR20

end
end Cook0

-- ErdosProblems.Erdos243.PaperCompleteR20.CubicRateDifferenceLimits
section Cook1


/-!
# Erdős 243: limit transport for the cubic finite-difference extraction

The paper's analytic comparison produces a residual whose first forward
difference tends to zero.  This file proves that this is exactly enough for
the fourth difference of the integer numerator to tend to zero, because the
rising cubic has identically zero fourth difference.
-/

noncomputable section

namespace ErdosProblems.Erdos243.PaperCompleteR20

open Filter

def realForwardDiff (u : ℕ → ℝ) (n : ℕ) : ℝ := u (n + 1) - u n

def iterRealForwardDiff : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, u => u
  | k + 1, u => realForwardDiff (iterRealForwardDiff k u)

@[simp] theorem iterRealForwardDiff_zero (u : ℕ → ℝ) :
    iterRealForwardDiff 0 u = u := rfl

@[simp] theorem iterRealForwardDiff_succ (k : ℕ) (u : ℕ → ℝ) :
    iterRealForwardDiff (k + 1) u = realForwardDiff (iterRealForwardDiff k u) := rfl

theorem realForwardDiff_tendsto_zero
    {u : ℕ → ℝ} (hu : Tendsto u atTop (nhds 0)) :
    Tendsto (realForwardDiff u) atTop (nhds 0) := by
  simpa [realForwardDiff, Function.comp_def] using
    (hu.comp (tendsto_add_atTop_nat 1)).sub hu

/-- Every fixed further forward difference of a null sequence is null. -/
theorem iterRealForwardDiff_tendsto_zero
    {u : ℕ → ℝ} (hu : Tendsto u atTop (nhds 0)) :
    ∀ k : ℕ, Tendsto (iterRealForwardDiff k u) atTop (nhds 0)
  | 0 => hu
  | k + 1 => realForwardDiff_tendsto_zero (iterRealForwardDiff_tendsto_zero hu k)

theorem iterRealForwardDiff_add (k : ℕ) (u v : ℕ → ℝ) :
    iterRealForwardDiff k (fun n => u n + v n) =
      fun n => iterRealForwardDiff k u n + iterRealForwardDiff k v n := by
  induction k with
  | zero => rfl
  | succ k ih =>
      funext n
      simp only [iterRealForwardDiff_succ, realForwardDiff, ih]
      ring

theorem iterRealForwardDiff_const_mul (k : ℕ) (c : ℝ) (u : ℕ → ℝ) :
    iterRealForwardDiff k (fun n => c * u n) =
      fun n => c * iterRealForwardDiff k u n := by
  induction k with
  | zero => rfl
  | succ k ih =>
      funext n
      simp only [iterRealForwardDiff_succ, realForwardDiff, ih]
      ring

theorem iterIntForwardDiff_cast (k : ℕ) (u : ℕ → ℤ) (n : ℕ) :
    (iterIntForwardDiff k u n : ℝ) =
      iterRealForwardDiff k (fun j => (u j : ℝ)) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      simp only [iterIntForwardDiff_succ, iterRealForwardDiff_succ, intForwardDiff,
        realForwardDiff, Int.cast_sub, ih]

/-- The rising cubic used in the paper. -/
def risingCubic (n : ℕ) : ℝ := (n : ℝ) * (n + 1) * (n + 2)

theorem fourth_difference_risingCubic (n : ℕ) :
    iterRealForwardDiff 4 risingCubic n = 0 := by
  norm_num [iterRealForwardDiff, realForwardDiff, risingCubic]
  ring

/-- Exact analytic-to-discrete interface for the cubic-rate argument.  If the
integer numerator is a scalar multiple of the rising cubic plus a residual
whose first difference tends to zero, then its fourth integer difference tends
to zero after casting to `ℝ`. -/
theorem fourth_int_difference_tendsto_zero_of_cubic_residual
    (C : ℕ → ℤ) (K : ℝ) (r : ℕ → ℝ)
    (hdecomp : (fun n => (C n : ℝ)) = fun n => K * risingCubic n + r n)
    (hr : Tendsto (realForwardDiff r) atTop (nhds 0)) :
    Tendsto (fun n => (iterIntForwardDiff 4 C n : ℝ)) atTop (nhds 0) := by
  have hres : Tendsto (iterRealForwardDiff 3 (realForwardDiff r)) atTop (nhds 0) :=
    iterRealForwardDiff_tendsto_zero hr 3
  have hcubic : iterRealForwardDiff 4 (fun n => K * risingCubic n) = 0 := by
    rw [iterRealForwardDiff_const_mul]
    funext n
    simp [fourth_difference_risingCubic]
  have hfour : iterRealForwardDiff 4 (fun n => (C n : ℝ)) =
      iterRealForwardDiff 4 r := by
    rw [hdecomp, iterRealForwardDiff_add, hcubic]
    funext n
    simp
  have hrfour : Tendsto (iterRealForwardDiff 4 r) atTop (nhds 0) := by
    simpa [iterRealForwardDiff] using hres
  simpa only [iterIntForwardDiff_cast, hfour] using hrfour

/-- Combined with the integer lemma, the third difference is eventually
constant. -/
theorem cubic_residual_gives_eventually_constant_third_difference
    (C : ℕ → ℤ) (K : ℝ) (r : ℕ → ℝ)
    (hdecomp : (fun n => (C n : ℝ)) = fun n => K * risingCubic n + r n)
    (hr : Tendsto (realForwardDiff r) atTop (nhds 0)) :
    ∃ N : ℕ, ∀ n, N ≤ n →
      iterIntForwardDiff 3 C n = iterIntForwardDiff 3 C N :=
  third_difference_eventually_constant_of_fourth_tendsto_zero C
    (fourth_int_difference_tendsto_zero_of_cubic_residual C K r hdecomp hr)




end ErdosProblems.Erdos243.PaperCompleteR20

end
end Cook1

-- ErdosProblems.Erdos243.PaperCompleteR20.CubicRateResidualStep
section Cook2


/-!
# Erdős 243: the cubic-rate residual recurrence

This is the exact algebraic step between the ratio comparison and the finite
difference argument.  The additive recurrence defect and the sublinear
residual together force the first residual difference to tend to zero.
-/

noncomputable section

namespace ErdosProblems.Erdos243.PaperCompleteR20

open Filter

/-- The additive defect from the cubic model ratio `1 + 3/n`. -/
def cubicAdditiveDefect (C : ℕ → ℝ) (n : ℕ) : ℝ :=
  C (n + 1) - (1 + 3 / (n : ℝ)) * C n

theorem risingCubic_ratio (n : ℕ) (hn : 0 < n) :
    risingCubic (n + 1) = (1 + 3 / (n : ℝ)) * risingCubic n := by
  simp only [risingCubic]
  push_cast
  field_simp [hn.ne']
  ring

/-- If `C = K n(n+1)(n+2) + r`, the residual difference is the additive
ratio defect plus `3r/n`. -/
theorem realForwardDiff_residual_eq
    (C r : ℕ → ℝ) (K : ℝ)
    (hdecomp : C = fun n => K * risingCubic n + r n)
    (n : ℕ) (hn : 0 < n) :
    realForwardDiff r n = cubicAdditiveDefect C n + 3 * (r n / (n : ℝ)) := by
  have hmodel := risingCubic_ratio n hn
  simp only [realForwardDiff, cubicAdditiveDefect, hdecomp]
  rw [hmodel]
  field_simp [hn.ne']
  ring

/-- The precise residual-limit lemma used by the cubic-rate extraction. -/
theorem realForwardDiff_residual_tendsto_zero
    (C r : ℕ → ℝ) (K : ℝ)
    (hdecomp : C = fun n => K * risingCubic n + r n)
    (hdefect : Tendsto (cubicAdditiveDefect C) atTop (nhds 0))
    (hsublinear : Tendsto (fun n => r n / (n : ℝ)) atTop (nhds 0)) :
    Tendsto (realForwardDiff r) atTop (nhds 0) := by
  have hsum : Tendsto
      (fun n => cubicAdditiveDefect C n + 3 * (r n / (n : ℝ)))
      atTop (nhds 0) := by
    simpa using hdefect.add (tendsto_const_nhds.mul hsublinear)
  apply hsum.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (realForwardDiff_residual_eq C r K hdecomp n hn).symm

/-- Complete composition from the two analytic estimates to eventual
constancy of the third integer difference. -/
theorem cubic_rate_estimates_give_eventually_constant_third_difference
    (C : ℕ → ℤ) (K : ℝ) (r : ℕ → ℝ)
    (hdecomp : (fun n => (C n : ℝ)) = fun n => K * risingCubic n + r n)
    (hdefect : Tendsto (cubicAdditiveDefect (fun n => (C n : ℝ))) atTop (nhds 0))
    (hsublinear : Tendsto (fun n => r n / (n : ℝ)) atTop (nhds 0)) :
    ∃ N : ℕ, ∀ n, N ≤ n →
      iterIntForwardDiff 3 C n = iterIntForwardDiff 3 C N := by
  apply cubic_residual_gives_eventually_constant_third_difference C K r hdecomp
  exact realForwardDiff_residual_tendsto_zero (fun n => (C n : ℝ)) r K
    hdecomp hdefect hsublinear




end ErdosProblems.Erdos243.PaperCompleteR20

end
end Cook2

-- ErdosProblems.Erdos243.PaperCompleteR20.CubicRateDefect
section Cook3


/-!
# Erdős 243: from ratio little-o to additive cubic defect

The paper states the rate multiplicatively.  This file records the exact
rescaling that converts its `o(n^-3)` error into an additive error tending to
zero once the numerator has cubic size.
-/

noncomputable section

namespace ErdosProblems.Erdos243.PaperCompleteR20

open Filter

def cubicRatioError (C : ℕ → ℝ) (n : ℕ) : ℝ :=
  C (n + 1) / C n - (1 + 3 / (n : ℝ))

theorem cubicAdditiveDefect_eq_mul_ratioError
    (C : ℕ → ℝ) (n : ℕ) (hC : C n ≠ 0) :
    cubicAdditiveDefect C n = C n * cubicRatioError C n := by
  simp only [cubicAdditiveDefect, cubicRatioError]
  field_simp [hC]

theorem cubicAdditiveDefect_eq_scaled_ratioError
    (C : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (hC : C n ≠ 0) :
    cubicAdditiveDefect C n =
      (C n / (n : ℝ) ^ 3) * ((n : ℝ) ^ 3 * cubicRatioError C n) := by
  rw [cubicAdditiveDefect_eq_mul_ratioError C n hC]
  field_simp [hn.ne']

/-- Literal `o(n^-3)` ratio control, written without asymptotic notation,
times cubic-size control gives an additive recurrence defect tending to zero. -/
theorem cubicAdditiveDefect_tendsto_zero_of_ratioError
    (C : ℕ → ℝ) (K : ℝ)
    (hC : ∀ᶠ n in atTop, C n ≠ 0)
    (hcubic : Tendsto (fun n => C n / (n : ℝ) ^ 3) atTop (nhds K))
    (hratio : Tendsto
      (fun n : ℕ => (n : ℝ) ^ 3 * cubicRatioError C n) atTop (nhds 0)) :
    Tendsto (cubicAdditiveDefect C) atTop (nhds 0) := by
  have hprod : Tendsto
      (fun n => (C n / (n : ℝ) ^ 3) *
        ((n : ℝ) ^ 3 * cubicRatioError C n)) atTop (nhds 0) := by
    simpa using hcubic.mul hratio
  apply hprod.congr'
  filter_upwards [hC, eventually_gt_atTop (0 : ℕ)] with n hCn hn
  exact (cubicAdditiveDefect_eq_scaled_ratioError C n hn hCn).symm

/-- Composition through the finite-difference interface. -/
theorem cubic_ratio_and_residual_estimates_give_eventually_constant_third_difference
    (C : ℕ → ℤ) (K : ℝ) (r : ℕ → ℝ)
    (hpos : ∀ n, 0 < C n)
    (hdecomp : (fun n => (C n : ℝ)) = fun n => K * risingCubic n + r n)
    (hcubic : Tendsto (fun n => (C n : ℝ) / (n : ℝ) ^ 3) atTop (nhds K))
    (hratio : Tendsto (fun n : ℕ => (n : ℝ) ^ 3 *
      cubicRatioError (fun j => (C j : ℝ)) n) atTop (nhds 0))
    (hsublinear : Tendsto (fun n => r n / (n : ℝ)) atTop (nhds 0)) :
    ∃ N : ℕ, ∀ n, N ≤ n →
      iterIntForwardDiff 3 C n = iterIntForwardDiff 3 C N := by
  apply cubic_rate_estimates_give_eventually_constant_third_difference C K r hdecomp
  · apply cubicAdditiveDefect_tendsto_zero_of_ratioError (fun n => (C n : ℝ)) K
    · filter_upwards [] with n
      exact_mod_cast (ne_of_gt (hpos n))
    · exact hcubic
    · exact hratio
  · exact hsublinear




end ErdosProblems.Erdos243.PaperCompleteR20

end
end Cook3

-- ErdosProblems.Erdos243.PaperCompleteR20.CubicRateNormalisation
section Cook4


/-!
# Erdős 243: normalised cubic comparison

The remaining product-comparison estimate naturally says that the quotient by
the rising cubic converges to its limit with error `o(n^-2)`.  This file proves
that this single estimate supplies both normalisations required downstream.
-/

noncomputable section

namespace ErdosProblems.Erdos243.PaperCompleteR20

open Filter

def normalisedCubicError (C : ℕ → ℝ) (K : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * (C n / risingCubic n - K)

theorem risingCubic_div_cube_tendsto_one :
    Tendsto (fun n : ℕ => risingCubic n / (n : ℝ) ^ 3) atTop (nhds 1) := by
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hprod : Tendsto
      (fun n : ℕ => (1 + ((n : ℝ))⁻¹) * (1 + 2 * ((n : ℝ))⁻¹))
      atTop (nhds 1) := by
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) :=
      tendsto_const_nhds
    have htwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (nhds 2) :=
      tendsto_const_nhds
    simpa using (hone.add hinv).mul (hone.add (htwo.mul hinv))
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [risingCubic]
  push_cast
  field_simp [hn.ne']

theorem quotient_error_tendsto_zero_of_normalisedCubicError
    (C : ℕ → ℝ) (K : ℝ)
    (herror : Tendsto (normalisedCubicError C K) atTop (nhds 0)) :
    Tendsto (fun n => C n / risingCubic n - K) atTop (nhds 0) := by
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) atTop (nhds 0) := by
    have hbase : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [inv_pow] using hbase.pow 2
  have hprod : Tendsto
      (fun n => normalisedCubicError C K n * ((n : ℝ) ^ 2)⁻¹)
      atTop (nhds 0) := by
    simpa using herror.mul hinv
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [normalisedCubicError]
  field_simp [hn.ne']

/-- The normalised quotient estimate implies cubic-size convergence. -/
theorem cubic_size_tendsto_of_normalisedCubicError
    (C : ℕ → ℝ) (K : ℝ)
    (herror : Tendsto (normalisedCubicError C K) atTop (nhds 0)) :
    Tendsto (fun n => C n / (n : ℝ) ^ 3) atTop (nhds K) := by
  have hquot : Tendsto (fun n => C n / risingCubic n) atTop (nhds K) := by
    simpa only [sub_add_cancel, zero_add] using
      (quotient_error_tendsto_zero_of_normalisedCubicError C K herror).add_const K
  have hprod : Tendsto
      (fun n => C n / risingCubic n * (risingCubic n / (n : ℝ) ^ 3))
      atTop (nhds K) := by
    simpa using hquot.mul risingCubic_div_cube_tendsto_one
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [risingCubic]
  push_cast
  field_simp [hn.ne']

/-- The same estimate makes the residual sublinear. -/
theorem cubic_residual_sublinear_of_normalisedCubicError
    (C r : ℕ → ℝ) (K : ℝ)
    (hdecomp : C = fun n => K * risingCubic n + r n)
    (herror : Tendsto (normalisedCubicError C K) atTop (nhds 0)) :
    Tendsto (fun n => r n / (n : ℝ)) atTop (nhds 0) := by
  have hprod : Tendsto
      (fun n => normalisedCubicError C K n *
        (risingCubic n / (n : ℝ) ^ 3)) atTop (nhds 0) := by
    simpa using herror.mul risingCubic_div_cube_tendsto_one
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [normalisedCubicError, hdecomp]
  field_simp [risingCubic, hn.ne']
  ring




end ErdosProblems.Erdos243.PaperCompleteR20

end
end Cook4

-- ErdosProblems.Erdos243.PaperCompleteR20.CubicRateQuotientIncrement
section Cook5


/-!
# Erdős 243: quotient increments at the cubic rate
-/

noncomputable section

namespace ErdosProblems.Erdos243.PaperCompleteR20

open Filter

def cubicQuotient (C : ℕ → ℝ) (n : ℕ) : ℝ := C n / risingCubic n

theorem cubicQuotient_increment_eq
    (C : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (hC : C n ≠ 0) :
    cubicQuotient C (n + 1) - cubicQuotient C n =
      cubicQuotient C n * cubicRatioError C n /
        (1 + 3 / (n : ℝ)) := by
  have hmodel := risingCubic_ratio n hn
  simp only [cubicQuotient, cubicRatioError]
  rw [hmodel]
  field_simp [risingCubic, hn.ne', hC]

theorem cubic_model_ratio_tendsto_one :
    Tendsto (fun n : ℕ => 1 + 3 / (n : ℝ)) atTop (nhds 1) := by
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa [div_eq_mul_inv] using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)

/-- Once the normalised quotient is bounded, the literal cubic little-o ratio
error gives an `o(n^-3)` quotient increment. -/
theorem cubicQuotient_increment_scaled_tendsto_zero
    (C : ℕ → ℝ)
    (hC : ∀ᶠ n in atTop, C n ≠ 0)
    (hbounded : ∃ M : ℝ, ∀ᶠ n in atTop, |cubicQuotient C n| ≤ M)
    (hratio : Tendsto
      (fun n : ℕ => (n : ℝ) ^ 3 * cubicRatioError C n) atTop (nhds 0)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 3 *
      (cubicQuotient C (n + 1) - cubicQuotient C n)) atTop (nhds 0) := by
  obtain ⟨M, hM⟩ := hbounded
  have hqmul : Tendsto
      (fun n : ℕ => cubicQuotient C n * ((n : ℝ) ^ 3 * cubicRatioError C n))
      atTop (nhds 0) := by
    apply isBoundedUnder_le_mul_tendsto_zero
    exact ⟨M, by simpa [Function.comp_def, Real.norm_eq_abs] using hM⟩
    exact hratio
  have hmodelInv : Tendsto (fun n : ℕ => (1 + 3 / (n : ℝ))⁻¹)
      atTop (nhds 1) := by
    simpa using cubic_model_ratio_tendsto_one.inv₀ (by norm_num)
  have hprod := hqmul.mul hmodelInv
  simp only [zero_mul] at hprod
  apply hprod.congr'
  filter_upwards [hC, eventually_gt_atTop (0 : ℕ)] with n hCn hn
  rw [cubicQuotient_increment_eq C n hn hCn]
  field_simp [show (1 + 3 / (n : ℝ)) ≠ 0 by positivity]



end ErdosProblems.Erdos243.PaperCompleteR20

end
end Cook5

-- ErdosProblems.Erdos243.PaperCompleteR20.CubicRateQuotientBounded
section Cook6




/-!
# Erdős 243: boundedness of the cubic quotient

The literal `o(n⁻³)` relative error is summable.  Iterating the exact quotient
recurrence therefore expresses the quotient as a fixed initial value times a
convergent infinite-product prefix, which is eventually bounded.
-/

noncomputable section

namespace ErdosProblems.Erdos243.PaperCompleteR20

open Filter Finset

def cubicRelativeError (C : ℕ → ℝ) (n : ℕ) : ℝ :=
  cubicRatioError C n / (1 + 3 / (n : ℝ))

theorem cubicQuotient_succ_eq_mul_relativeError
    (C : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (hC : C n ≠ 0) :
    cubicQuotient C (n + 1) =
      cubicQuotient C n * (1 + cubicRelativeError C n) := by
  rw [show cubicQuotient C (n + 1) =
      cubicQuotient C n +
        cubicQuotient C n * cubicRatioError C n / (1 + 3 / (n : ℝ)) by
    linarith [cubicQuotient_increment_eq C n hn hC]]
  simp only [cubicRelativeError]
  ring

theorem summable_cubicRatioError_of_scaled_tendsto_zero
    (C : ℕ → ℝ)
    (hratio : Tendsto
      (fun n : ℕ => (n : ℝ) ^ 3 * cubicRatioError C n) atTop (nhds 0)) :
    Summable (cubicRatioError C) := by
  have hone : ∀ᶠ n : ℕ in atTop,
      |(n : ℝ) ^ 3 * cubicRatioError C n| ≤ 1 := by
    exact ((tendsto_order.1 hratio.abs).2 1 (by norm_num)).mono
      (fun _ hn => le_of_lt hn)
  have hbound : ∀ᶠ n : ℕ in atTop,
      ‖cubicRatioError C n‖ ≤ 1 / (n : ℝ) ^ 3 := by
    filter_upwards [hone, eventually_gt_atTop (0 : ℕ)] with n hn hn0
    have hn0r : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [Real.norm_eq_abs]
    calc
      |cubicRatioError C n| =
          |(n : ℝ) ^ 3 * cubicRatioError C n| / (n : ℝ) ^ 3 := by
            rw [abs_mul, abs_of_pos (pow_pos hn0r 3)]
            field_simp
      _ ≤ 1 / (n : ℝ) ^ 3 :=
        div_le_div_of_nonneg_right hn (pow_nonneg hn0r.le 3)
  exact Summable.of_norm_bounded_eventually_nat
    (Real.summable_one_div_nat_pow.mpr (by omega : 1 < 3)) hbound

theorem summable_cubicRelativeError_of_scaled_tendsto_zero
    (C : ℕ → ℝ)
    (hratio : Tendsto
      (fun n : ℕ => (n : ℝ) ^ 3 * cubicRatioError C n) atTop (nhds 0)) :
    Summable (cubicRelativeError C) := by
  have hs := summable_cubicRatioError_of_scaled_tendsto_zero C hratio
  exact hs.norm.of_norm_bounded fun n : ℕ => by
    have hden : (1 : ℝ) ≤ 1 + 3 / (n : ℝ) := le_add_of_nonneg_right (by positivity)
    simp only [cubicRelativeError, norm_div, Real.norm_eq_abs,
      abs_of_nonneg (zero_le_one.trans hden)]
    exact div_le_self (abs_nonneg _) hden

/-- The boundedness input used by `cubicQuotient_increment_scaled_tendsto_zero`
is itself a consequence of the literal ratio error. -/
theorem cubicQuotient_eventually_bounded_of_ratio_error
    (C : ℕ → ℝ)
    (hC : ∀ᶠ n in atTop, C n ≠ 0)
    (hratio : Tendsto
      (fun n : ℕ => (n : ℝ) ^ 3 * cubicRatioError C n) atTop (nhds 0)) :
    ∃ M : ℝ, ∀ᶠ n in atTop, |cubicQuotient C n| ≤ M := by
  have hrel := summable_cubicRelativeError_of_scaled_tendsto_zero C hratio
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hC.and (eventually_gt_atTop (0 : ℕ)))
  have hiter : ∀ k : ℕ,
      cubicQuotient C (N + k) = cubicQuotient C N *
        ∏ i ∈ range k, (1 + cubicRelativeError C (N + i)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hNk := hN (N + k) (Nat.le_add_right N k)
        rw [show N + (k + 1) = (N + k) + 1 by omega,
          cubicQuotient_succ_eq_mul_relativeError C (N + k) hNk.2 hNk.1,
          ih, Finset.prod_range_succ]
        ring
  have hmulShift : Multipliable (fun k => 1 + cubicRelativeError C (N + k)) := by
    exact Real.multipliable_one_add_of_summable
      (hrel.comp_injective (i := fun k : ℕ => N + k)
        (fun _ _ h => Nat.add_left_cancel h))
  have hprod : Tendsto
      (fun k : ℕ => ∏ i ∈ range k, (1 + cubicRelativeError C (N + i)))
      atTop (nhds (∏' i : ℕ, (1 + cubicRelativeError C (N + i)))) :=
    (hmulShift.hasProd_iff_tendsto_nat).1 hmulShift.hasProd
  have hquotShift : Tendsto (fun k => cubicQuotient C (N + k)) atTop
      (nhds (cubicQuotient C N *
        ∏' i : ℕ, (1 + cubicRelativeError C (N + i)))) := by
    apply (hprod.const_mul (cubicQuotient C N)).congr'
    exact Eventually.of_forall fun k => (hiter k).symm
  rcases hquotShift.abs.isBoundedUnder_le with ⟨M, hM⟩
  obtain ⟨K, hK⟩ := eventually_atTop.1 hM
  refine ⟨M, eventually_atTop.2 ⟨N + K, fun n hn => ?_⟩⟩
  have hnN : N ≤ n := le_trans (Nat.le_add_right N K) hn
  have hk : K ≤ n - N := by omega
  simpa [Nat.add_sub_of_le hnN] using hK (n - N) hk



end ErdosProblems.Erdos243.PaperCompleteR20

end
end Cook6

-- ErdosProblems.Erdos243.PaperCompleteR20.CubicRateSummableTail
section Cook7



/-!
# Erdős 243: summing a cubic-rate increment

An increment which is `o(n⁻³)` has a convergent primitive whose tail is
`o(n⁻²)`.  This is the quantitative summation step needed for the literal
ratio error in the paper.
-/

noncomputable section

namespace ErdosProblems.Erdos243.PaperCompleteR20

open Filter Finset

/-- The elementary telescoping majorant for the tail of the cubic p-series. -/
theorem tsum_one_div_cube_nat_add_le (n : ℕ) (hn : 2 ≤ n) :
    (∑' k : ℕ, 1 / ((n + k : ℕ) : ℝ) ^ 3) ≤ 1 / (n : ℝ) ^ 2 := by
  let u : ℕ → ℝ := fun k => 1 / ((n + k : ℕ) : ℝ) ^ 2
  have hu_nonneg : ∀ k, 0 ≤ u k - u (k + 1) := by
    intro k
    dsimp [u]
    have hpos : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < n + k by omega)
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le (sq_pos_of_pos hpos)
    gcongr <;> norm_num
  have hu_zero : Tendsto u atTop (nhds 0) := by
    have hbase : Tendsto (fun k : ℕ => (((n + k : ℕ) : ℝ))⁻¹) atTop (nhds 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp
        (by simpa [Nat.add_comm] using tendsto_add_atTop_nat n)
    simpa [u, one_div, inv_pow] using hbase.pow 2
  have htel : HasSum (fun k => u k - u (k + 1)) (1 / (n : ℝ) ^ 2) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hu_nonneg]
    have hlim : Tendsto (fun N => u 0 - u N) atTop (nhds (u 0)) := by
      simpa using tendsto_const_nhds.sub hu_zero
    simpa only [Finset.sum_range_sub', u, Nat.add_zero] using hlim
  have hcub : Summable (fun k : ℕ => 1 / ((n + k : ℕ) : ℝ) ^ 3) := by
    exact (Real.summable_one_div_nat_pow.mpr (by omega : 1 < 3)).comp_injective
      (i := fun k : ℕ => n + k) (fun _ _ h => Nat.add_left_cancel h)
  rw [← htel.tsum_eq]
  refine Summable.tsum_le_tsum (fun k => ?_) hcub htel.summable
  dsimp [u]
  push_cast
  have ha : (2 : ℝ) ≤ n + k := by exact_mod_cast le_trans hn (Nat.le_add_right n k)
  have ha0 : (0 : ℝ) < n + k := lt_of_lt_of_le (by norm_num) ha
  have ha1 : (0 : ℝ) < n + (k + 1) := by positivity
  field_simp
  nlinarith [sq_nonneg ((n + k : ℝ) - 1)]

/-- Quantitative summation of a literal cubic-rate little-o increment. -/
theorem exists_limit_with_square_scaled_tail
    (x : ℕ → ℝ)
    (hincr : Tendsto
      (fun n : ℕ => (n : ℝ) ^ 3 * (x (n + 1) - x n)) atTop (nhds 0)) :
    ∃ K : ℝ, Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (x n - K)) atTop (nhds 0) := by
  have hone : ∀ᶠ n : ℕ in atTop,
      |(n : ℝ) ^ 3 * (x (n + 1) - x n)| ≤ 1 := by
    have habs := hincr.abs
    exact ((tendsto_order.1 habs).2 1 (by norm_num)).mono (fun _ hn => le_of_lt hn)
  have hdist : ∀ᶠ n : ℕ in atTop,
      dist (x n) (x (n + 1)) ≤ 1 / (n : ℝ) ^ 3 := by
    filter_upwards [hone, eventually_gt_atTop (0 : ℕ)] with n hn hn0
    rw [Real.dist_eq]
    have hn0r : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [abs_sub_comm]
    calc
      |x (n + 1) - x n| =
          |(n : ℝ) ^ 3 * (x (n + 1) - x n)| / (n : ℝ) ^ 3 := by
            rw [abs_mul, abs_of_pos (pow_pos hn0r 3)]
            field_simp
      _ ≤ 1 / (n : ℝ) ^ 3 := div_le_div_of_nonneg_right hn (pow_nonneg hn0r.le 3)
  have hcube : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  have hsumdist : Summable (fun n : ℕ => dist (x n) (x (n + 1))) :=
    Summable.of_norm_bounded_eventually_nat hcube (by
      filter_upwards [hdist] with n hn
      simpa [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] using hn)
  obtain ⟨K, hK⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsumdist)
  refine ⟨K, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  have heps : ∀ᶠ n : ℕ in atTop,
      |(n : ℝ) ^ 3 * (x (n + 1) - x n)| < (ε / 2) := by
    simpa [Real.dist_eq] using (Metric.tendsto_atTop.1 hincr (ε / 2) (half_pos hε))
  obtain ⟨N, hN⟩ := eventually_atTop.1 heps
  refine ⟨max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hpoint : ∀ m : ℕ,
      dist (x (n + m)) (x (n + m + 1)) ≤ (ε / 2) / ((n + m : ℕ) : ℝ) ^ 3 := by
    intro m
    have hmN : N ≤ n + m := le_trans hnN (Nat.le_add_right n m)
    have hmpos : (0 : ℝ) < ((n + m : ℕ) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by omega : 0 < 2) (le_trans hn2 (Nat.le_add_right n m))
    have hm := le_of_lt (hN _ hmN)
    rw [Real.dist_eq, abs_sub_comm]
    calc
      |x (n + m + 1) - x (n + m)| =
          |((n + m : ℕ) : ℝ) ^ 3 * (x (n + m + 1) - x (n + m))| /
            ((n + m : ℕ) : ℝ) ^ 3 := by
              rw [abs_mul, abs_of_pos (pow_pos hmpos 3)]
              field_simp
      _ ≤ (ε / 2) / ((n + m : ℕ) : ℝ) ^ 3 :=
        div_le_div_of_nonneg_right hm (pow_nonneg hmpos.le 3)
  have htaildist : dist (x n) K ≤
      ∑' m : ℕ, dist (x (n + m)) (x (n + m + 1)) :=
    dist_le_tsum_dist_of_tendsto hsumdist hK n
  have htailmajor :
      (∑' m : ℕ, dist (x (n + m)) (x (n + m + 1))) ≤
        (ε / 2) * (1 / (n : ℝ) ^ 2) := by
    calc
      _ ≤ ∑' m : ℕ, (ε / 2) / ((n + m : ℕ) : ℝ) ^ 3 :=
        Summable.tsum_le_tsum hpoint
          (hsumdist.comp_injective (i := fun m : ℕ => n + m)
            (fun _ _ h => Nat.add_left_cancel h))
          (by
            simpa only [Function.comp_def, div_eq_mul_inv, one_mul] using
              (hcube.comp_injective (i := fun m : ℕ => n + m)
                (fun _ _ h => Nat.add_left_cancel h)).mul_left (ε / 2))
      _ = (ε / 2) * (∑' m : ℕ, 1 / ((n + m : ℕ) : ℝ) ^ 3) := by
        simp only [div_eq_mul_inv, one_mul]
        rw [tsum_mul_left]
      _ ≤ (ε / 2) * (1 / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (tsum_one_div_cube_nat_add_le n hn2) (half_pos hε).le
  rw [Real.dist_eq] at htaildist
  rw [Real.dist_eq]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by omega : 0 < 2) hn2
  calc
    |(n : ℝ) ^ 2 * (x n - K) - 0| = (n : ℝ) ^ 2 * |x n - K| := by
      rw [sub_zero, abs_mul, abs_of_nonneg (pow_nonneg hnpos.le 2)]
    _ ≤ (n : ℝ) ^ 2 * ((ε / 2) * (1 / (n : ℝ) ^ 2)) := by
      gcongr
      exact htaildist.trans htailmajor
    _ = (ε / 2) := by field_simp
    _ < ε := half_lt_self hε

/-- The literal ratio error supplies the paper's normalised cubic error once
the quotient increment theorem has supplied its cubic-rate increment. -/
theorem normalisedCubicError_tendsto_zero_of_quotient_increment
    (C : ℕ → ℝ)
    (hincr : Tendsto (fun n : ℕ => (n : ℝ) ^ 3 *
      (cubicQuotient C (n + 1) - cubicQuotient C n)) atTop (nhds 0)) :
    ∃ K : ℝ, Tendsto (normalisedCubicError C K) atTop (nhds 0) := by
  simpa [normalisedCubicError, cubicQuotient] using
    exists_limit_with_square_scaled_tail (cubicQuotient C) hincr




end ErdosProblems.Erdos243.PaperCompleteR20

end
end Cook7

-- ErdosProblems.Erdos243.PaperCompleteR20.CubicRateProductAsymptotic
section Cook8



/-!
# Erdős 243: the literal cubic product asymptotic

This module closes the analytic producer.  It starts with the paper's literal
scaled ratio error, proves the quotient bounded through the convergent product,
then sums the resulting quotient increments to the `o(n⁻²)` tail estimate.
-/

noncomputable section

namespace ErdosProblems.Erdos243.PaperCompleteR20

open Filter

theorem normalisedCubicError_of_literal_ratio_error
    (C : ℕ → ℝ)
    (hC : ∀ᶠ n in atTop, C n ≠ 0)
    (hratio : Tendsto
      (fun n : ℕ => (n : ℝ) ^ 3 * cubicRatioError C n) atTop (nhds 0)) :
    ∃ K : ℝ, Tendsto (normalisedCubicError C K) atTop (nhds 0) := by
  have hbounded := cubicQuotient_eventually_bounded_of_ratio_error C hC hratio
  have hincr := cubicQuotient_increment_scaled_tendsto_zero C hC hbounded hratio
  exact normalisedCubicError_tendsto_zero_of_quotient_increment C hincr

theorem cubic_size_and_residual_of_literal_ratio_error
    (C : ℕ → ℝ)
    (hC : ∀ᶠ n in atTop, C n ≠ 0)
    (hratio : Tendsto
      (fun n : ℕ => (n : ℝ) ^ 3 * cubicRatioError C n) atTop (nhds 0)) :
    ∃ K : ℝ, ∃ r : ℕ → ℝ,
      C = (fun n : ℕ => K * risingCubic n + r n) ∧
      Tendsto (fun n : ℕ => C n / (n : ℝ) ^ 3) atTop (nhds K) ∧
      Tendsto (fun n : ℕ => r n / (n : ℝ)) atTop (nhds 0) := by
  obtain ⟨K, hK⟩ := normalisedCubicError_of_literal_ratio_error C hC hratio
  let r : ℕ → ℝ := fun n : ℕ => C n - K * risingCubic n
  have hdecomp : C = fun n : ℕ => K * risingCubic n + r n := by
    funext n
    simp [r]
  exact ⟨K, r, hdecomp,
    cubic_size_tendsto_of_normalisedCubicError C K hK,
    cubic_residual_sublinear_of_normalisedCubicError C r K hdecomp hK⟩




end ErdosProblems.Erdos243.PaperCompleteR20

end
end Cook8

-- ErdosProblems.Erdos243.PaperCompleteR20.CubicRateProductEndpoint
section Cook9


/-!
# Erdős 243: the integer endpoint of the cubic-rate argument

The literal multiplicative little-o hypothesis now reaches the discrete
conclusion directly: the third integer forward difference is eventually
constant.  All analytic limit and residual data are produced internally.
-/

noncomputable section

namespace ErdosProblems.Erdos243.PaperCompleteR20

open Filter

theorem literal_ratio_error_gives_eventually_constant_third_difference
    (C : ℕ → ℤ)
    (hpos : ∀ n, 0 < C n)
    (hratio : Tendsto (fun n : ℕ => (n : ℝ) ^ 3 *
      cubicRatioError (fun j => (C j : ℝ)) n) atTop (nhds 0)) :
    ∃ N : ℕ, ∀ n, N ≤ n →
      iterIntForwardDiff 3 C n = iterIntForwardDiff 3 C N := by
  have hC : ∀ᶠ n in atTop, (C n : ℝ) ≠ 0 := by
    filter_upwards [] with n
    exact_mod_cast (ne_of_gt (hpos n))
  obtain ⟨K, r, hdecomp, hcubic, hsublinear⟩ :=
    cubic_size_and_residual_of_literal_ratio_error
      (fun n : ℕ => (C n : ℝ)) hC hratio
  exact cubic_ratio_and_residual_estimates_give_eventually_constant_third_difference
    C K r hpos hdecomp hcubic hratio hsublinear



end ErdosProblems.Erdos243.PaperCompleteR20

end
end Cook9

-- ErdosProblems.Erdos243.PaperCompleteR20.CubicRateResidualConstant
section Cook10


/-!
# Erdős 243: exact eventual cubic profile

Once the integer third difference is constant, the residual's third
difference is constant as well.  Every positive-order difference of the
residual tends to zero, so descending through the differences makes the
residual itself eventually constant.
-/

noncomputable section

namespace ErdosProblems.Erdos243.PaperCompleteR20

open Filter

theorem third_difference_risingCubic (n : ℕ) :
    iterRealForwardDiff 3 risingCubic n = 6 := by
  simp [iterRealForwardDiff, realForwardDiff, risingCubic]
  ring

theorem eventually_zero_of_tendsto_zero_of_forwardDiff_eventually_zero
    (u : ℕ → ℝ)
    (hu : Tendsto u atTop (nhds 0))
    (hdiff : ∀ᶠ n in atTop, realForwardDiff u n = 0) :
    ∀ᶠ n in atTop, u n = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hdiff
  have hconst : ∀ n, N ≤ n → u n = u N := by
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction d with
    | zero => simp
    | succ d ih =>
        have hz := hN (N + d) (by omega)
        simp only [realForwardDiff] at hz
        have hstep : u (N + d + 1) = u (N + d) := by linarith
        rw [show N + (d + 1) = N + d + 1 by omega, hstep, ih (by omega)]
  have hconstT : Tendsto (fun _ : ℕ => u N) atTop (nhds 0) := by
    apply hu.congr'
    exact eventually_atTop.2 ⟨N, fun n hn => hconst n hn⟩
  have huN : u N = 0 := tendsto_nhds_unique tendsto_const_nhds hconstT
  exact eventually_atTop.2 ⟨N, fun n hn => (hconst n hn).trans huN⟩

/-- A sublinear residual in an integer cubic decomposition is exactly
constant on a tail once the third integer difference is constant. -/
theorem cubic_residual_eventually_constant
    (C : ℕ → ℤ) (K : ℝ) (r : ℕ → ℝ) (N : ℕ)
    (hdecomp : (fun n : ℕ => (C n : ℝ)) = fun n : ℕ => K * risingCubic n + r n)
    (hr : Tendsto (realForwardDiff r) atTop (nhds 0))
    (hthird : ∀ n, N ≤ n →
      iterIntForwardDiff 3 C n = iterIntForwardDiff 3 C N) :
    ∃ N' : ℕ, ∀ n, N' ≤ n → r n = r N' := by
  let c : ℝ := (iterIntForwardDiff 3 C N : ℤ) - 6 * K
  have hthirdR : ∀ᶠ n in atTop, iterRealForwardDiff 3 r n = c := by
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    have hsplit : iterRealForwardDiff 3 (fun j => (C j : ℝ)) n =
        K * 6 + iterRealForwardDiff 3 r n := by
      rw [hdecomp, iterRealForwardDiff_add, iterRealForwardDiff_const_mul]
      simp only [third_difference_risingCubic]
    rw [← iterIntForwardDiff_cast] at hsplit
    rw [hthird n hn] at hsplit
    change iterRealForwardDiff 3 r n = (iterIntForwardDiff 3 C N : ℝ) - 6 * K
    linarith
  have hthirdZero : Tendsto (iterRealForwardDiff 3 r) atTop (nhds 0) := by
    simpa [iterRealForwardDiff] using iterRealForwardDiff_tendsto_zero hr 2
  have hcT : Tendsto (fun _ : ℕ => c) atTop (nhds 0) :=
    hthirdZero.congr' hthirdR
  have hc : c = 0 := tendsto_nhds_unique tendsto_const_nhds hcT
  have hz3 : ∀ᶠ n in atTop, iterRealForwardDiff 3 r n = 0 := by
    filter_upwards [hthirdR] with n hn
    exact hn.trans hc
  have hdiff2 : ∀ᶠ n in atTop,
      realForwardDiff (iterRealForwardDiff 2 r) n = 0 := by
    simpa [iterRealForwardDiff] using hz3
  have hlim2 : Tendsto (iterRealForwardDiff 2 r) atTop (nhds 0) := by
    simpa [iterRealForwardDiff] using iterRealForwardDiff_tendsto_zero hr 1
  have hz2 := eventually_zero_of_tendsto_zero_of_forwardDiff_eventually_zero
    (iterRealForwardDiff 2 r) hlim2 hdiff2
  have hdiff1 : ∀ᶠ n in atTop,
      realForwardDiff (realForwardDiff r) n = 0 := by
    simpa [iterRealForwardDiff] using hz2
  have hz1 := eventually_zero_of_tendsto_zero_of_forwardDiff_eventually_zero
    (realForwardDiff r) hr hdiff1
  obtain ⟨N', hN'⟩ := eventually_atTop.1 hz1
  refine ⟨N', ?_⟩
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => simp
  | succ d ih =>
      have hz := hN' (N' + d) (by omega)
      simp only [realForwardDiff] at hz
      have hstep : r (N' + d + 1) = r (N' + d) := by linarith
      rw [show N' + (d + 1) = N' + d + 1 by omega, hstep, ih (by omega)]

theorem literal_ratio_error_gives_exact_eventual_cubic
    (C : ℕ → ℤ)
    (hpos : ∀ n, 0 < C n)
    (hratio : Tendsto (fun n : ℕ => (n : ℝ) ^ 3 *
      cubicRatioError (fun j => (C j : ℝ)) n) atTop (nhds 0)) :
    ∃ K B : ℝ, ∃ N : ℕ, ∀ n, N ≤ n →
      (C n : ℝ) = K * risingCubic n + B := by
  have hC : ∀ᶠ n in atTop, (C n : ℝ) ≠ 0 := by
    filter_upwards [] with n
    exact_mod_cast (ne_of_gt (hpos n))
  obtain ⟨K, r, hdecomp, hcubic, hsublinear⟩ :=
    cubic_size_and_residual_of_literal_ratio_error
      (fun n : ℕ => (C n : ℝ)) hC hratio
  have hdefect := cubicAdditiveDefect_tendsto_zero_of_ratioError
    (fun n : ℕ => (C n : ℝ)) K hC hcubic hratio
  have hr := realForwardDiff_residual_tendsto_zero
    (fun n : ℕ => (C n : ℝ)) r K hdecomp hdefect hsublinear
  obtain ⟨N, hthird⟩ :=
    literal_ratio_error_gives_eventually_constant_third_difference C hpos hratio
  obtain ⟨N', hconst⟩ := cubic_residual_eventually_constant
    C K r N hdecomp hr hthird
  exact ⟨K, r N', N', fun n hn => by
    simpa only [hconst n hn] using congrFun hdecomp n⟩




end ErdosProblems.Erdos243.PaperCompleteR20

end
end Cook10

-- ErdosProblems.Erdos243.PaperCompleteR20.CubicRateRationalProfile
section Cook11


/-!
# Erdős 243: rational coefficients of the eventual cubic
-/

noncomputable section

namespace ErdosProblems.Erdos243.PaperCompleteR20

open Filter

/-- An integer sequence which agrees eventually with a real rising cubic has
rational leading and constant coefficients. -/
theorem rational_coefficients_of_eventual_cubic
    (C : ℕ → ℤ) (K B : ℝ) (N : ℕ)
    (hprofile : ∀ n, N ≤ n → (C n : ℝ) = K * risingCubic n + B) :
    ∃ A D : ℚ, ∀ n, N ≤ n →
      (C n : ℝ) = (A : ℝ) * risingCubic n + (D : ℝ) := by
  have h0 := hprofile N (le_rfl)
  have h1 := hprofile (N + 1) (by omega)
  have h2 := hprofile (N + 2) (by omega)
  have h3 := hprofile (N + 3) (by omega)
  let m : ℤ := iterIntForwardDiff 3 C N
  have hm : (m : ℝ) = 6 * K := by
    dsimp [m]
    simp only [iterIntForwardDiff, intForwardDiff, Int.cast_sub]
    simp [risingCubic] at h0 h1 h2 h3
    push_cast
    linear_combination h3 - 3 * h2 + 3 * h1 - h0
  let A : ℚ := (m : ℚ) / 6
  have hA : (A : ℝ) = K := by
    dsimp [A]
    push_cast
    linarith
  let D : ℚ := (C N : ℚ) - A *
    (N : ℚ) * ((N : ℚ) + 1) * ((N : ℚ) + 2)
  have hD : (D : ℝ) = B := by
    dsimp [D]
    push_cast
    rw [hA]
    simp [risingCubic] at h0 ⊢
    linarith
  exact ⟨A, D, fun n hn => by rw [hprofile n hn, hA, hD]⟩

theorem literal_ratio_error_gives_rational_eventual_cubic
    (C : ℕ → ℤ)
    (hpos : ∀ n, 0 < C n)
    (hratio : Tendsto (fun n : ℕ => (n : ℝ) ^ 3 *
      cubicRatioError (fun j => (C j : ℝ)) n) atTop (nhds 0)) :
    ∃ A D : ℚ, ∃ N : ℕ, ∀ n, N ≤ n →
      (C n : ℝ) = (A : ℝ) * risingCubic n + (D : ℝ) := by
  obtain ⟨K, B, N, hprofile⟩ :=
    literal_ratio_error_gives_exact_eventual_cubic C hpos hratio
  obtain ⟨A, D, hAD⟩ := rational_coefficients_of_eventual_cubic
    C K B N hprofile
  exact ⟨A, D, N, hAD⟩




end ErdosProblems.Erdos243.PaperCompleteR20

end
end Cook11

-- ErdosProblems.Erdos243.PaperCompleteR20.CubicRatePositiveRationalProfile
section Cook12


/-!
# Erdős 243: positivity of the rational cubic coefficient

The eventual cubic obtained from the literal ratio estimate has a nonnegative
leading coefficient because the original sequence is positive.  Vanishing of
that coefficient would make the sequence eventually constant, contradicting
the same literal ratio estimate at scale `n^3`.
-/

noncomputable section

namespace ErdosProblems.Erdos243.PaperCompleteR20

open Filter

theorem leading_coefficient_pos_of_exact_eventual_cubic
    (C : ℕ → ℤ) (K B : ℝ) (N : ℕ)
    (hpos : ∀ n, 0 < C n)
    (hprofile : ∀ n, N ≤ n → (C n : ℝ) = K * risingCubic n + B)
    (hratio : Tendsto (fun n : ℕ => (n : ℝ) ^ 3 *
      cubicRatioError (fun j => (C j : ℝ)) n) atTop (nhds 0)) :
    0 < K := by
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) ^ 3)⁻¹) atTop (nhds 0) := by
    have hbase : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [inv_pow] using hbase.pow 3
  have hcubic : Tendsto (fun n : ℕ => (C n : ℝ) / (n : ℝ) ^ 3)
      atTop (nhds K) := by
    have hmodel : Tendsto
        (fun n : ℕ => K * (risingCubic n / (n : ℝ) ^ 3) +
          B * ((n : ℝ) ^ 3)⁻¹) atTop (nhds K) := by
      convert (tendsto_const_nhds.mul risingCubic_div_cube_tendsto_one).add
        (tendsto_const_nhds.mul hinv) using 1 <;> ring
    apply hmodel.congr'
    filter_upwards [eventually_atTop.2 ⟨N, fun n hn => hprofile n hn⟩,
      eventually_gt_atTop (0 : ℕ)] with n hn hnpos
    rw [hn]
    field_simp [hnpos.ne'] <;> ring
  have hKnonneg : 0 ≤ K := by
    apply ge_of_tendsto hcubic
    filter_upwards [] with n
    exact div_nonneg (by exact_mod_cast (le_of_lt (hpos n))) (by positivity)
  have hKne : K ≠ 0 := by
    intro hKzero
    have hsmall : ∀ᶠ n : ℕ in atTop,
        dist ((n : ℝ) ^ 3 * cubicRatioError (fun j => (C j : ℝ)) n) 0 < 1 :=
      (Metric.tendsto_nhds.1 hratio) 1 zero_lt_one
    obtain ⟨M, hM⟩ := eventually_atTop.1 hsmall
    let n := max (max N M) 1
    have hnN : N ≤ n := by simp [n]
    have hnM : M ≤ n := by simp [n]
    have hnpos : 0 < n := by simp [n]
    have hn1N : N ≤ n + 1 := by omega
    have hn := hprofile n hnN
    have hn1 := hprofile (n + 1) hn1N
    rw [hKzero, zero_mul, zero_add] at hn hn1
    have hCn : (C n : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (hpos n))
    have hB : B ≠ 0 := by
      rw [← hn]
      exact hCn
    have hbad := hM n hnM
    have herr : (n : ℝ) ^ 3 *
        cubicRatioError (fun j => (C j : ℝ)) n = -3 * (n : ℝ) ^ 2 := by
      simp only [cubicRatioError, hn, hn1, div_self hB]
      field_simp [hnpos.ne'] <;> ring
    rw [herr, Real.dist_eq, sub_zero] at hbad
    rw [abs_of_nonpos (by nlinarith [sq_nonneg (n : ℝ)] : -3 * (n : ℝ) ^ 2 ≤ 0)] at hbad
    nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hnpos]
  exact lt_of_le_of_ne hKnonneg (Ne.symm hKne)

theorem literal_ratio_error_gives_positive_rational_eventual_cubic
    (C : ℕ → ℤ)
    (hpos : ∀ n, 0 < C n)
    (hratio : Tendsto (fun n : ℕ => (n : ℝ) ^ 3 *
      cubicRatioError (fun j => (C j : ℝ)) n) atTop (nhds 0)) :
    ∃ A D : ℚ, 0 < A ∧ ∃ N : ℕ, ∀ n, N ≤ n →
      (C n : ℝ) = (A : ℝ) * risingCubic n + (D : ℝ) := by
  obtain ⟨K, B, N, hprofile⟩ :=
    literal_ratio_error_gives_exact_eventual_cubic C hpos hratio
  have hKpos := leading_coefficient_pos_of_exact_eventual_cubic
    C K B N hpos hprofile hratio
  let m : ℤ := iterIntForwardDiff 3 C N
  have hm : (m : ℝ) = 6 * K := by
    have h0 := hprofile N (le_rfl)
    have h1 := hprofile (N + 1) (by omega)
    have h2 := hprofile (N + 2) (by omega)
    have h3 := hprofile (N + 3) (by omega)
    dsimp [m]
    simp only [iterIntForwardDiff, intForwardDiff, Int.cast_sub]
    simp [risingCubic] at h0 h1 h2 h3
    push_cast
    linear_combination h3 - 3 * h2 + 3 * h1 - h0
  let A : ℚ := (m : ℚ) / 6
  have hA : (A : ℝ) = K := by
    dsimp [A]
    push_cast
    linarith
  let D : ℚ := (C N : ℚ) - A *
    (N : ℚ) * ((N : ℚ) + 1) * ((N : ℚ) + 2)
  have hD : (D : ℝ) = B := by
    have h0 := hprofile N (le_rfl)
    dsimp [D]
    push_cast
    rw [hA]
    simp [risingCubic] at h0 ⊢
    linarith
  refine ⟨A, D, ?_, N, ?_⟩
  · have hAposR : (0 : ℝ) < (A : ℝ) := hA.symm ▸ hKpos
    exact_mod_cast hAposR
  · intro n hn
    rw [hprofile n hn, hA, hD]




end ErdosProblems.Erdos243.PaperCompleteR20

end
end Cook12

-- ErdosProblems.Erdos243.PaperCompleteR21.RegularRateExtraction
section Cook13


/-!
# Erdős 243: integer extraction at a regular rate, at every exponent

The paper's Lemma `long243:res:extraction` reads: if `λ > 1` and `C n` are
positive integers with `C (n+1) / C n = 1 + λ/n + o(n^{-λ})`, then `λ` is an
integer `d ≥ 2` and `C n = A n(n+1)⋯(n+d-1) + B` eventually, with `A ∈ ℚ_{>0}`
and `B ∈ ℚ`.

The tree proves the `λ = 3` instance (`PaperCompleteR20.CubicRate*`).  The two
clauses it never states are the ones that make `λ` an integer at all.  This
file carries the general statement.

The comparison sequence is `F n = ∏_{1 ≤ k < n} (1 + λ/k)`, whose consecutive
ratio is `1 + λ/n` exactly.  It is the paper's `Γ(n+λ)/Γ(n)` up to the constant
`Γ(1+λ)`, but it needs no gamma-function asymptotics: two elementary
logarithmic inequalities give `c n^λ ≤ F n ≤ n^λ`, and an induction on the
recurrence gives the paper's iterated identity in the form

    `Δ^j F n = λ(λ-1)⋯(λ-j+1) · F n / (n(n+1)⋯(n+j-1))`.

This section of the file sets up that comparison sequence and the
`p`-series tail estimate the residual bound needs.
-/

noncomputable section

namespace ErdosProblems.Erdos243.PaperCompleteR21

open Filter Finset
open ErdosProblems.Erdos243.PaperCompleteR20

/-! ## The rising and falling factorials -/

/-- `risingPow d x = x (x+1) ⋯ (x + d - 1)`. -/
def risingPow (d : ℕ) (x : ℝ) : ℝ := ∏ i ∈ Finset.range d, (x + (i : ℝ))

/-- `fallingPow l j = l (l-1) ⋯ (l - j + 1)`. -/
def fallingPow (l : ℝ) (j : ℕ) : ℝ := ∏ i ∈ Finset.range j, (l - (i : ℝ))

@[simp] theorem risingPow_zero (x : ℝ) : risingPow 0 x = 1 := by simp [risingPow]

@[simp] theorem fallingPow_zero (l : ℝ) : fallingPow l 0 = 1 := by simp [fallingPow]

theorem risingPow_succ (d : ℕ) (x : ℝ) :
    risingPow (d + 1) x = risingPow d x * (x + (d : ℝ)) := by
  simp [risingPow, Finset.prod_range_succ]

theorem fallingPow_succ (l : ℝ) (j : ℕ) :
    fallingPow l (j + 1) = fallingPow l j * (l - (j : ℝ)) := by
  simp [fallingPow, Finset.prod_range_succ]

theorem risingPow_succ_left (d : ℕ) (x : ℝ) :
    risingPow (d + 1) x = x * risingPow d (x + 1) := by
  unfold risingPow
  rw [Finset.prod_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
  rw [mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by ring

/-- The shift relation that drives the iterated-difference identity. -/
theorem risingPow_shift (d : ℕ) (x : ℝ) :
    x * risingPow d (x + 1) = risingPow d x * (x + (d : ℝ)) := by
  rw [← risingPow_succ_left, risingPow_succ]

theorem risingPow_one_eq_factorial (d : ℕ) :
    risingPow d (1 : ℝ) = ((Nat.factorial d : ℕ) : ℝ) := by
  induction d with
  | zero => simp
  | succ p ihp =>
      rw [risingPow_succ, ihp, Nat.factorial_succ]
      push_cast
      ring

theorem risingPow_pos {x : ℝ} (hx : 0 < x) (d : ℕ) : 0 < risingPow d x := by
  apply Finset.prod_pos
  intro i _
  positivity

theorem pow_le_risingPow {x : ℝ} (hx : 0 ≤ x) (d : ℕ) : x ^ d ≤ risingPow d x := by
  have h : x ^ d = ∏ _i ∈ Finset.range d, x := by simp
  rw [h, risingPow]
  apply Finset.prod_le_prod
  · intro i _; exact hx
  · intro i _; simp

theorem risingPow_le_pow {x : ℝ} (hx : 0 ≤ x) (d : ℕ) :
    risingPow d x ≤ (x + (d : ℝ)) ^ d := by
  have h : (x + (d : ℝ)) ^ d = ∏ _i ∈ Finset.range d, (x + (d : ℝ)) := by simp
  rw [h, risingPow]
  apply Finset.prod_le_prod
  · intro i _; positivity
  · intro i hi
    simp only [Finset.mem_range] at hi
    have : (i : ℝ) ≤ (d : ℝ) := by exact_mod_cast hi.le
    linarith

/-! ## The comparison sequence -/

/-- `rateModel l n = ∏_{1 ≤ k < n} (1 + l/k)`, the sequence whose consecutive
ratio is exactly `1 + l/n`. -/
def rateModel (l : ℝ) (n : ℕ) : ℝ := ∏ k ∈ Finset.Ico 1 n, (1 + l / (k : ℝ))

@[simp] theorem rateModel_one (l : ℝ) : rateModel l 1 = 1 := by simp [rateModel]

@[simp] theorem rateModel_zero (l : ℝ) : rateModel l 0 = 1 := by simp [rateModel]

theorem rateModel_succ (l : ℝ) (n : ℕ) :
    rateModel l (n + 1) = rateModel l n * (1 + l / (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num [rateModel]
  · simp only [rateModel]
    exact Finset.prod_Ico_succ_top hn (fun k => 1 + l / (k : ℝ))

theorem one_le_rateModel {l : ℝ} (hl : 0 ≤ l) (n : ℕ) : 1 ≤ rateModel l n := by
  calc (1 : ℝ) = ∏ _k ∈ Finset.Ico 1 n, (1 : ℝ) := Finset.prod_const_one.symm
    _ ≤ ∏ k ∈ Finset.Ico 1 n, (1 + l / (k : ℝ)) := by
        apply Finset.prod_le_prod
        · intro i _; norm_num
        · intro k hk
          simp only [Finset.mem_Ico] at hk
          have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk.1
          have : 0 ≤ l / (k : ℝ) := by positivity
          linarith
    _ = rateModel l n := rfl

theorem rateModel_pos {l : ℝ} (hl : 0 ≤ l) (n : ℕ) : 0 < rateModel l n :=
  lt_of_lt_of_le zero_lt_one (one_le_rateModel hl n)

/-- Bernoulli's inequality makes `F n / n^l` non-increasing, so `F n ≤ n^l`. -/
theorem rateModel_le_rpow {l : ℝ} (hl : 1 ≤ l) :
    ∀ n : ℕ, 1 ≤ n → rateModel l n ≤ (n : ℝ) ^ l := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (by omega)
  | succ m ih =>
      intro _
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [Real.one_rpow]
      · have hm1 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have hs : (-1 : ℝ) ≤ 1 / (m : ℝ) := by
          have : (0 : ℝ) < 1 / (m : ℝ) := by positivity
          linarith
        have hber : 1 + l * (1 / (m : ℝ)) ≤ (1 + 1 / (m : ℝ)) ^ l :=
          one_add_mul_self_le_rpow_one_add hs hl
        have hsplit : ((m : ℝ) + 1) ^ l = (m : ℝ) ^ l * (1 + 1 / (m : ℝ)) ^ l := by
          rw [← Real.mul_rpow hm1.le (by positivity)]
          congr 1
          field_simp
        have hmodel : rateModel l (m + 1) = rateModel l m * (1 + l / (m : ℝ)) :=
          rateModel_succ l m
        have hfac : (0 : ℝ) < 1 + l / (m : ℝ) := by positivity
        have hih := ih hm
        have hmpos : (0 : ℝ) < (m : ℝ) ^ l := Real.rpow_pos_of_pos hm1 l
        have step : rateModel l m * (1 + l / (m : ℝ)) ≤ (m : ℝ) ^ l * (1 + 1 / (m : ℝ)) ^ l := by
          calc rateModel l m * (1 + l / (m : ℝ))
              ≤ (m : ℝ) ^ l * (1 + l / (m : ℝ)) := by
                exact mul_le_mul_of_nonneg_right hih hfac.le
            _ = (m : ℝ) ^ l * (1 + l * (1 / (m : ℝ))) := by ring_nf
            _ ≤ (m : ℝ) ^ l * (1 + 1 / (m : ℝ)) ^ l := by
                exact mul_le_mul_of_nonneg_left hber hmpos.le
        rw [hmodel]
        push_cast
        rw [hsplit]
        exact step

/-- `log (1 + u) ≤ u` and `log x ≥ 1 - 1/x` together give the reverse
comparison that makes `F n / (n+l)^l` non-decreasing. -/
theorem rpow_shift_le {l : ℝ} (hl : 0 ≤ l) {x : ℝ} (hx : 0 < x) :
    (1 + 1 / (x + l)) ^ l ≤ 1 + l / x := by
  have hxl : (0 : ℝ) < x + l := by linarith
  have hu : (0 : ℝ) < 1 + 1 / (x + l) := by positivity
  have hy : (0 : ℝ) < 1 + l / x := by positivity
  have hlog1 : Real.log (1 + 1 / (x + l)) ≤ 1 / (x + l) := by
    have := Real.log_le_sub_one_of_pos hu
    linarith
  have hlog2 : l / (x + l) ≤ Real.log (1 + l / x) := by
    have hinv : (0 : ℝ) < 1 / (1 + l / x) := by positivity
    have h := Real.log_le_sub_one_of_pos hinv
    rw [one_div, Real.log_inv] at h
    have hval : ((1 : ℝ) + l / x)⁻¹ = x / (x + l) := by
      field_simp
    rw [hval] at h
    have hsub : x / (x + l) - 1 = -(l / (x + l)) := by
      field_simp
      ring
    rw [hsub] at h
    linarith
  rw [Real.rpow_def_of_pos hu]
  have hexp : Real.log (1 + 1 / (x + l)) * l ≤ Real.log (1 + l / x) := by
    have h1 : Real.log (1 + 1 / (x + l)) * l ≤ (1 / (x + l)) * l :=
      mul_le_mul_of_nonneg_right hlog1 hl
    have h2 : (1 / (x + l)) * l = l / (x + l) := by ring
    linarith [hlog2]
  calc Real.exp (Real.log (1 + 1 / (x + l)) * l)
      ≤ Real.exp (Real.log (1 + l / x)) := Real.exp_le_exp.mpr hexp
    _ = 1 + l / x := Real.exp_log hy

/-- The matching lower bound: `(n+l)^l ≤ (1+l)^l · F n`. -/
theorem rpow_le_rateModel {l : ℝ} (hl : 0 ≤ l) :
    ∀ n : ℕ, 1 ≤ n → ((n : ℝ) + l) ^ l ≤ (1 + l) ^ l * rateModel l n := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (by omega)
  | succ m ih =>
      intro _
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · have hm1 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have hml : (0 : ℝ) < (m : ℝ) + l := by linarith
        have hfac : (0 : ℝ) < 1 + l / (m : ℝ) := by positivity
        have hsplit : (((m : ℝ) + 1) + l) ^ l
            = ((m : ℝ) + l) ^ l * (1 + 1 / ((m : ℝ) + l)) ^ l := by
          rw [← Real.mul_rpow hml.le (by positivity)]
          congr 1
          field_simp
          ring
        have hkey := rpow_shift_le hl hm1
        have hih := ih hm
        have hpow : (0 : ℝ) < ((m : ℝ) + l) ^ l := Real.rpow_pos_of_pos hml l
        rw [rateModel_succ]
        push_cast
        rw [hsplit]
        calc ((m : ℝ) + l) ^ l * (1 + 1 / ((m : ℝ) + l)) ^ l
            ≤ ((m : ℝ) + l) ^ l * (1 + l / (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hkey hpow.le
          _ ≤ ((1 + l) ^ l * rateModel l m) * (1 + l / (m : ℝ)) :=
              mul_le_mul_of_nonneg_right hih hfac.le
          _ = (1 + l) ^ l * (rateModel l m * (1 + l / (m : ℝ))) := by ring

theorem rpow_le_const_mul_rateModel {l : ℝ} (hl : 0 ≤ l) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ l ≤ (1 + l) ^ l * rateModel l n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmono : (n : ℝ) ^ l ≤ ((n : ℝ) + l) ^ l := by
    apply Real.rpow_le_rpow (by linarith) (by linarith) hl
  exact hmono.trans (rpow_le_rateModel hl n hn)

/-! ## The iterated difference of the comparison sequence -/

/-- The paper's iterated gamma-ratio identity, in the form the product
definition proves by induction on `j`. -/
theorem iterRealForwardDiff_rateModel (l : ℝ) :
    ∀ (j n : ℕ), 1 ≤ n →
      iterRealForwardDiff j (rateModel l) n
        = fallingPow l j * rateModel l n / risingPow j (n : ℝ) := by
  intro j
  induction j with
  | zero => intro n _; simp
  | succ j ih =>
      intro n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hrj : (0 : ℝ) < risingPow j (n : ℝ) := risingPow_pos hn0 j
      have hrj1 : (0 : ℝ) < risingPow j ((n : ℝ) + 1) := risingPow_pos (by linarith) j
      have hnj : (0 : ℝ) < (n : ℝ) + (j : ℝ) := by positivity
      have hstep : iterRealForwardDiff (j + 1) (rateModel l) n
          = iterRealForwardDiff j (rateModel l) (n + 1)
            - iterRealForwardDiff j (rateModel l) n := rfl
      have h1 := ih (n + 1) (by omega)
      have h2 := ih n hn
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast] at h1
      have hshift := risingPow_shift j (n : ℝ)
      have hbval : risingPow j ((n : ℝ) + 1)
          = risingPow j (n : ℝ) * ((n : ℝ) + (j : ℝ)) / (n : ℝ) := by
        field_simp
        linarith [hshift]
      have hmodel : rateModel l (n + 1) = rateModel l n * (1 + l / (n : ℝ)) :=
        rateModel_succ l n
      rw [hstep, h1, h2, hmodel, hbval, risingPow_succ, fallingPow_succ]
      field_simp
      ring

/-! ## The `p`-series tail -/

/-- One telescoping step, from Bernoulli's inequality for real exponents. -/
theorem rpow_telescope_step {l : ℝ} (hl : 1 < l) {x : ℝ} (hx : 0 < x) :
    (l - 1) * (x + 1) ^ (-l) ≤ x ^ (1 - l) - (x + 1) ^ (1 - l) := by
  have hx1 : (0 : ℝ) < x + 1 := by linarith
  have hA : (0 : ℝ) < (x + 1) ^ l := Real.rpow_pos_of_pos hx1 l
  have hxl : (0 : ℝ) < x ^ l := Real.rpow_pos_of_pos hx l
  have e1 : (x + 1) ^ (-l) * (x + 1) ^ l = 1 := by
    rw [← Real.rpow_add hx1]; simp
  have e2 : (x + 1) ^ (1 - l) * (x + 1) ^ l = x + 1 := by
    rw [← Real.rpow_add hx1]
    norm_num
  have e3 : x ^ (1 - l) * (x + 1) ^ l = x * ((x + 1) ^ l / x ^ l) := by
    rw [Real.rpow_sub hx, Real.rpow_one]
    field_simp
  have hs : (-1 : ℝ) ≤ 1 / x := by
    have : (0 : ℝ) < 1 / x := by positivity
    linarith
  have hber : 1 + l * (1 / x) ≤ (1 + 1 / x) ^ l :=
    one_add_mul_self_le_rpow_one_add hs hl.le
  have hdiv : (1 + 1 / x) ^ l = (x + 1) ^ l / x ^ l := by
    have h1 : (1 : ℝ) + 1 / x = (x + 1) / x := by field_simp
    rw [h1, Real.div_rpow hx1.le hx.le]
  have hkey : x + l ≤ x * ((x + 1) ^ l / x ^ l) := by
    rw [← hdiv]
    have : x + l = x * (1 + l * (1 / x)) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hber hx.le
  have hl1 : (l - 1) * (x + 1) ^ (-l) * (x + 1) ^ l = l - 1 := by
    rw [mul_assoc, e1, mul_one]
  have hr1 : (x ^ (1 - l) - (x + 1) ^ (1 - l)) * (x + 1) ^ l
      = x * ((x + 1) ^ l / x ^ l) - (x + 1) := by
    rw [sub_mul, e2, e3]
  refine le_of_mul_le_mul_right ?_ hA
  rw [hl1, hr1]
  linarith

/-- The tail of the real-exponent `p`-series, with an explicit constant. -/
theorem rpow_neg_tail_le {l : ℝ} (hl : 1 < l) {n : ℕ} (hn : 1 ≤ n) :
    ∑' m : ℕ, (((n + m : ℕ) : ℝ)) ^ (-l) ≤ (1 + 1 / (l - 1)) * (n : ℝ) ^ (1 - l) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hl1 : (0 : ℝ) < l - 1 := by linarith
  have hnl : (0 : ℝ) < (n : ℝ) ^ (1 - l) := Real.rpow_pos_of_pos hn0 _
  apply Real.tsum_le_of_sum_range_le
  · intro m; positivity
  intro J
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have hhead : (((n + 0 : ℕ) : ℝ)) ^ (-l) ≤ (n : ℝ) ^ (1 - l) := by
    simp only [Nat.add_zero]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have htail : (∑ m ∈ Finset.range J', (((n + (m + 1) : ℕ) : ℝ)) ^ (-l))
      ≤ (1 / (l - 1)) * (n : ℝ) ^ (1 - l) := by
    have hbound : ∀ m ∈ Finset.range J',
        (((n + (m + 1) : ℕ) : ℝ)) ^ (-l)
          ≤ (1 / (l - 1)) * ((((n + m : ℕ) : ℝ)) ^ (1 - l)
              - (((n + (m + 1) : ℕ) : ℝ)) ^ (1 - l)) := by
      intro m _
      have hx : (0 : ℝ) < ((n + m : ℕ) : ℝ) := by
        have : 0 < n + m := by omega
        exact_mod_cast this
      have hcast : (((n + (m + 1) : ℕ) : ℝ)) = (((n + m : ℕ) : ℝ)) + 1 := by
        push_cast; ring
      rw [hcast]
      have key := rpow_telescope_step hl hx
      have hstep : (1 / (l - 1)) * ((l - 1) * ((((n + m : ℕ) : ℝ)) + 1) ^ (-l))
          ≤ (1 / (l - 1)) * ((((n + m : ℕ) : ℝ)) ^ (1 - l)
              - ((((n + m : ℕ) : ℝ)) + 1) ^ (1 - l)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
      calc ((((n + m : ℕ) : ℝ)) + 1) ^ (-l)
          = (1 / (l - 1)) * ((l - 1) * ((((n + m : ℕ) : ℝ)) + 1) ^ (-l)) := by
            field_simp
        _ ≤ _ := hstep
    calc (∑ m ∈ Finset.range J', (((n + (m + 1) : ℕ) : ℝ)) ^ (-l))
        ≤ ∑ m ∈ Finset.range J', (1 / (l - 1)) * ((((n + m : ℕ) : ℝ)) ^ (1 - l)
            - (((n + (m + 1) : ℕ) : ℝ)) ^ (1 - l)) := Finset.sum_le_sum hbound
      _ = (1 / (l - 1)) * ∑ m ∈ Finset.range J', ((((n + m : ℕ) : ℝ)) ^ (1 - l)
            - (((n + (m + 1) : ℕ) : ℝ)) ^ (1 - l)) := by rw [Finset.mul_sum]
      _ = (1 / (l - 1)) * ((((n + 0 : ℕ) : ℝ)) ^ (1 - l)
            - (((n + J' : ℕ) : ℝ)) ^ (1 - l)) := by
            congr 1
            exact Finset.sum_range_sub' (fun m => (((n + m : ℕ) : ℝ)) ^ (1 - l)) J'
      _ ≤ (1 / (l - 1)) * (n : ℝ) ^ (1 - l) := by
            have hpos : (0 : ℝ) ≤ (((n + J' : ℕ) : ℝ)) ^ (1 - l) := by positivity
            have : (0 : ℝ) < 1 / (l - 1) := by positivity
            simp only [Nat.add_zero]
            nlinarith
  have : (1 + 1 / (l - 1)) * (n : ℝ) ^ (1 - l)
      = (n : ℝ) ^ (1 - l) + (1 / (l - 1)) * (n : ℝ) ^ (1 - l) := by ring
  rw [this]
  linarith

/-! ## The rate hypothesis and the normalised quotient -/

/-- The literal error in `C (n+1) / C n = 1 + l/n + ε_n`. -/
def rateError (l : ℝ) (C : ℕ → ℝ) (n : ℕ) : ℝ := C (n + 1) / C n - (1 + l / (n : ℝ))

/-- The paper's `z_n = C_n / F_n`. -/
def rateQuotient (l : ℝ) (C : ℕ → ℝ) (n : ℕ) : ℝ := C n / rateModel l n

/-- The relative increment of `z`. -/
def rateRelError (l : ℝ) (C : ℕ → ℝ) (n : ℕ) : ℝ := rateError l C n / (1 + l / (n : ℝ))

theorem rateQuotient_succ {l : ℝ} (hl : 0 ≤ l) (C : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hC : C n ≠ 0) :
    rateQuotient l C (n + 1) = rateQuotient l C n * (1 + rateRelError l C n) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfac : (0 : ℝ) < 1 + l / (n : ℝ) := by positivity
  have hF : 0 < rateModel l n := rateModel_pos hl n
  simp only [rateQuotient, rateRelError, rateError, rateModel_succ]
  field_simp
  ring

theorem abs_rateRelError_le {l : ℝ} (hl : 0 ≤ l) (C : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    |rateRelError l C n| ≤ |rateError l C n| := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfac : (1 : ℝ) ≤ 1 + l / (n : ℝ) := by
    have : 0 ≤ l / (n : ℝ) := by positivity
    linarith
  rw [rateRelError, abs_div, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 + l / (n:ℝ))]
  exact div_le_self (abs_nonneg _) hfac

theorem rateError_eq_scaled {l : ℝ} (C : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    rateError l C n = ((n : ℝ) ^ l * rateError l C n) * ((n : ℝ) ^ (-l)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h : (n : ℝ) ^ l * (n : ℝ) ^ (-l) = 1 := by
    rw [← Real.rpow_add hn0]; simp
  calc rateError l C n = rateError l C n * ((n : ℝ) ^ l * (n : ℝ) ^ (-l)) := by rw [h, mul_one]
    _ = ((n : ℝ) ^ l * rateError l C n) * ((n : ℝ) ^ (-l)) := by ring

/-! ## Two general analytic steps -/

/-- A sequence with summable relative increments is bounded on its tail. -/
theorem abs_le_of_relative_increment (x e : ℕ → ℝ) (N : ℕ)
    (hstep : ∀ n, N ≤ n → x (n + 1) = x n * (1 + e n))
    (he : Summable fun n => |e n|) :
    ∃ M : ℝ, ∀ n, N ≤ n → |x n| ≤ M := by
  have heN : Summable fun k : ℕ => |e (N + k)| :=
    he.comp_injective fun _ _ h => Nat.add_left_cancel h
  have hSle : ∀ j : ℕ, (∑ i ∈ Finset.range j, |e (N + i)|) ≤ ∑' k : ℕ, |e (N + k)| :=
    fun j => heN.sum_le_tsum _ (fun i _ => abs_nonneg _)
  have key : ∀ j : ℕ,
      |x (N + j)| ≤ |x N| * Real.exp (∑ i ∈ Finset.range j, |e (N + i)|) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        have hj := hstep (N + j) (Nat.le_add_right N j)
        have h1 : |x (N + (j + 1))| = |x (N + j)| * |1 + e (N + j)| := by
          rw [show N + (j + 1) = (N + j) + 1 by omega, hj, abs_mul]
        have h2 : |1 + e (N + j)| ≤ Real.exp |e (N + j)| := by
          have hexp := Real.add_one_le_exp |e (N + j)|
          have habs : |1 + e (N + j)| ≤ 1 + |e (N + j)| := by
            rw [abs_le]
            constructor <;>
              [linarith [neg_abs_le (e (N + j)), abs_nonneg (e (N + j))];
               linarith [le_abs_self (e (N + j))]]
          linarith
        calc |x (N + (j + 1))| = |x (N + j)| * |1 + e (N + j)| := h1
          _ ≤ (|x N| * Real.exp (∑ i ∈ Finset.range j, |e (N + i)|)) * Real.exp |e (N + j)| := by
              exact mul_le_mul ih h2 (abs_nonneg _) (by positivity)
          _ = |x N| * Real.exp (∑ i ∈ Finset.range (j + 1), |e (N + i)|) := by
              rw [Finset.sum_range_succ, Real.exp_add]; ring
  refine ⟨|x N| * Real.exp (∑' k : ℕ, |e (N + k)|), ?_⟩
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  calc |x (N + j)| ≤ |x N| * Real.exp (∑ i ∈ Finset.range j, |e (N + i)|) := key j
    _ ≤ |x N| * Real.exp (∑' k : ℕ, |e (N + k)|) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hSle j)) (abs_nonneg _)

/-- Increments of size `M |w n| n^{-l}` with `w → 0` give a limit reached with
error `o(n^{1-l})`.  This is the quantitative summation the paper performs on
the logarithmic product. -/
theorem exists_limit_rpow_scaled_tail {l : ℝ} (hl : 1 < l) (x w : ℕ → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (N : ℕ)
    (hbd : ∀ n, N ≤ n → 1 ≤ n → |x (n + 1) - x n| ≤ M * |w n| * ((n : ℝ) ^ (-l)))
    (hw : Tendsto w atTop (nhds 0)) :
    ∃ K : ℝ, Tendsto (fun n : ℕ => (n : ℝ) ^ (l - 1) * (x n - K)) atTop (nhds 0) := by
  have hl1 : (0 : ℝ) < l - 1 := by linarith
  have hps : Summable fun n : ℕ => (n : ℝ) ^ (-l) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hwabs : Tendsto (fun n => |w n|) atTop (nhds 0) := by simpa using hw.abs
  have hw1 : ∀ᶠ n : ℕ in atTop, |w n| ≤ 1 :=
    ((tendsto_order.1 hwabs).2 1 (by norm_num)).mono fun _ h => h.le
  have hdist : ∀ᶠ n : ℕ in atTop, dist (x n) (x (n + 1)) ≤ M * ((n : ℝ) ^ (-l)) := by
    filter_upwards [hw1, eventually_ge_atTop N, eventually_ge_atTop 1] with n hwn hnN hn1
    rw [Real.dist_eq, abs_sub_comm]
    have h := hbd n hnN hn1
    have hpow : (0 : ℝ) ≤ (n : ℝ) ^ (-l) := Real.rpow_nonneg (by positivity) _
    have hstep : M * |w n| * ((n : ℝ) ^ (-l)) ≤ M * 1 * ((n : ℝ) ^ (-l)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwn hM) hpow
    calc |x (n + 1) - x n| ≤ M * |w n| * ((n : ℝ) ^ (-l)) := h
      _ ≤ M * 1 * ((n : ℝ) ^ (-l)) := hstep
      _ = M * ((n : ℝ) ^ (-l)) := by ring
  have hsum : Summable fun n : ℕ => dist (x n) (x (n + 1)) :=
    Summable.of_norm_bounded_eventually_nat (hps.mul_left M) (by
      filter_upwards [hdist] with n hn
      simpa [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] using hn)
  obtain ⟨K, hK⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum)
  refine ⟨K, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  set c : ℝ := M * (1 + 1 / (l - 1)) + 1 with hcdef
  have hcpos : (0 : ℝ) < c := by positivity
  have hwsmall : ∀ᶠ n : ℕ in atTop, |w n| ≤ ε / c :=
    ((tendsto_order.1 hwabs).2 (ε / c) (by positivity)).mono fun _ h => h.le
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.1 hwsmall
  refine ⟨max (max N₃ N) 1, fun n hn => ?_⟩
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN : N ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hpoint : ∀ m : ℕ,
      dist (x (n + m)) (x (n + m + 1)) ≤ (M * (ε / c)) * (((n + m : ℕ) : ℝ) ^ (-l)) := by
    intro m
    have hmN : N ≤ n + m := le_trans hnN (Nat.le_add_right n m)
    have hm3 : N₃ ≤ n + m := le_trans hn3 (Nat.le_add_right n m)
    have hm1 : 1 ≤ n + m := le_trans hn1 (Nat.le_add_right n m)
    have hmpos : (0 : ℝ) < ((n + m : ℕ) : ℝ) := by exact_mod_cast hm1
    have h := hbd (n + m) hmN hm1
    have hwm := hN₃ (n + m) hm3
    rw [Real.dist_eq, abs_sub_comm]
    calc |x (n + m + 1) - x (n + m)|
        ≤ M * |w (n + m)| * (((n + m : ℕ) : ℝ) ^ (-l)) := h
      _ ≤ (M * (ε / c)) * (((n + m : ℕ) : ℝ) ^ (-l)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwm hM)
            (Real.rpow_nonneg hmpos.le _)
  have hshift : Summable fun m : ℕ => dist (x (n + m)) (x (n + m + 1)) :=
    hsum.comp_injective fun _ _ h => Nat.add_left_cancel h
  have hmajsum : Summable fun m : ℕ => (M * (ε / c)) * (((n + m : ℕ) : ℝ) ^ (-l)) :=
    (hps.comp_injective fun _ _ h => Nat.add_left_cancel h).mul_left _
  have htail : dist (x n) K ≤ ∑' m : ℕ, dist (x (n + m)) (x (n + m + 1)) :=
    dist_le_tsum_dist_of_tendsto hsum hK n
  have hmaj : (∑' m : ℕ, dist (x (n + m)) (x (n + m + 1)))
      ≤ (M * (ε / c)) * ((1 + 1 / (l - 1)) * (n : ℝ) ^ (1 - l)) := by
    calc (∑' m : ℕ, dist (x (n + m)) (x (n + m + 1)))
        ≤ ∑' m : ℕ, (M * (ε / c)) * (((n + m : ℕ) : ℝ) ^ (-l)) :=
          Summable.tsum_le_tsum hpoint hshift hmajsum
      _ = (M * (ε / c)) * ∑' m : ℕ, (((n + m : ℕ) : ℝ) ^ (-l)) := tsum_mul_left
      _ ≤ (M * (ε / c)) * ((1 + 1 / (l - 1)) * (n : ℝ) ^ (1 - l)) :=
          mul_le_mul_of_nonneg_left (rpow_neg_tail_le hl hn1) (by positivity)
  rw [Real.dist_eq] at htail
  rw [Real.dist_eq, sub_zero, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hnpos.le (l - 1))]
  have hrp : (n : ℝ) ^ (l - 1) * (n : ℝ) ^ (1 - l) = 1 := by
    rw [← Real.rpow_add hnpos]; norm_num
  have hxK : |x n - K| ≤ (M * (ε / c)) * ((1 + 1 / (l - 1)) * (n : ℝ) ^ (1 - l)) :=
    le_trans htail hmaj
  have hdivlt : M * (1 + 1 / (l - 1)) / c < 1 := by
    rw [div_lt_one hcpos]; linarith
  calc (n : ℝ) ^ (l - 1) * |x n - K|
      ≤ (n : ℝ) ^ (l - 1) * ((M * (ε / c)) * ((1 + 1 / (l - 1)) * (n : ℝ) ^ (1 - l))) :=
        mul_le_mul_of_nonneg_left hxK (Real.rpow_nonneg hnpos.le _)
    _ = (M * (1 + 1 / (l - 1))) * (ε / c) * ((n : ℝ) ^ (l - 1) * (n : ℝ) ^ (1 - l)) := by
        ring
    _ = (M * (1 + 1 / (l - 1)) / c) * ε := by rw [hrp]; ring
    _ < 1 * ε := mul_lt_mul_of_pos_right hdivlt hε
    _ = ε := one_mul ε

/-! ## The residual decomposition -/

/-- The paper's `δ_n = C_n - K F_n = o(n)`. -/
theorem exists_residual_decomposition {l : ℝ} (hl : 1 < l) (C : ℕ → ℤ)
    (hpos : ∀ n, 0 < C n)
    (hratio : Tendsto (fun n : ℕ => (n : ℝ) ^ l * rateError l (fun j => (C j : ℝ)) n)
      atTop (nhds 0)) :
    ∃ K : ℝ, ∃ r : ℕ → ℝ,
      (fun n : ℕ => (C n : ℝ)) = (fun n : ℕ => K * rateModel l n + r n) ∧
      Tendsto (fun n : ℕ => r n / (n : ℝ)) atTop (nhds 0) := by
  have hl0 : (0 : ℝ) ≤ l := by linarith
  have hl1 : (1 : ℝ) ≤ l := by linarith
  set D : ℕ → ℝ := fun n => (C n : ℝ) with hD
  have hDne : ∀ n, D n ≠ 0 := fun n => by
    simp only [hD]
    exact_mod_cast (ne_of_gt (hpos n))
  set w : ℕ → ℝ := fun n : ℕ => (n : ℝ) ^ l * rateError l D n with hw
  have hwtend : Tendsto w atTop (nhds 0) := hratio
  have hwabs : Tendsto (fun n => |w n|) atTop (nhds 0) := by simpa using hwtend.abs
  have hw1 : ∀ᶠ n : ℕ in atTop, |w n| ≤ 1 :=
    ((tendsto_order.1 hwabs).2 1 (by norm_num)).mono fun _ h => h.le
  have herr : ∀ n : ℕ, 1 ≤ n → |rateRelError l D n| ≤ |w n| * ((n : ℝ) ^ (-l)) := by
    intro n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h1 := abs_rateRelError_le hl0 D hn
    have h2 := rateError_eq_scaled (l := l) D hn
    rw [h2, abs_mul, abs_of_nonneg (Real.rpow_nonneg hnpos.le _)] at h1
    exact h1
  have hsummable : Summable fun n : ℕ => |rateRelError l D n| := by
    apply Summable.of_norm_bounded_eventually_nat
      (Real.summable_nat_rpow.mpr (show -l < -1 by linarith))
    filter_upwards [hw1, eventually_ge_atTop 1] with n hwn hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hpow : (0 : ℝ) ≤ (n : ℝ) ^ (-l) := Real.rpow_nonneg hnpos.le _
    have := herr n hn
    have hle : |w n| * ((n : ℝ) ^ (-l)) ≤ 1 * ((n : ℝ) ^ (-l)) :=
      mul_le_mul_of_nonneg_right hwn hpow
    simp only [Real.norm_eq_abs, abs_abs]
    linarith
  obtain ⟨M, hM⟩ := abs_le_of_relative_increment (rateQuotient l D) (rateRelError l D) 1
    (fun n hn => rateQuotient_succ hl0 D hn (hDne n)) hsummable
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 1 le_rfl)
  obtain ⟨K, hK⟩ := exists_limit_rpow_scaled_tail hl (rateQuotient l D) w M hM0 1
    (by
      intro n _ hn1
      have hstep := rateQuotient_succ hl0 D hn1 (hDne n)
      have hdiff : rateQuotient l D (n + 1) - rateQuotient l D n
          = rateQuotient l D n * rateRelError l D n := by rw [hstep]; ring
      rw [hdiff, abs_mul]
      have hq := hM n hn1
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hpow : (0 : ℝ) ≤ (n : ℝ) ^ (-l) := Real.rpow_nonneg hnpos.le _
      calc |rateQuotient l D n| * |rateRelError l D n|
          ≤ M * (|w n| * ((n : ℝ) ^ (-l))) :=
            mul_le_mul hq (herr n hn1) (abs_nonneg _) (le_trans (abs_nonneg _) hq)
        _ = M * |w n| * ((n : ℝ) ^ (-l)) := by ring)
    hwtend
  refine ⟨K, fun n : ℕ => (C n : ℝ) - K * rateModel l n, ?_, ?_⟩
  · funext n; ring
  · have hbound : ∀ᶠ n : ℕ in atTop,
        ‖((C n : ℝ) - K * rateModel l n) / (n : ℝ)‖
          ≤ |(n : ℝ) ^ (l - 1) * (rateQuotient l D n - K)| := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hF : 0 < rateModel l n := rateModel_pos hl0 n
      have hFle : rateModel l n ≤ (n : ℝ) ^ l := rateModel_le_rpow hl1 n hn
      have hres : (C n : ℝ) - K * rateModel l n
          = rateModel l n * (rateQuotient l D n - K) := by
        simp only [rateQuotient, hD]
        field_simp
      have hsplit : (n : ℝ) ^ (l - 1) = (n : ℝ) ^ l / (n : ℝ) := by
        rw [Real.rpow_sub hnpos, Real.rpow_one]
      rw [Real.norm_eq_abs, hres, abs_div, abs_mul, abs_of_nonneg hF.le,
        abs_of_nonneg hnpos.le, abs_mul, abs_of_nonneg (Real.rpow_nonneg hnpos.le _), hsplit]
      rw [div_le_iff₀ hnpos] at *
      calc rateModel l n * |rateQuotient l D n - K|
          ≤ (n : ℝ) ^ l * |rateQuotient l D n - K| :=
            mul_le_mul_of_nonneg_right hFle (abs_nonneg _)
        _ = (n : ℝ) ^ l / (n : ℝ) * |rateQuotient l D n - K| * (n : ℝ) := by
            field_simp
    have hKabs : Tendsto
        (fun n : ℕ => |(n : ℝ) ^ (l - 1) * (rateQuotient l D n - K)|) atTop (nhds 0) := by
      simpa using hK.abs
    exact squeeze_zero_norm' hbound hKabs

/-! ## Descent through the difference tower -/

theorem iterRealForwardDiff_succ' (k : ℕ) (u : ℕ → ℝ) :
    iterRealForwardDiff (k + 1) u = iterRealForwardDiff k (realForwardDiff u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      show realForwardDiff (iterRealForwardDiff (k + 1) u)
        = iterRealForwardDiff (k + 1) (realForwardDiff u)
      rw [ih]
      rfl

theorem iterRealForwardDiff_tendsto_zero_of_first
    {u : ℕ → ℝ} (hu : Tendsto (realForwardDiff u) atTop (nhds 0)) (j : ℕ) :
    Tendsto (iterRealForwardDiff (j + 1) u) atTop (nhds 0) := by
  rw [iterRealForwardDiff_succ']
  exact iterRealForwardDiff_tendsto_zero hu j

theorem realForwardDiff_eventually_zero_of_iter
    {u : ℕ → ℝ} (hu : Tendsto (realForwardDiff u) atTop (nhds 0)) :
    ∀ i : ℕ, (∀ᶠ n in atTop, iterRealForwardDiff (i + 1) u n = 0) →
      (∀ᶠ n in atTop, realForwardDiff u n = 0) := by
  intro i
  induction i with
  | zero => intro h; simpa using h
  | succ i ih =>
      intro h
      apply ih
      refine eventually_zero_of_tendsto_zero_of_forwardDiff_eventually_zero
        (iterRealForwardDiff (i + 1) u) (iterRealForwardDiff_tendsto_zero_of_first hu i) ?_
      simpa using h

/-! ## The comparison sequence outgrows every lower rising factorial -/

theorem rateModel_div_risingPow_atTop {l : ℝ} (hl : 1 ≤ l) {m : ℕ} (hm : (m : ℝ) < l) :
    Tendsto (fun n : ℕ => rateModel l n / risingPow m (n : ℝ)) atTop atTop := by
  have hl0 : (0 : ℝ) ≤ l := by linarith
  have hy : (0 : ℝ) < l - (m : ℝ) := by linarith
  have hc0 : (0 : ℝ) < 1 / ((1 + l) ^ l * 2 ^ m) := by
    have h1 : (0 : ℝ) < (1 + l) ^ l := Real.rpow_pos_of_pos (by linarith) l
    positivity
  have hrp : Tendsto (fun n : ℕ => (n : ℝ) ^ (l - (m : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop hy).comp tendsto_natCast_atTop_atTop
  have hmaj : Tendsto
      (fun n : ℕ => (1 / ((1 + l) ^ l * 2 ^ m)) * (n : ℝ) ^ (l - (m : ℝ))) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc0 hrp
  apply tendsto_atTop_mono' atTop _ hmaj
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop m] with n hn hnm
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnm' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnm
  have hR : (0 : ℝ) < risingPow m (n : ℝ) := risingPow_pos hn0 m
  have hRle : risingPow m (n : ℝ) ≤ (2 * (n : ℝ)) ^ m := by
    refine le_trans (risingPow_le_pow hn0.le m) ?_
    apply pow_le_pow_left₀ (by linarith) (by linarith)
  have hFlow : (n : ℝ) ^ l / (1 + l) ^ l ≤ rateModel l n := by
    have h := rpow_le_const_mul_rateModel hl0 n hn
    have h1 : (0 : ℝ) < (1 + l) ^ l := Real.rpow_pos_of_pos (by linarith) l
    rw [div_le_iff₀ h1]
    linarith [h]
  have hsplit : (n : ℝ) ^ (l - (m : ℝ)) * ((n : ℝ) ^ m) = (n : ℝ) ^ l := by
    rw [← Real.rpow_natCast (n : ℝ) m, ← Real.rpow_add hn0]
    congr 1
    ring
  have h1 : (0 : ℝ) < (1 + l) ^ l := Real.rpow_pos_of_pos (by linarith) l
  rw [le_div_iff₀ hR]
  calc (1 / ((1 + l) ^ l * 2 ^ m)) * (n : ℝ) ^ (l - (m : ℝ)) * risingPow m (n : ℝ)
      ≤ (1 / ((1 + l) ^ l * 2 ^ m)) * (n : ℝ) ^ (l - (m : ℝ)) * (2 * (n : ℝ)) ^ m := by
        apply mul_le_mul_of_nonneg_left hRle
        have : (0 : ℝ) ≤ (n : ℝ) ^ (l - (m : ℝ)) := Real.rpow_nonneg hn0.le _
        positivity
    _ = (n : ℝ) ^ (l - (m : ℝ)) * ((n : ℝ) ^ m) / (1 + l) ^ l := by
        rw [mul_pow]
        field_simp
        all_goals ring
    _ = (n : ℝ) ^ l / (1 + l) ^ l := by rw [hsplit]
    _ ≤ rateModel l n := hFlow

/-- Above the exponent, the iterated difference of the comparison sequence
vanishes in the limit: this is the paper's `Δ^j F_n = O(n^{λ-j})`. -/
theorem rateModel_iterDiff_tendsto_zero {l : ℝ} (hl : 1 ≤ l) (j : ℕ) (hj : l < (j : ℝ)) :
    Tendsto (fun n : ℕ => fallingPow l j * rateModel l n / risingPow j (n : ℝ))
      atTop (nhds 0) := by
  have hl0 : (0 : ℝ) ≤ l := by linarith
  have hy : (0 : ℝ) < (j : ℝ) - l := by linarith
  have hrp : Tendsto (fun n : ℕ => (n : ℝ) ^ (l - (j : ℝ))) atTop (nhds 0) := by
    have h := (tendsto_rpow_neg_atTop hy).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, neg_sub] using h
  have hmaj : Tendsto (fun n : ℕ => |fallingPow l j| * (n : ℝ) ^ (l - (j : ℝ)))
      atTop (nhds 0) := by
    simpa using hrp.const_mul |fallingPow l j|
  apply squeeze_zero_norm' _ hmaj
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hF : 0 < rateModel l n := rateModel_pos hl0 n
  have hFle : rateModel l n ≤ (n : ℝ) ^ l := rateModel_le_rpow hl n hn
  have hR : (0 : ℝ) < risingPow j (n : ℝ) := risingPow_pos hn0 j
  have hRge : (n : ℝ) ^ j ≤ risingPow j (n : ℝ) := pow_le_risingPow hn0.le j
  have hsplit : (n : ℝ) ^ (l - (j : ℝ)) * ((n : ℝ) ^ j) = (n : ℝ) ^ l := by
    rw [← Real.rpow_natCast (n : ℝ) j, ← Real.rpow_add hn0]
    congr 1
    ring
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hF, abs_of_pos hR, div_le_iff₀ hR]
  calc |fallingPow l j| * rateModel l n
      ≤ |fallingPow l j| * (n : ℝ) ^ l :=
        mul_le_mul_of_nonneg_left hFle (abs_nonneg _)
    _ = |fallingPow l j| * ((n : ℝ) ^ (l - (j : ℝ)) * ((n : ℝ) ^ j)) := by rw [hsplit]
    _ ≤ |fallingPow l j| * ((n : ℝ) ^ (l - (j : ℝ)) * risingPow j (n : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact mul_le_mul_of_nonneg_left hRge (Real.rpow_nonneg hn0.le _)
    _ = |fallingPow l j| * (n : ℝ) ^ (l - (j : ℝ)) * risingPow j (n : ℝ) := by ring

/-! ## The residual difference -/

theorem residual_forwardDiff_tendsto_zero {l : ℝ} (hl : 1 < l) (C : ℕ → ℤ) (K : ℝ) (r : ℕ → ℝ)
    (hpos : ∀ n, 0 < C n)
    (hdecomp : (fun n : ℕ => (C n : ℝ)) = fun n : ℕ => K * rateModel l n + r n)
    (hsub : Tendsto (fun n : ℕ => r n / (n : ℝ)) atTop (nhds 0))
    (hratio : Tendsto (fun n : ℕ => (n : ℝ) ^ l * rateError l (fun j => (C j : ℝ)) n)
      atTop (nhds 0)) :
    Tendsto (realForwardDiff r) atTop (nhds 0) := by
  have hl0 : (0 : ℝ) ≤ l := by linarith
  have hl1 : (1 : ℝ) ≤ l := by linarith
  set D : ℕ → ℝ := fun n => (C n : ℝ) with hD
  have hDne : ∀ n, D n ≠ 0 := fun n => by
    simp only [hD]
    exact_mod_cast (ne_of_gt (hpos n))
  have hr : ∀ k : ℕ, r k = D k - K * rateModel l k := by
    intro k
    have h := congrFun hdecomp k
    simp only [hD] at h ⊢
    linarith
  have hid : ∀ n : ℕ, 1 ≤ n →
      realForwardDiff r n = (D n * ((n : ℝ) ^ (-l))) * ((n : ℝ) ^ l * rateError l D n)
        + l * (r n / (n : ℝ)) := by
    intro n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hscale : (D n * ((n : ℝ) ^ (-l))) * ((n : ℝ) ^ l * rateError l D n)
        = rateError l D n * D n := by
      have h : (n : ℝ) ^ (-l) * (n : ℝ) ^ l = 1 := by
        rw [← Real.rpow_add hn0]; simp
      calc (D n * ((n : ℝ) ^ (-l))) * ((n : ℝ) ^ l * rateError l D n)
          = (D n * rateError l D n) * ((n : ℝ) ^ (-l) * (n : ℝ) ^ l) := by ring
        _ = rateError l D n * D n := by rw [h]; ring
    rw [hscale]
    have hDn : D n ≠ 0 := hDne n
    simp only [realForwardDiff, rateError, hr, rateModel_succ]
    field_simp
    all_goals ring
  have hbdd : ∀ᶠ n : ℕ in atTop, |D n * ((n : ℝ) ^ (-l))| ≤ |K| + 1 := by
    have hsmall : ∀ᶠ n : ℕ in atTop, |r n / (n : ℝ)| ≤ 1 := by
      have habs : Tendsto (fun n : ℕ => |r n / (n : ℝ)|) atTop (nhds 0) := by
        simpa using hsub.abs
      exact ((tendsto_order.1 habs).2 1 (by norm_num)).mono fun _ h => h.le
    filter_upwards [hsmall, eventually_ge_atTop 1] with n hrn hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpowpos : (0 : ℝ) < (n : ℝ) ^ l := Real.rpow_pos_of_pos hn0 l
    have hneg : (n : ℝ) ^ (-l) = ((n : ℝ) ^ l)⁻¹ := Real.rpow_neg hn0.le l
    have hF : 0 < rateModel l n := rateModel_pos hl0 n
    have hFle : rateModel l n ≤ (n : ℝ) ^ l := rateModel_le_rpow hl1 n hn
    have hnle : (n : ℝ) ≤ (n : ℝ) ^ l := by
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ l := Real.rpow_le_rpow_of_exponent_le hn1 hl1
    have hDval : D n = K * rateModel l n + r n := congrFun hdecomp n
    have hsplit : D n * ((n : ℝ) ^ (-l))
        = K * (rateModel l n / (n : ℝ) ^ l) + (r n / (n : ℝ) ^ l) := by
      rw [hDval, hneg]; field_simp; all_goals ring
    have h1 : |K * (rateModel l n / (n : ℝ) ^ l)| ≤ |K| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ rateModel l n / (n : ℝ) ^ l)]
      have : rateModel l n / (n : ℝ) ^ l ≤ 1 := by
        rw [div_le_one hpowpos]; exact hFle
      nlinarith [abs_nonneg K]
    have h2 : |r n / (n : ℝ) ^ l| ≤ 1 := by
      rw [abs_div, abs_of_pos hpowpos]
      rw [abs_div, abs_of_pos hn0] at hrn
      rw [div_le_one hpowpos]
      rw [div_le_one hn0] at hrn
      linarith
    rw [hsplit]
    calc |K * (rateModel l n / (n : ℝ) ^ l) + (r n / (n : ℝ) ^ l)|
        ≤ |K * (rateModel l n / (n : ℝ) ^ l)| + |r n / (n : ℝ) ^ l| := by
          rw [abs_le]
          constructor <;>
            [linarith [neg_abs_le (K * (rateModel l n / (n : ℝ) ^ l)),
                neg_abs_le (r n / (n : ℝ) ^ l)];
             linarith [le_abs_self (K * (rateModel l n / (n : ℝ) ^ l)),
                le_abs_self (r n / (n : ℝ) ^ l)]]
      _ ≤ |K| + 1 := by linarith
  have hprod : Tendsto
      (fun n : ℕ => (D n * ((n : ℝ) ^ (-l))) * ((n : ℝ) ^ l * rateError l D n))
      atTop (nhds 0) := by
    have hmaj : Tendsto
        (fun n : ℕ => (|K| + 1) * |(n : ℝ) ^ l * rateError l D n|) atTop (nhds 0) := by
      have habs : Tendsto (fun n : ℕ => |(n : ℝ) ^ l * rateError l D n|) atTop (nhds 0) := by
        simpa using hratio.abs
      simpa using habs.const_mul (|K| + 1)
    apply squeeze_zero_norm' _ hmaj
    filter_upwards [hbdd] with n hn
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hn (abs_nonneg _)
  have hlin : Tendsto (fun n : ℕ => l * (r n / (n : ℝ))) atTop (nhds 0) := by
    simpa using hsub.const_mul l
  have hsum : Tendsto
      (fun n : ℕ => (D n * ((n : ℝ) ^ (-l))) * ((n : ℝ) ^ l * rateError l D n)
        + l * (r n / (n : ℝ))) atTop (nhds 0) := by
    simpa using hprod.add hlin
  apply hsum.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (hid n hn).symm

/-! ## No eventually constant orbit -/

theorem not_eventually_constant {l : ℝ} (hl : 1 < l) (C : ℕ → ℤ) (hpos : ∀ n, 0 < C n)
    (hratio : Tendsto (fun n : ℕ => (n : ℝ) ^ l * rateError l (fun j => (C j : ℝ)) n)
      atTop (nhds 0)) (N : ℕ) (hconst : ∀ n, N ≤ n → C n = C N) : False := by
  have habs : Tendsto
      (fun n : ℕ => |(n : ℝ) ^ l * rateError l (fun j => (C j : ℝ)) n|) atTop (nhds 0) := by
    simpa using hratio.abs
  have hsmall : ∀ᶠ n : ℕ in atTop,
      |(n : ℝ) ^ l * rateError l (fun j => (C j : ℝ)) n| < l :=
    (tendsto_order.1 habs).2 l (by linarith)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hsmall
  set n : ℕ := max (max N N₁) 1 with hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hnN₁ : N₁ ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hn1 : 1 ≤ n := le_max_right _ _
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hCn : C n = C N := hconst n hnN
  have hCn1 : C (n + 1) = C N := hconst (n + 1) (by omega)
  have hCpos : (0 : ℝ) < ((C N : ℤ) : ℝ) := by exact_mod_cast hpos N
  have herr : rateError l (fun j => (C j : ℝ)) n = -(l / (n : ℝ)) := by
    simp only [rateError, hCn, hCn1]
    rw [div_self (ne_of_gt hCpos)]
    ring
  have hval : (n : ℝ) ^ l * rateError l (fun j => (C j : ℝ)) n = -(l * (n : ℝ) ^ (l - 1)) := by
    rw [herr, Real.rpow_sub hn0, Real.rpow_one]
    field_simp
  have hge : (1 : ℝ) ≤ (n : ℝ) ^ (l - 1) := by
    calc (1 : ℝ) = (n : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ (n : ℝ) ^ (l - 1) := Real.rpow_le_rpow_of_exponent_le hn1r (by linarith)
  have hbad := hN₁ n hnN₁
  rw [hval, abs_neg, abs_of_nonneg (by nlinarith : (0:ℝ) ≤ l * (n : ℝ) ^ (l - 1))] at hbad
  nlinarith

/-! ## The extraction lemma -/

/-- **Integer extraction at a regular rate** (`long243:res:extraction`).
If `l > 1` and the positive integers `C n` satisfy
`C (n+1) / C n = 1 + l/n + o(n^{-l})`, then `l` is an integer `d ≥ 2` and
`C n = A n(n+1)⋯(n+d-1) + B` for all large `n`, with `A` a positive rational
and `B` a rational. -/
theorem regular_rate_extraction {l : ℝ} (hl : 1 < l) (C : ℕ → ℤ)
    (hpos : ∀ n, 0 < C n)
    (hratio : Tendsto (fun n : ℕ => (n : ℝ) ^ l * rateError l (fun j => (C j : ℝ)) n)
      atTop (nhds 0)) :
    ∃ d : ℕ, 2 ≤ d ∧ l = (d : ℝ) ∧
      ∃ A B : ℚ, 0 < A ∧ ∃ N : ℕ, ∀ n, N ≤ n →
        (C n : ℝ) = (A : ℝ) * risingPow d (n : ℝ) + (B : ℝ) := by
  have hl0 : (0 : ℝ) ≤ l := by linarith
  have hl1 : (1 : ℝ) ≤ l := by linarith
  obtain ⟨K, r, hdecomp, hsub⟩ := exists_residual_decomposition hl C hpos hratio
  have hdiff := residual_forwardDiff_tendsto_zero hl C K r hpos hdecomp hsub hratio
  have hiter : ∀ j : ℕ, Tendsto (iterRealForwardDiff (j + 1) r) atTop (nhds 0) :=
    fun j => iterRealForwardDiff_tendsto_zero_of_first hdiff j
  -- The decomposition of the iterated difference.
  have hFdiff : ∀ (j n : ℕ), 1 ≤ n →
      (iterIntForwardDiff j C n : ℝ)
        = K * (fallingPow l j * rateModel l n / risingPow j (n : ℝ))
          + iterRealForwardDiff j r n := by
    intro j n hn
    rw [iterIntForwardDiff_cast, hdecomp]
    simp only [iterRealForwardDiff_add, iterRealForwardDiff_const_mul]
    rw [iterRealForwardDiff_rateModel l j n hn]
  -- The limit constant is nonzero.
  have hK0 : K ≠ 0 := by
    intro hKz
    have h1 : Tendsto (fun n : ℕ => (iterIntForwardDiff 1 C n : ℝ)) atTop (nhds 0) := by
      have heq : ∀ n : ℕ, 1 ≤ n →
          (iterIntForwardDiff 1 C n : ℝ) = iterRealForwardDiff 1 r n := by
        intro n hn
        rw [hFdiff 1 n hn, hKz]
        ring
      have h2 : Tendsto (fun n : ℕ => iterRealForwardDiff 1 r n) atTop (nhds 0) := hiter 0
      apply h2.congr'
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (heq n hn).symm
    obtain ⟨N, hN⟩ := eventually_constant_of_forwardDiff_eventually_zero C
      (by simpa using eventually_iterIntForwardDiff_eq_zero C 1 h1)
    exact not_eventually_constant hl C hpos hratio N hN
  -- The floor of `l`.
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = ⌊l⌋₊ := ⟨⌊l⌋₊, rfl⟩
  have hm1 : 1 ≤ m := by rw [hmdef]; exact Nat.le_floor (by exact_mod_cast hl1)
  have hmle : (m : ℝ) ≤ l := by rw [hmdef]; exact Nat.floor_le hl0
  have hmlt : l < (m : ℝ) + 1 := by rw [hmdef]; exact Nat.lt_floor_add_one l
  have hjgt : l < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  -- The `(m+1)`-st difference of `C` is eventually zero.
  have hCdiff : Tendsto (fun n : ℕ => (iterIntForwardDiff (m + 1) C n : ℝ)) atTop (nhds 0) := by
    have hsum : Tendsto (fun n : ℕ =>
        K * (fallingPow l (m + 1) * rateModel l n / risingPow (m + 1) (n : ℝ))
          + iterRealForwardDiff (m + 1) r n) atTop (nhds 0) := by
      have h1 := (rateModel_iterDiff_tendsto_zero hl1 (m + 1) hjgt).const_mul K
      have h2 := hiter m
      simpa using h1.add h2
    apply hsum.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hFdiff (m + 1) n hn).symm
  have hzero := eventually_iterIntForwardDiff_eq_zero C (m + 1) hCdiff
  obtain ⟨N₁, hN₁⟩ := eventually_constant_of_forwardDiff_eventually_zero
    (iterIntForwardDiff m C) (by simpa using hzero)
  -- `l` is an integer.
  have hlm : l = (m : ℝ) := by
    by_contra hne
    have hlt : (m : ℝ) < l := lt_of_le_of_ne hmle (Ne.symm hne)
    have hmrdiff : Tendsto (iterRealForwardDiff m r) atTop (nhds 0) := by
      obtain ⟨i, hi⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
      rw [hi]
      exact hiter i
    have hg : Tendsto
        (fun n : ℕ => K * (fallingPow l m * rateModel l n / risingPow m (n : ℝ))) atTop
        (nhds ((iterIntForwardDiff m C N₁ : ℤ) : ℝ)) := by
      have hconst : Tendsto
          (fun n : ℕ => ((iterIntForwardDiff m C N₁ : ℤ) : ℝ) - iterRealForwardDiff m r n)
          atTop (nhds ((iterIntForwardDiff m C N₁ : ℤ) : ℝ)) := by
        simpa using tendsto_const_nhds.sub hmrdiff
      apply hconst.congr'
      filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop N₁] with n hn hnN
      rw [← hN₁ n hnN, hFdiff m n hn]
      ring
    have hPpos : 0 < fallingPow l m := by
      apply Finset.prod_pos
      intro i hi
      simp only [Finset.mem_range] at hi
      have : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hi
      linarith
    have hKpos : (0 : ℝ) < |K| := abs_pos.mpr hK0
    have hatTop : Tendsto
        (fun n : ℕ => |K * (fallingPow l m * rateModel l n / risingPow m (n : ℝ))|)
        atTop atTop := by
      have hbase := rateModel_div_risingPow_atTop hl1 hlt
      have hmul := Filter.Tendsto.const_mul_atTop (mul_pos hKpos hPpos) hbase
      apply hmul.congr'
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hF := rateModel_pos hl0 n
      have hR := risingPow_pos hn0 m
      rw [abs_mul, abs_div, abs_mul, abs_of_pos hPpos, abs_of_pos hF, abs_of_pos hR]
      field_simp
      all_goals ring
    exact not_tendsto_nhds_of_tendsto_atTop hatTop _ hg.abs
  -- Hence `d = m ≥ 2`.
  have hd2 : 2 ≤ m := by
    have : (1 : ℝ) < (m : ℝ) := by rw [← hlm]; exact hl
    exact_mod_cast this
  -- The comparison sequence is the rising factorial over `d!`.
  have hmodel : ∀ n : ℕ, 1 ≤ n →
      rateModel l n = risingPow m (n : ℝ) / ((Nat.factorial m : ℕ) : ℝ) := by
    have hfac : (0 : ℝ) < ((Nat.factorial m : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos m
    intro n
    induction n with
    | zero => intro h; exact absurd h (by omega)
    | succ k ih =>
        intro _
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · rw [rateModel_one]
          have h1 : risingPow m ((1 : ℕ) : ℝ) = ((Nat.factorial m : ℕ) : ℝ) := by
            rw [Nat.cast_one, risingPow_one_eq_factorial]
          rw [h1]
          field_simp
        · have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
          have hshift := risingPow_shift m (k : ℝ)
          rw [rateModel_succ, ih hk, hlm]
          push_cast
          field_simp
          linarith [hshift]
  -- The residual is eventually constant.
  have hrconst : ∃ N : ℕ, ∀ n, N ≤ n → r n = r N := by
    have hmrdiff : Tendsto (iterRealForwardDiff m r) atTop (nhds 0) := by
      obtain ⟨i, hi⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
      rw [hi]
      exact hiter i
    have hkappa : ∀ n : ℕ, 1 ≤ n →
        iterRealForwardDiff m r n
          = ((iterIntForwardDiff m C n : ℤ) : ℝ)
            - K * (fallingPow l m / ((Nat.factorial m : ℕ) : ℝ)) := by
      intro n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hR : (0 : ℝ) < risingPow m (n : ℝ) := risingPow_pos hn0 m
      have hfac : (0 : ℝ) < ((Nat.factorial m : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos m
      rw [hFdiff m n hn, hmodel n hn]
      field_simp
      ring
    have hconstdiff : ∀ᶠ n in atTop, iterRealForwardDiff m r n
        = ((iterIntForwardDiff m C N₁ : ℤ) : ℝ) - K * (fallingPow l m / ((Nat.factorial m : ℕ) : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop N₁] with n hn hnN
      rw [hkappa n hn, hN₁ n hnN]
    have hvanish : ((iterIntForwardDiff m C N₁ : ℤ) : ℝ)
        - K * (fallingPow l m / ((Nat.factorial m : ℕ) : ℝ)) = 0 := by
      have hc : Tendsto (fun _ : ℕ => ((iterIntForwardDiff m C N₁ : ℤ) : ℝ)
          - K * (fallingPow l m / ((Nat.factorial m : ℕ) : ℝ))) atTop (nhds 0) := hmrdiff.congr' hconstdiff
      exact tendsto_nhds_unique tendsto_const_nhds hc
    have hz : ∀ᶠ n in atTop, iterRealForwardDiff m r n = 0 := by
      filter_upwards [hconstdiff] with n hn
      rw [hn, hvanish]
    have hfirst : ∀ᶠ n in atTop, realForwardDiff r n = 0 := by
      obtain ⟨i, hi⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
      exact realForwardDiff_eventually_zero_of_iter hdiff i (by rw [← hi]; exact hz)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hfirst
    refine ⟨N₂, ?_⟩
    intro n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction j with
    | zero => simp
    | succ j ih =>
        have hz2 := hN₂ (N₂ + j) (by omega)
        simp only [realForwardDiff] at hz2
        have hstep : r (N₂ + j + 1) = r (N₂ + j) := by linarith
        rw [show N₂ + (j + 1) = N₂ + j + 1 by omega, hstep, ih (by omega)]
  obtain ⟨N₂, hN₂⟩ := hrconst
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = max N₂ 1 := ⟨_, rfl⟩
  have hNN₂ : N₂ ≤ N := by rw [hNdef]; exact le_max_left _ _
  have hN1 : 1 ≤ N := by rw [hNdef]; exact le_max_right _ _
  have hfacpos : (0 : ℝ) < ((Nat.factorial m : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos m
  obtain ⟨Areal, hAreal⟩ : ∃ a : ℝ, a = K / ((Nat.factorial m : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨Breal, hBreal⟩ : ∃ b : ℝ, b = r N₂ := ⟨_, rfl⟩
  have hprofile : ∀ n, N ≤ n → (C n : ℝ) = Areal * risingPow m (n : ℝ) + Breal := by
    intro n hn
    have hn1 : 1 ≤ n := le_trans hN1 hn
    have hrn : r n = r N₂ := hN₂ n (le_trans hNN₂ hn)
    have h := congrFun hdecomp n
    rw [hmodel n hn1] at h
    rw [h, hrn, hAreal, hBreal]
    field_simp
  -- The leading coefficient is positive.
  have hApos : 0 < Areal := by
    rcases lt_trichotomy Areal 0 with hneg | hzero | hposA
    · exfalso
      obtain ⟨t, ht⟩ := exists_nat_gt ((Breal - 1) / (-Areal))
      obtain ⟨n, hnN, hntr, hn1⟩ : ∃ n : ℕ, N ≤ n ∧ (t : ℝ) ≤ (n : ℝ) ∧ 1 ≤ n := by
        refine ⟨max (max N t) 1, le_trans (le_max_left _ _) (le_max_left _ _), ?_,
          le_max_right _ _⟩
        have : t ≤ max (max N t) 1 := le_trans (le_max_right N t) (le_max_left _ _)
        exact_mod_cast this
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hgt : (Breal - 1) / (-Areal) < (n : ℝ) := lt_of_lt_of_le ht hntr
      have hnlt : Breal - 1 < (-Areal) * (n : ℝ) := by
        rw [div_lt_iff₀ (by linarith)] at hgt
        linarith
      have hRge : (n : ℝ) ≤ risingPow m (n : ℝ) := by
        have ha : (n : ℝ) ^ m ≤ risingPow m (n : ℝ) := pow_le_risingPow hn0.le m
        have hb : (n : ℝ) ≤ (n : ℝ) ^ m := by
          calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (n : ℝ) ^ m := pow_le_pow_right₀ (by exact_mod_cast hn1) (by omega)
        linarith
      have hCn1 : (1 : ℤ) ≤ C n := by have := hpos n; omega
      have hCn : (1 : ℝ) ≤ (C n : ℝ) := by exact_mod_cast hCn1
      have hCval := hprofile n hnN
      have hmul : Areal * risingPow m (n : ℝ) ≤ Areal * (n : ℝ) := by
        nlinarith [mul_nonneg (le_of_lt (neg_pos.mpr hneg)) (sub_nonneg.mpr hRge)]
      linarith [hCval, hmul, hnlt, hCn]
    · exfalso
      apply hK0
      rw [hAreal, div_eq_zero_iff] at hzero
      rcases hzero with h | h
      · exact h
      · exact absurd h (ne_of_gt hfacpos)
    · exact hposA
  -- The rising factorial takes integer values, so the coefficients are rational.
  have hcast1 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
  obtain ⟨PN, hPN⟩ : ∃ z : ℤ, (z : ℝ) = risingPow m (N : ℝ) :=
    ⟨∏ i ∈ Finset.range m, ((N : ℤ) + (i : ℤ)), by
      simp only [risingPow]; push_cast; ring⟩
  obtain ⟨PN1, hPN1⟩ : ∃ z : ℤ, (z : ℝ) = risingPow m ((N : ℝ) + 1) :=
    ⟨∏ i ∈ Finset.range m, (((N : ℤ) + 1) + (i : ℤ)), by
      simp only [risingPow]; push_cast; ring⟩
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hRpos : (0 : ℝ) < risingPow m (N : ℝ) := risingPow_pos hN0 m
  have hmr : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hgap : risingPow m (N : ℝ) < risingPow m ((N : ℝ) + 1) := by
    have hshift := risingPow_shift m (N : ℝ)
    have hstep : (N : ℝ) * risingPow m ((N : ℝ) + 1)
        ≥ (N : ℝ) * risingPow m (N : ℝ) + risingPow m (N : ℝ) := by
      rw [hshift]; nlinarith [hRpos, hmr]
    nlinarith [hstep, hRpos, hN0]
  have hgapne : ((PN1 - PN : ℤ) : ℝ) ≠ 0 := by
    have hlt : (0 : ℝ) < ((PN1 - PN : ℤ) : ℝ) := by
      push_cast
      rw [hPN, hPN1]
      linarith
    exact ne_of_gt hlt
  have h0 := hprofile N le_rfl
  have h1 := hprofile (N + 1) (by omega)
  rw [hcast1, ← hPN1] at h1
  rw [← hPN] at h0
  have hAval : Areal = ((C (N + 1) - C N : ℤ) : ℝ) / ((PN1 - PN : ℤ) : ℝ) := by
    rw [eq_div_iff hgapne]
    push_cast
    push_cast at h0 h1
    linear_combination h0 - h1
  have hBval : Breal = (C N : ℝ) - Areal * (PN : ℝ) := by linarith [h0]
  obtain ⟨A, hA⟩ : ∃ A : ℚ, (A : ℝ) = Areal :=
    ⟨((C (N + 1) - C N : ℤ) : ℚ) / ((PN1 - PN : ℤ) : ℚ), by rw [hAval]; push_cast; ring⟩
  obtain ⟨B, hB⟩ : ∃ B : ℚ, (B : ℝ) = Breal :=
    ⟨(C N : ℚ) - A * ((PN : ℤ) : ℚ), by push_cast; rw [hA, hBval]⟩
  refine ⟨m, hd2, hlm, A, B, ?_, N, ?_⟩
  · have hpos' : (0 : ℝ) < (A : ℝ) := by rw [hA]; exact hApos
    exact_mod_cast hpos'
  · intro n hn
    rw [hA, hB]
    exact hprofile n hn

/-! ## The `λ = 3` specialisation

The tree proves the cubic instance through the `PaperCompleteR20.CubicRate*`
chain.  These two declarations check that the general lemma above really is a
generalisation of that chain: the hypothesis specialises to the tree's
`cubicRatioError` verbatim, and the conclusion to its `risingCubic` profile. -/

theorem rateError_three (C : ℕ → ℝ) (n : ℕ) :
    rateError 3 C n = cubicRatioError C n := rfl

theorem risingPow_three (x : ℝ) : risingPow 3 x = x * (x + 1) * (x + 2) := by
  simp only [risingPow, Finset.prod_range_succ, Finset.prod_range_zero]
  push_cast
  ring

/-- Specialising the general lemma at `λ = 3` recovers the tree's cubic-rate
profile theorem
`PaperCompleteR20.literal_ratio_error_gives_positive_rational_eventual_cubic`. -/
theorem regular_rate_extraction_cubic (C : ℕ → ℤ) (hpos : ∀ n, 0 < C n)
    (hratio : Tendsto (fun n : ℕ => (n : ℝ) ^ 3 *
      cubicRatioError (fun j => (C j : ℝ)) n) atTop (nhds 0)) :
    ∃ A B : ℚ, 0 < A ∧ ∃ N : ℕ, ∀ n, N ≤ n →
      (C n : ℝ) = (A : ℝ) * risingCubic n + (B : ℝ) := by
  have hratio' : Tendsto (fun n : ℕ => (n : ℝ) ^ (3 : ℝ) *
      rateError 3 (fun j => (C j : ℝ)) n) atTop (nhds 0) := by
    apply hratio.congr'
    filter_upwards [] with n
    rw [rateError_three]
    congr 1
    rw [show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  obtain ⟨d, _hd2, hld, A, B, hApos, N, hN⟩ :=
    regular_rate_extraction (by norm_num : (1 : ℝ) < 3) C hpos hratio'
  have hd3 : d = 3 := by exact_mod_cast hld.symm
  subst hd3
  refine ⟨A, B, hApos, N, fun n hn => ?_⟩
  rw [hN n hn, risingPow_three]
  simp [risingCubic]




end ErdosProblems.Erdos243.PaperCompleteR21

end
end Cook13

-- ErdosProblems.Erdos243.PaperCompleteR7.RealTail
section Cook18




/-!
# Analytic part of the canonical tail bridge

The principal analytic assertion is proved, not
postulated: if positive summable terms have successive ratio tending to
zero, their tail divided by the leading term tends to one.

The final theorem derives normalised vanishing from quadratic growth and
an exact tail representation.  It does NOT claim to have constructed the
canonical integer state, proved its integrality, or obtained the sharper
O(1/a_n) expansion required elsewhere in the papers.
-/

namespace ErdosProblems.Erdos243.PaperCompleteR7

open Filter
open scoped BigOperators

noncomputable def realTail (t : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, t (k + n)

theorem realTail_step (t : ℕ → ℝ) (ht : Summable t) (n : ℕ) :
    realTail t n = t n + realTail t (n + 1) := by
  have hs : Summable (fun k : ℕ ↦ t (k + n)) := (summable_nat_add_iff n).mpr ht
  simpa only [realTail, Nat.zero_add, Nat.add_assoc, Nat.add_left_comm,
    Nat.add_comm] using hs.tsum_eq_zero_add

theorem realTail_nonneg (t : ℕ → ℝ) (hpos : ∀ n, 0 ≤ t n) (n : ℕ) :
    0 ≤ realTail t n := by
  exact tsum_nonneg (fun k ↦ hpos (k + n))

theorem realTail_leading_term (t : ℕ → ℝ) (ht : Summable t)
    (hpos : ∀ n, 0 ≤ t n) (n : ℕ) : t n ≤ realTail t n := by
  rw [realTail_step t ht n]
  have hp := realTail_nonneg t hpos (n + 1)
  linarith

theorem realTail_pos (t : ℕ → ℝ) (ht : Summable t)
    (hpos : ∀ n, 0 < t n) (n : ℕ) : 0 < realTail t n :=
  (hpos n).trans_le (realTail_leading_term t ht (fun k ↦ (hpos k).le) n)

/-- A uniform one-step ratio bound on a tail gives the full geometric
majorant.  Both infinite sums in the comparison have summability proofs. -/
theorem realTail_geometric_bound
    (t : ℕ → ℝ) (ht : Summable t) (hpos : ∀ n, 0 ≤ t n)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (N n : ℕ) (hn : N ≤ n)
    (hstep : ∀ j, N ≤ j → t (j + 1) ≤ r * t j) :
    realTail t n ≤ (1 - r)⁻¹ * t n := by
  have hmajor : ∀ k : ℕ, t (k + n) ≤ r ^ k * t n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        calc
          t (k + 1 + n) = t ((k + n) + 1) := by congr 1 <;> omega
          _ ≤ r * t (k + n) := hstep (k + n) (by omega)
          _ ≤ r * (r ^ k * t n) := mul_le_mul_of_nonneg_left ih hr
          _ = r ^ (k + 1) * t n := by rw [pow_succ]; ring
  have hg : HasSum (fun k : ℕ ↦ r ^ k) ((1 - r)⁻¹) :=
    hasSum_geometric_of_abs_lt_one (by rwa [abs_of_nonneg hr])
  have hgm : HasSum (fun k : ℕ ↦ r ^ k * t n) ((1 - r)⁻¹ * t n) :=
    hg.mul_right (t n)
  have hs : Summable (fun k : ℕ ↦ t (k + n)) := (summable_nat_add_iff n).mpr ht
  calc
    realTail t n ≤ ∑' k : ℕ, r ^ k * t n :=
      hs.tsum_le_tsum hmajor hgm.summable
    _ = (1 - r)⁻¹ * t n := hgm.tsum_eq

/-- Positive terms with successive ratio tending to zero have tails
asymptotic to their leading term.  This is a complete analytic lemma,
not a bound supplied as a hypothesis to a formal endpoint. -/
theorem realTail_div_term_tendsto_one
    (t : ℕ → ℝ) (ht : Summable t) (hpos : ∀ n, 0 < t n)
    (hratio : Tendsto (fun n ↦ t (n + 1) / t n) atTop (nhds 0)) :
    Tendsto (fun n ↦ realTail t n / t n) atTop (nhds 1) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let r : ℝ := min (ε / 4) (1 / 4)
  have hrpos : 0 < r := lt_min (by positivity) (by norm_num)
  have hrquarter : r ≤ 1 / 4 := min_le_right _ _
  have hreps : r ≤ ε / 4 := min_le_left _ _
  have hr1 : r < 1 := by linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hratio r hrpos
  have hstep : ∀ j, N ≤ j → t (j + 1) ≤ r * t j := by
    intro j hj
    have hnonneg : 0 ≤ t (j + 1) / t j := div_nonneg (hpos _).le (hpos _).le
    have hh : t (j + 1) / t j < r := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] using hN j hj
    exact (div_le_iff₀ (hpos j)).mp hh.le
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlow : 1 ≤ realTail t n / t n := by
    apply (le_div_iff₀ (hpos n)).mpr
    simpa only [one_mul] using
      realTail_leading_term t ht (fun k ↦ (hpos k).le) n
  have hhigh : realTail t n / t n ≤ (1 - r)⁻¹ := by
    apply (div_le_iff₀ (hpos n)).mpr
    exact realTail_geometric_bound t ht (fun k ↦ (hpos k).le)
      r hrpos.le hr1 N n hn hstep
  have hden : 0 < 1 - r := by linarith
  have hinv : (1 - r)⁻¹ ≤ 1 + 2 * r := by
    rw [← one_div]
    apply (div_le_iff₀ hden).mpr
    have hp : 0 ≤ r * (1 - 2 * r) := mul_nonneg hrpos.le (by linarith)
    nlinarith
  have habs : |realTail t n / t n - 1| < ε := by
    rw [abs_of_nonneg (by linarith : 0 ≤ realTail t n / t n - 1)]
    linarith
  simpa only [Real.dist_eq] using habs

theorem shift_tendsto_atTop (k : ℕ) :
    Tendsto (fun n : ℕ ↦ n + k) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  exact ⟨B, fun n hn ↦ by omega⟩

/-- Strict increase and positivity give the real divergence needed for
reciprocals; it is not inserted as an additional growth assumption. -/
theorem strictMono_nat_cast_tendsto_atTop
    (a : ℕ → ℕ) (ha : StrictMono a) (hpos : ∀ n, 0 < a n) :
    Tendsto (fun n ↦ (a n : ℝ)) atTop atTop := by
  have hlarge : ∀ n, n < a n := by
    intro n
    induction n with
    | zero => exact hpos 0
    | succ n ih =>
        have hs : a n < a (n + 1) := ha (Nat.lt_succ_self n)
        omega
  have hnat : Tendsto a atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    exact ⟨B, fun n hn ↦ hn.trans (hlarge n).le⟩
  exact tendsto_natCast_atTop_atTop.comp hnat

/-- Quadratic denominator growth implies successive reciprocal terms
have ratio zero.  The hypothesis uses the paper's a_(n+1)/a_n^2 ratio. -/
theorem reciprocal_successive_ratio_tendsto_zero
    (a : ℕ → ℕ) (ha : StrictMono a) (hpos : ∀ n, 0 < a n)
    (hgrowth : Tendsto (fun n ↦ (a (n + 1) : ℝ) / (a n : ℝ) ^ 2)
      atTop (nhds 1)) :
    Tendsto (fun n ↦ (1 / (a (n + 1) : ℝ)) / (1 / (a n : ℝ)))
      atTop (nhds 0) := by
  have hinv : Tendsto (fun n ↦ (a n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (strictMono_nat_cast_tendsto_atTop a ha hpos)
  have hq : Tendsto (fun n ↦ (a n : ℝ) ^ 2 / (a (n + 1) : ℝ))
      atTop (nhds 1) := by
    simpa only [inv_div, inv_one] using hgrowth.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have hm := hq.mul hinv
  have hlim : Tendsto
      (fun n ↦ (a n : ℝ) ^ 2 / (a (n + 1) : ℝ) * (a n : ℝ)⁻¹)
      atTop (nhds 0) := by simpa only [one_mul] using hm
  apply hlim.congr'
  exact Filter.Eventually.of_forall fun n ↦ by
    have h0 : (a n : ℝ) ≠ 0 := by exact_mod_cast (hpos n).ne'
    have h1 : (a (n + 1) : ℝ) ≠ 0 := by exact_mod_cast (hpos (n + 1)).ne'
    field_simp [h0, h1]
    <;> ring

/-- The scaled consecutive real-tail ratio tends to one under the
actual growth condition, using only summability of the reciprocal series. -/
theorem scaled_reciprocal_tail_ratio_tendsto_one
    (a : ℕ → ℕ) (ha : StrictMono a) (hpos : ∀ n, 0 < a n)
    (hsum : Summable (fun n ↦ 1 / (a n : ℝ)))
    (hgrowth : Tendsto (fun n ↦ (a (n + 1) : ℝ) / (a n : ℝ) ^ 2)
      atTop (nhds 1)) :
    Tendsto (fun n ↦ (a n : ℝ) * realTail (fun k ↦ 1 / (a k : ℝ)) (n + 1) /
      realTail (fun k ↦ 1 / (a k : ℝ)) n) atTop (nhds 1) := by
  let t : ℕ → ℝ := fun n ↦ 1 / (a n : ℝ)
  have htpos : ∀ n, 0 < t n := fun n ↦ by
    dsimp [t]
    exact one_div_pos.mpr (by exact_mod_cast hpos n)
  have hratio := reciprocal_successive_ratio_tendsto_zero a ha hpos hgrowth
  have hrel : Tendsto (fun n ↦ realTail t n / t n) atTop (nhds 1) :=
    realTail_div_term_tendsto_one t hsum htpos hratio
  have hq : Tendsto (fun n ↦ (a n : ℝ) ^ 2 / (a (n + 1) : ℝ))
      atTop (nhds 1) := by
    simpa only [inv_div, inv_one] using hgrowth.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have hrnext := hrel.comp (shift_tendsto_atTop 1)
  have hlim := (hq.mul hrnext).div hrel (by norm_num : (1 : ℝ) ≠ 0)
  have hlim' : Tendsto (fun n ↦
      ((a n : ℝ) ^ 2 / (a (n + 1) : ℝ)) * (realTail t (n + 1) / t (n + 1)) /
        (realTail t n / t n)) atTop (nhds 1) := by
    simpa only [one_mul, div_one, Function.comp_apply] using hlim
  apply hlim'.congr'
  exact Filter.Eventually.of_forall fun n ↦ by
    have h0 : (a n : ℝ) ≠ 0 := by exact_mod_cast (hpos n).ne'
    have h1 : (a (n + 1) : ℝ) ≠ 0 := by exact_mod_cast (hpos (n + 1)).ne'
    have hx : realTail t n ≠ 0 := (realTail_pos t hsum htpos n).ne'
    dsimp only [t]
    field_simp [h0, h1, hx]
    <;> ring

end ErdosProblems.Erdos243.PaperCompleteR7

end Cook18

-- ErdosProblems.Erdos243.PaperCompleteR7.CanonicalState
section Cook19


/-!
# Constructing the canonical integer state and its analytic hypotheses

The rational sum is supplied by its explicit
integer numerator p and positive natural denominator q; it is NOT replaced
by an assumed integer-tail representation.

The cleared numerator is an explicit integer finite sum.  Its positivity
is derived from the positive real tail.  All casting, exact natural
recurrences, and normalised-vanishing inputs are then concluded.
-/

namespace ErdosProblems.Erdos243.PaperCompleteR7

open Filter
open scoped BigOperators

def prefixProduct (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∏ j ∈ Finset.range n, a j

def clearedIntegerNumerator (a : ℕ → ℕ) (p : ℤ) (q n : ℕ) : ℤ :=
  p * (prefixProduct a n : ℤ) -
    ∑ j ∈ Finset.range n, (q : ℤ) * (prefixProduct a n / a j : ℕ)

def canonicalNaturalNumerator (a : ℕ → ℕ) (p : ℤ) (q n : ℕ) : ℕ :=
  (clearedIntegerNumerator a p q n).toNat

def canonicalDenominator (a : ℕ → ℕ) (q n : ℕ) : ℕ :=
  q * prefixProduct a n

theorem prefixProduct_pos (a : ℕ → ℕ) (ha : ∀ n, 0 < a n) (n : ℕ) :
    0 < prefixProduct a n := by
  exact Finset.prod_pos (fun j _ ↦ ha j)

theorem prefixProduct_succ (a : ℕ → ℕ) (n : ℕ) :
    prefixProduct a (n + 1) = prefixProduct a n * a n := by
  exact Finset.prod_range_succ a n

/-- Each denominator in the prefix divides the prefix product, and the
natural quotient casts to the corresponding real quotient. -/
theorem prefix_quotient_cast (a : ℕ → ℕ) (ha : ∀ n, 0 < a n)
    (n j : ℕ) (hj : j ∈ Finset.range n) :
    ((prefixProduct a n / a j : ℕ) : ℝ) =
      (prefixProduct a n : ℝ) / (a j : ℝ) := by
  have hd : a j ∣ prefixProduct a n := Finset.dvd_prod_of_mem a hj
  have heq : (a j : ℝ) * ((prefixProduct a n / a j : ℕ) : ℝ) =
      (prefixProduct a n : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hd
  have hne : (a j : ℝ) ≠ 0 := by exact_mod_cast (ha j).ne'
  apply (eq_div_iff hne).mpr
  simpa only [mul_comm] using heq

/-- Exact denominator clearing, before any positivity or limiting argument. -/
theorem clearedIntegerNumerator_cast
    (a : ℕ → ℕ) (ha : ∀ n, 0 < a n)
    (p : ℤ) (q : ℕ) (hq : 0 < q) (n : ℕ) :
    (clearedIntegerNumerator a p q n : ℝ) =
      (canonicalDenominator a q n : ℝ) *
        ((p : ℝ) / (q : ℝ) - ∑ j ∈ Finset.range n, 1 / (a j : ℝ)) := by
  have hsum : (∑ j ∈ Finset.range n,
      (q : ℝ) * ((prefixProduct a n / a j : ℕ) : ℝ)) =
      (q : ℝ) * (prefixProduct a n : ℝ) *
        (∑ j ∈ Finset.range n, 1 / (a j : ℝ)) := by
    calc
      (∑ j ∈ Finset.range n,
          (q : ℝ) * ((prefixProduct a n / a j : ℕ) : ℝ)) =
          ∑ j ∈ Finset.range n,
            ((q : ℝ) * (prefixProduct a n : ℝ)) * (1 / (a j : ℝ)) := by
              apply Finset.sum_congr rfl
              intro j hj
              rw [prefix_quotient_cast a ha n j hj]
              ring
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hterm : ∀ j : ℕ,
      (((prefixProduct a n : ℤ) / (a j : ℤ) : ℤ) : ℝ) =
        ((prefixProduct a n / a j : ℕ) : ℝ) := by
    intro j
    norm_cast
  unfold clearedIntegerNumerator canonicalDenominator
  push_cast
  simp only [hterm]
  rw [hsum]
  field_simp [hqne]
  <;> ring

/-- The real tail is the prescribed rational sum minus its exact prefix. -/
theorem realTail_eq_rational_sub_prefix
    (a : ℕ → ℕ) (p : ℤ) (q : ℕ)
    (hs : HasSum (fun n ↦ 1 / (a n : ℝ)) ((p : ℝ) / (q : ℝ))) (n : ℕ) :
    realTail (fun k ↦ 1 / (a k : ℝ)) n =
      (p : ℝ) / (q : ℝ) - ∑ j ∈ Finset.range n, 1 / (a j : ℝ) := by
  have hsplit := hs.summable.sum_add_tsum_nat_add n
  rw [hs.tsum_eq] at hsplit
  change (∑ j ∈ Finset.range n, 1 / (a j : ℝ)) +
    realTail (fun k ↦ 1 / (a k : ℝ)) n = (p : ℝ) / (q : ℝ) at hsplit
  linarith

/-- Positive natural exact states, constructed from the rational series.
No real-limit or integer-tail assumption is hidden in the hypotheses. -/
theorem canonical_integer_tail
    (a : ℕ → ℕ) (ha : ∀ n, 0 < a n)
    (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hs : HasSum (fun n ↦ 1 / (a n : ℝ)) ((p : ℝ) / (q : ℝ))) :
    let C := canonicalNaturalNumerator a p q
    let D := canonicalDenominator a q
    (∀ n, 0 < C n) ∧ (∀ n, 0 < D n) ∧
    (∀ n, C (n + 1) + D n = a n * C n) ∧
    (∀ n, D (n + 1) = a n * D n) ∧
    (∀ n, (C n : ℝ) = (D n : ℝ) * realTail (fun k ↦ 1 / (a k : ℝ)) n) := by
  let C := canonicalNaturalNumerator a p q
  let D := canonicalDenominator a q
  have hdpos : ∀ n, 0 < D n := by
    intro n
    exact Nat.mul_pos hq (prefixProduct_pos a ha n)
  have hreprInt : ∀ n, (clearedIntegerNumerator a p q n : ℝ) =
      (D n : ℝ) * realTail (fun k ↦ 1 / (a k : ℝ)) n := by
    intro n
    rw [clearedIntegerNumerator_cast a ha p q hq n,
      realTail_eq_rational_sub_prefix a p q hs n]
  have hcintpos : ∀ n, 0 < clearedIntegerNumerator a p q n := by
    intro n
    have hreal : (0 : ℝ) < (clearedIntegerNumerator a p q n : ℝ) := by
      rw [hreprInt n]
      apply mul_pos (by exact_mod_cast hdpos n)
      exact realTail_pos _ hs.summable
        (fun k ↦ one_div_pos.mpr (by exact_mod_cast ha k)) n
    exact_mod_cast hreal
  have hcast : ∀ n, (C n : ℤ) = clearedIntegerNumerator a p q n := by
    intro n
    exact Int.toNat_of_nonneg (hcintpos n).le
  have hcpos : ∀ n, 0 < C n := by
    intro n
    have hcc := hcast n
    have hp := hcintpos n
    omega
  have hrep : ∀ n, (C n : ℝ) =
      (D n : ℝ) * realTail (fun k ↦ 1 / (a k : ℝ)) n := by
    intro n
    have hcc : (C n : ℝ) = (clearedIntegerNumerator a p q n : ℝ) := by
      exact_mod_cast hcast n
    exact hcc.trans (hreprInt n)
  have hd : ∀ n, D (n + 1) = a n * D n := by
    intro n
    change q * prefixProduct a (n + 1) = a n * (q * prefixProduct a n)
    rw [prefixProduct_succ]
    ring
  have hc : ∀ n, C (n + 1) + D n = a n * C n := by
    intro n
    have hane : (a n : ℝ) ≠ 0 := by exact_mod_cast (ha n).ne'
    have hreal : (C (n + 1) : ℝ) + (D n : ℝ) = (a n : ℝ) * (C n : ℝ) := by
      rw [hrep (n + 1), hrep n, hd n, Nat.cast_mul,
        realTail_step _ hs.summable n]
      field_simp [hane]
      <;> ring
    exact_mod_cast hreal
  exact ⟨hcpos, hdpos, hc, hd, hrep⟩

end ErdosProblems.Erdos243.PaperCompleteR7

end Cook19

-- ErdosProblems.Erdos243.PaperCompleteR7.QuantitativeTail
section Cook20



/-!
# The quantitative canonical-tail lemma

Formal targets for the whole long-record `res:tailratio`.
The O(1/a_n) conclusion has an explicit eventual constant 16.  The growth
bound is first proved as an exact binary-power inequality, and then
converted to the exponential notation of the paper.
-/

namespace ErdosProblems.Erdos243.PaperCompleteR7

open Filter

/-- Quantitative tail comparison under the stated quadratic growth.
This is stronger than merely proving the scaled tail ratio tends to one. -/
theorem quantitative_reciprocal_tail_ratio
    (a : ℕ → ℕ) (ha : StrictMono a) (hpos : ∀ n, 0 < a n)
    (hs : Summable (fun n ↦ 1 / (a n : ℝ)))
    (hgrowth : Tendsto (fun n ↦ (a (n + 1) : ℝ) / (a n : ℝ) ^ 2)
      atTop (nhds 1)) :
    ∃ N, ∀ n, N ≤ n →
      |(a n : ℝ) * realTail (fun k ↦ 1 / (a k : ℝ)) (n + 1) /
          realTail (fun k ↦ 1 / (a k : ℝ)) n -
        (a n : ℝ) ^ 2 / (a (n + 1) : ℝ)| ≤ 16 / (a n : ℝ) := by
  let t : ℕ → ℝ := fun n ↦ 1 / (a n : ℝ)
  let b : ℕ → ℝ := fun n ↦ (a n : ℝ) * realTail t n
  have hap : ∀ n, (0 : ℝ) < (a n : ℝ) := fun n ↦ by exact_mod_cast hpos n
  have htp : ∀ n, 0 < t n := fun n ↦ one_div_pos.mpr (hap n)
  have hq : Tendsto (fun n ↦ (a n : ℝ) ^ 2 / (a (n + 1) : ℝ))
      atTop (nhds 1) := by
    simpa only [inv_div, inv_one] using hgrowth.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  obtain ⟨Nq, hNq⟩ := Metric.tendsto_atTop.mp hq 1 (by norm_num)
  have hqb : ∀ n, Nq ≤ n → (a n : ℝ) ^ 2 / (a (n + 1) : ℝ) ≤ 2 := by
    intro n hn
    have hh := hNq n hn
    rw [Real.dist_eq] at hh
    have := (abs_lt.mp hh).2
    linarith
  have hr := reciprocal_successive_ratio_tendsto_zero a ha hpos hgrowth
  obtain ⟨Nr, hNr⟩ := Metric.tendsto_atTop.mp hr (1 / 2) (by norm_num)
  have hstep : ∀ n, Nr ≤ n → t (n + 1) ≤ (1 / 2) * t n := by
    intro n hn
    have hp : 0 ≤ t (n + 1) / t n := div_nonneg (htp _).le (htp _).le
    have hlt : t (n + 1) / t n < 1 / 2 := by
      have h := hNr n hn
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤
          1 / (a (n + 1) : ℝ) / (1 / (a n : ℝ)))] at h
      exact h
    exact (div_le_iff₀ (htp n)).mp hlt.le
  have htail : ∀ n, Nr ≤ n → realTail t n ≤ 2 / (a n : ℝ) := by
    intro n hn
    have hh := realTail_geometric_bound t hs (fun j ↦ (htp j).le)
      (1 / 2) (by norm_num) (by norm_num) Nr n hn hstep
    rw [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at hh
    calc realTail t n ≤ 2 * t n := hh
      _ = 2 / (a n : ℝ) := by dsimp only [t]; ring
  have hb1 : ∀ n, 1 ≤ b n := by
    intro n
    have hlead := realTail_leading_term t hs (fun j ↦ (htp j).le) n
    have hh := mul_le_mul_of_nonneg_left hlead (hap n).le
    have hcancel : (a n : ℝ) * t n = 1 := by
      dsimp [t]
      field_simp [(hap n).ne']
    simpa only [hcancel] using hh
  let N := max Nq Nr
  have hberr : ∀ n, N ≤ n → b n - 1 ≤ 4 / (a n : ℝ) := by
    intro n hn
    have hid : b n - 1 = (a n : ℝ) * realTail t (n + 1) := by
      dsimp [b]
      rw [realTail_step t hs n]
      dsimp [t]
      field_simp [(hap n).ne']
      <;> ring
    rw [hid]
    have ht := htail (n + 1) (by dsimp [N] at hn; omega)
    calc
      (a n : ℝ) * realTail t (n + 1) ≤ (a n : ℝ) * (2 / (a (n + 1) : ℝ)) :=
        mul_le_mul_of_nonneg_left ht (hap n).le
      _ = (2 * ((a n : ℝ) ^ 2 / (a (n + 1) : ℝ))) / (a n : ℝ) := by
        field_simp [(hap n).ne', (hap (n + 1)).ne']
        <;> ring
      _ ≤ 4 / (a n : ℝ) := by
        apply (div_le_div_iff₀ (hap n) (hap n)).mpr
        have hh := hqb n (by dsimp [N] at hn; omega)
        nlinarith [mul_nonneg (hap n).le (show 0 ≤ 2 -
          (a n : ℝ) ^ 2 / (a (n + 1) : ℝ) by linarith)]
  refine ⟨N, fun n hn ↦ ?_⟩
  have hbpos : 0 < b n := lt_of_lt_of_le (by norm_num) (hb1 n)
  have hqnonneg : 0 ≤ (a n : ℝ) ^ 2 / (a (n + 1) : ℝ) :=
    div_nonneg (sq_nonneg _) (hap _).le
  have hqdiv : (a n : ℝ) ^ 2 / (a (n + 1) : ℝ) / b n ≤ 2 := by
    apply (div_le_iff₀ hbpos).mpr
    have hqq := hqb n (by dsimp [N] at hn; omega)
    have hb := hb1 n
    nlinarith
  have hnexterr : b (n + 1) - 1 ≤ 4 / (a n : ℝ) := by
    have hh := hberr (n + 1) (by omega)
    apply hh.trans
    apply (div_le_div_iff₀ (hap (n + 1)) (hap n)).mpr
    have hmono : (a n : ℝ) ≤ (a (n + 1) : ℝ) := by
      exact_mod_cast (ha (Nat.lt_succ_self n)).le
    linarith
  have hdiff : |b (n + 1) - b n| ≤ 8 / (a n : ℝ) := by
    have h0 := hb1 n
    have h1 := hb1 (n + 1)
    have he := hberr n hn
    have hnz : 0 ≤ 4 / (a n : ℝ) := div_nonneg (by norm_num) (hap n).le
    have hrel : (8 : ℝ) / (a n : ℝ) = 2 * (4 / (a n : ℝ)) := by ring
    rw [abs_le]
    constructor <;> linarith
  have hid : (a n : ℝ) * realTail t (n + 1) / realTail t n -
        (a n : ℝ) ^ 2 / (a (n + 1) : ℝ) =
      ((a n : ℝ) ^ 2 / (a (n + 1) : ℝ) / b n) * (b (n + 1) - b n) := by
    have hx : realTail t n ≠ 0 := (realTail_pos t hs htp n).ne'
    dsimp [b]
    field_simp [(hap n).ne', (hap (n + 1)).ne', hx]
    <;> ring
  rw [hid, abs_mul, abs_of_nonneg (div_nonneg hqnonneg hbpos.le)]
  calc
    ((a n : ℝ) ^ 2 / (a (n + 1) : ℝ) / b n) * |b (n + 1) - b n|
        ≤ 2 * (8 / (a n : ℝ)) :=
      mul_le_mul hqdiv hdiff (abs_nonneg _) (by norm_num)
    _ = 16 / (a n : ℝ) := by ring

/-- Explicit double-exponential lower bound with no asymptotic premise
other than the original ratio limit. -/
theorem quadratic_growth_binary_lower_bound
    (a : ℕ → ℕ) (ha : StrictMono a) (hpos : ∀ n, 0 < a n)
    (hgrowth : Tendsto (fun n ↦ (a (n + 1) : ℝ) / (a n : ℝ) ^ 2)
      atTop (nhds 1)) :
    ∃ N, ∀ k : ℕ, 2 * (2 : ℝ) ^ ((2 : ℕ) ^ k) ≤ (a (N + k) : ℝ) := by
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hgrowth (1 / 2) (by norm_num)
  have hstep : ∀ n, N0 ≤ n → (a n : ℝ) ^ 2 ≤ 2 * (a (n + 1) : ℝ) := by
    intro n hn
    have hh := hN0 n hn
    rw [Real.dist_eq] at hh
    have hlo := (abs_lt.mp hh).1
    have hap : (0 : ℝ) < (a n : ℝ) := by exact_mod_cast hpos n
    have hratio : (1 / 2 : ℝ) ≤ (a (n + 1) : ℝ) / (a n : ℝ) ^ 2 := by linarith
    have hmul := (le_div_iff₀ (pow_pos hap 2)).mp hratio
    linarith
  have hnat : ∀ n, n < a n := by
    intro n
    induction n with
    | zero => exact hpos 0
    | succ n ih =>
        have hh : a n < a (n + 1) := ha (Nat.lt_succ_self n)
        omega
  let N := max N0 3
  refine ⟨N, fun k ↦ ?_⟩
  induction k with
  | zero =>
      have h4 : 4 ≤ a N := by have hh := hnat N; dsimp [N] at *; omega
      norm_num only [pow_zero, pow_one, Nat.add_zero]
      exact_mod_cast h4
  | succ k ih =>
      have hg := hstep (N + k) (by dsimp [N]; omega)
      have hp : 0 ≤ 2 * (2 : ℝ) ^ ((2 : ℕ) ^ k) := by positivity
      have hsq := mul_self_le_mul_self hp ih
      have heq : (2 : ℝ) ^ ((2 : ℕ) ^ (k + 1)) =
          ((2 : ℝ) ^ ((2 : ℕ) ^ k)) ^ 2 := by
        rw [pow_succ, pow_mul]
      rw [heq]
      have hi : N + (k + 1) = N + k + 1 := by omega
      rw [hi]
      nlinarith

/-- The exponential form printed in `res:tailratio`. -/
theorem quadratic_growth_exponential_lower_bound
    (a : ℕ → ℕ) (ha : StrictMono a) (hpos : ∀ n, 0 < a n)
    (hgrowth : Tendsto (fun n ↦ (a (n + 1) : ℝ) / (a n : ℝ) ^ 2)
      atTop (nhds 1)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N, ∀ n, N ≤ n →
      Real.exp (c * (2 : ℝ) ^ n) ≤ (a n : ℝ) := by
  obtain ⟨N, hN⟩ := quadratic_growth_binary_lower_bound a ha hpos hgrowth
  let c : ℝ := Real.log 2 / (2 : ℝ) ^ N
  have hc : 0 < c := div_pos (Real.log_pos (by norm_num)) (by positivity)
  refine ⟨c, hc, N, fun n hn ↦ ?_⟩
  let k := n - N
  have hnk : N + k = n := Nat.add_sub_of_le hn
  have hexp : Real.exp ((2 : ℝ) ^ k * Real.log 2) =
      (2 : ℝ) ^ ((2 : ℕ) ^ k) := by
    have hh := Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 2) ((2 : ℕ) ^ k))
    rw [Real.log_pow] at hh
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
  have hexponent : c * (2 : ℝ) ^ n = (2 : ℝ) ^ k * Real.log 2 := by
    rw [← hnk, pow_add]
    dsimp [c]
    field_simp
    <;> ring
  rw [hexponent, hexp]
  have hb := hN k
  rw [hnk] at hb
  have hp : 0 ≤ (2 : ℝ) ^ ((2 : ℕ) ^ k) := by positivity
  linarith

/-- Both conclusions of the displayed canonical-tail lemma.  The
asymptotic error is stated by its stronger explicit eventual constant;
1+gamma is exactly a_n^2/a_(n+1). -/
theorem canonical_tail_ratio_quantitative
    (a : ℕ → ℕ) (ha : StrictMono a) (hpos : ∀ n, 0 < a n)
    (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hs : HasSum (fun n ↦ 1 / (a n : ℝ)) ((p : ℝ) / (q : ℝ)))
    (hgrowth : Tendsto (fun n ↦ (a (n + 1) : ℝ) / (a n : ℝ) ^ 2)
      atTop (nhds 1)) :
    let C := canonicalNaturalNumerator a p q
    (∃ N, ∀ n, N ≤ n →
      |(C (n + 1) : ℝ) / (C n : ℝ) -
        (a n : ℝ) ^ 2 / (a (n + 1) : ℝ)| ≤ 16 / (a n : ℝ)) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ N, ∀ n, N ≤ n →
      Real.exp (c * (2 : ℝ) ^ n) ≤ (a n : ℝ)) := by
  let C := canonicalNaturalNumerator a p q
  let D := canonicalDenominator a q
  obtain ⟨hcpos, hdpos, hc, hd, hrep⟩ := canonical_integer_tail a hpos p q hq hs
  refine ⟨?_, quadratic_growth_exponential_lower_bound a ha hpos hgrowth⟩
  obtain ⟨N, hN⟩ := quantitative_reciprocal_tail_ratio a ha hpos hs.summable hgrowth
  refine ⟨N, fun n hn ↦ ?_⟩
  have heq : (C (n + 1) : ℝ) / (C n : ℝ) =
      (a n : ℝ) * realTail (fun k ↦ 1 / (a k : ℝ)) (n + 1) /
        realTail (fun k ↦ 1 / (a k : ℝ)) n := by
    rw [hrep (n + 1), hrep n, hd n, Nat.cast_mul]
    have hdne : ((canonicalDenominator a q n : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (hdpos n).ne'
    have hx : realTail (fun k ↦ 1 / (a k : ℝ)) n ≠ 0 :=
      (realTail_pos _ hs.summable (fun k ↦ one_div_pos.mpr
        (by exact_mod_cast hpos k)) n).ne'
    field_simp [hdne, hx]
    <;> ring
  rw [heq]
  exact hN n hn

end ErdosProblems.Erdos243.PaperCompleteR7

end Cook20

-- ErdosProblems.Erdos243.PaperCompleteR21.NonintegralRegularRate
section Cook21
-- Modified: expose local lemmas for the quartic application. Original source: see NOTICE.
-- SPDX-FileCopyrightText: 2026 Will Cook
-- SPDX-License-Identifier: Apache-2.0




noncomputable section

namespace ErdosProblems.Erdos243.PaperCompleteR21

open Filter
open ErdosProblems.Erdos243.PaperCompleteR7

theorem regular_rate_gives_quadratic_growth
    (a : ℕ → ℕ) (l : ℝ) (hl : 1 < l)
    (hrate : Tendsto (fun n : ℕ => (n : ℝ) ^ l *
      ((a n : ℝ) ^ 2 / (a (n + 1) : ℝ) - (1 + l / (n : ℝ))))
      atTop (nhds 0)) :
    Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ) ^ 2)
      atTop (nhds 1) := by
  have hbase : Tendsto (fun n : ℕ => (n : ℝ) ^ l) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) ^ l)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hbase
  have herr : Tendsto (fun n : ℕ =>
      (a n : ℝ) ^ 2 / (a (n + 1) : ℝ) - (1 + l / (n : ℝ)))
      atTop (nhds 0) := by
    have hprod := hrate.mul hinv
    simp only [mul_zero] at hprod
    apply hprod.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hpow : (n : ℝ) ^ l ≠ 0 :=
      (Real.rpow_pos_of_pos (by exact_mod_cast hn) l).ne'
    field_simp [hpow]
  have hinvN : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hmodel : Tendsto (fun n : ℕ => 1 + l / (n : ℝ))
      atTop (nhds 1) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := l)).mul hinvN)
  have hq : Tendsto (fun n : ℕ => (a n : ℝ) ^ 2 / (a (n + 1) : ℝ))
      atTop (nhds 1) := by
    convert herr.add hmodel using 1 <;> ring
  simpa only [inv_div, inv_one] using hq.inv₀ (by norm_num : (1 : ℝ) ≠ 0)

theorem rpow_over_denominator_tendsto_zero
    (a : ℕ → ℕ) (ha : StrictMono a) (hpos : ∀ n, 0 < a n) (l : ℝ)
    (hl : 0 ≤ l)
    (hgrowth : Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ) ^ 2)
      atTop (nhds 1)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ l / (a n : ℝ)) atTop (nhds 0) := by
  let u : ℕ → ℝ := fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ l / (a n : ℝ)
  have hu : ∀ n, 0 < u n := by
    intro n
    exact div_pos (Real.rpow_pos_of_pos (by positivity) _)
      (by exact_mod_cast hpos n)
  have hnlarge : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (shift_tendsto_atTop 1)
  have hninv := tendsto_inv_atTop_zero.comp hnlarge
  have hlinear : Tendsto
      (fun n : ℕ => ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
      atTop (nhds 1) := by
    have hh : Tendsto (fun n : ℕ => 1 + ((n + 1 : ℕ) : ℝ)⁻¹)
        atTop (nhds 1) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add hninv
    apply hh.congr'
    filter_upwards [] with n
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hn]
    ring
  have hrecip := reciprocal_successive_ratio_tendsto_zero a ha hpos hgrowth
  have hratio : Tendsto (fun n : ℕ => u (n + 1) / u n) atTop (nhds 0) := by
    have hrpow : Tendsto
        (fun n : ℕ => (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ l)
        atTop (nhds 1) := by
      simpa using hlinear.rpow_const (Or.inl (by norm_num : (1 : ℝ) ≠ 0))
    have hz := hrpow.mul hrecip
    simp only [one_mul] at hz
    apply hz.congr'
    filter_upwards [] with n
    have h0 : (a n : ℝ) ≠ 0 := by exact_mod_cast (hpos n).ne'
    have h1 : (a (n + 1) : ℝ) ≠ 0 := by exact_mod_cast (hpos (n + 1)).ne'
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hp : ((n + 1 : ℕ) : ℝ) ^ l ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) l).ne'
    dsimp [u]
    rw [Real.div_rpow (by positivity) (by positivity) l]
    field_simp [h0, h1, hn, hp]
  have huSummable : Summable u := by
    apply summable_of_ratio_test_tendsto_lt_one (by norm_num : (0 : ℝ) < 1)
    · exact Filter.Eventually.of_forall fun n => (hu n).ne'
    · apply hratio.congr'
      exact Filter.Eventually.of_forall fun n => by
        simp only [Real.norm_eq_abs, abs_of_pos (hu (n + 1)), abs_of_pos (hu n)]
  have hu0 := huSummable.tendsto_atTop_zero
  apply squeeze_zero
    (fun n : ℕ => div_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)) _ hu0
  intro n
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ n) hl

theorem summable_reciprocal_of_quadratic_growth
    (a : ℕ → ℕ) (ha : StrictMono a) (hpos : ∀ n, 0 < a n)
    (hgrowth : Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ) ^ 2)
      atTop (nhds 1)) :
    Summable (fun n : ℕ => 1 / (a n : ℝ)) := by
  have hr := reciprocal_successive_ratio_tendsto_zero a ha hpos hgrowth
  apply summable_of_ratio_test_tendsto_lt_one (by norm_num : (0 : ℝ) < 1)
  · exact Filter.Eventually.of_forall fun n => by
      have han : (a n : ℝ) ≠ 0 := by exact_mod_cast (hpos n).ne'
      simp [han]
  · apply hr.congr'
    exact Filter.Eventually.of_forall fun n => by
      have hn : (0 : ℝ) < (a n : ℝ) := by exact_mod_cast hpos n
      have hn1 : (0 : ℝ) < (a (n + 1) : ℝ) := by exact_mod_cast hpos (n + 1)
      simp only [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hn),
        abs_of_pos (one_div_pos.mpr hn1)]

theorem canonical_numerator_rate_error
    (a : ℕ → ℕ) (ha : StrictMono a) (hpos : ∀ n, 0 < a n)
    (p : ℤ) (q : ℕ) (hq : 0 < q) (l : ℝ) (hl : 1 < l)
    (hs : HasSum (fun n : ℕ => 1 / (a n : ℝ)) ((p : ℝ) / (q : ℝ)))
    (hrate : Tendsto (fun n : ℕ => (n : ℝ) ^ l *
      ((a n : ℝ) ^ 2 / (a (n + 1) : ℝ) - (1 + l / (n : ℝ))))
      atTop (nhds 0)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ l * rateError l
      (fun j => (canonicalNaturalNumerator a p q j : ℝ)) n)
      atTop (nhds 0) := by
  let C := canonicalNaturalNumerator a p q
  have hgrowth := regular_rate_gives_quadratic_growth a l hl hrate
  obtain ⟨N, hN⟩ :=
    (canonical_tail_ratio_quantitative a ha hpos p q hq hs hgrowth).1
  have hpoly := rpow_over_denominator_tendsto_zero a ha hpos l (by linarith) hgrowth
  have hupper : Tendsto (fun n : ℕ =>
      16 * ((n : ℝ) ^ l / (a n : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero] using hpoly.const_mul 16
  have htail : Tendsto (fun n : ℕ => (n : ℝ) ^ l *
      ((C (n + 1) : ℝ) / (C n : ℝ) -
        (a n : ℝ) ^ 2 / (a (n + 1) : ℝ))) atTop (nhds 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero'
      (g := fun n : ℕ => 16 * ((n : ℝ) ^ l / (a n : ℝ)))
    · filter_upwards [] with n
      exact abs_nonneg _
    · filter_upwards [eventually_ge_atTop N] with n hn
      simp only [Function.comp_apply]
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      have hh := mul_le_mul_of_nonneg_left (hN n hn)
        (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) l)
      calc
        (n : ℝ) ^ l *
            |(C (n + 1) : ℝ) / (C n : ℝ) -
              (a n : ℝ) ^ 2 / (a (n + 1) : ℝ)|
            ≤ (n : ℝ) ^ l * (16 / (a n : ℝ)) := hh
        _ = 16 * ((n : ℝ) ^ l / (a n : ℝ)) := by ring
    · exact hupper
  have hsum := htail.add hrate
  simp only [add_zero] at hsum
  apply hsum.congr'
  filter_upwards [] with n
  simp only [rateError, C]
  ring

/-- A nonintegral regular-rate coefficient above one excludes a rational
reciprocal sum for a zero-indexed positive strictly increasing sequence.
The asymptotic is evaluated at the original index; a one-based finite-prefix
bridge is a separate statement. -/
theorem nonintegral_regular_rate_irrational_of_hasSum
    (a : ℕ → ℕ) (ha : StrictMono a) (hpos : ∀ n, 0 < a n)
    (l : ℝ) (hl : 1 < l) (hnonint : ∀ d : ℕ, l ≠ (d : ℝ))
    (hrate : Tendsto (fun n : ℕ => (n : ℝ) ^ l *
      ((a n : ℝ) ^ 2 / (a (n + 1) : ℝ) - (1 + l / (n : ℝ))))
      atTop (nhds 0))
    (Sv : ℝ) (hS : HasSum (fun n : ℕ => 1 / (a n : ℝ)) Sv) :
    Irrational Sv := by
  rintro ⟨q, hq⟩
  have hS' : HasSum (fun n : ℕ => 1 / (a n : ℝ)) ((q.num : ℝ) / (q.den : ℝ)) := by
    rw [show ((q.num : ℝ) / (q.den : ℝ)) = (q : ℝ) from (Rat.cast_def q).symm, hq]
    exact hS
  have hCpos := (canonical_integer_tail a hpos q.num q.den q.pos hS').1
  have hpos' : ∀ n, 0 < ((canonicalNaturalNumerator a q.num q.den n : ℤ)) := by
    intro n
    exact_mod_cast hCpos n
  have hCrate := canonical_numerator_rate_error a ha hpos q.num q.den q.pos l hl hS' hrate
  obtain ⟨d, _, hld, _⟩ := regular_rate_extraction hl
    (fun n => (canonicalNaturalNumerator a q.num q.den n : ℤ)) hpos'
    (by simpa only [Int.cast_natCast] using hCrate)
  exact hnonint d hld

/-- Irrationality of the reciprocal sum at every nonintegral regular rate
`l > 1`, under the sharp `o(n⁻ˡ)` ratio remainder. The summability of the
reciprocal sequence is derived from the rate and strict increase. -/
theorem nonintegral_regular_rate_irrational
    (a : ℕ → ℕ) (ha : StrictMono a) (hpos : ∀ n, 0 < a n)
    (l : ℝ) (hl : 1 < l) (hnonint : ∀ d : ℕ, l ≠ (d : ℝ))
    (hrate : Tendsto (fun n : ℕ => (n : ℝ) ^ l *
      ((a n : ℝ) ^ 2 / (a (n + 1) : ℝ) - (1 + l / (n : ℝ))))
      atTop (nhds 0)) :
    Irrational (∑' n : ℕ, 1 / (a n : ℝ)) := by
  have hgrowth := regular_rate_gives_quadratic_growth a l hl hrate
  have hs := summable_reciprocal_of_quadratic_growth a ha hpos hgrowth
  exact nonintegral_regular_rate_irrational_of_hasSum a ha hpos l hl hnonint
    hrate _ hs.hasSum



end ErdosProblems.Erdos243.PaperCompleteR21

end
end Cook21

-- ErdosProblems.Shared.DirichletPoleComparison
section Cook22



/-!
# Two simple poles exclude a squared comparison of Dirichlet series

Let `a, g, b, m : ℕ → ℝ` be nonnegative with

* `a ≤ g ⋆ b` and `g ⋆ g ≤ m` coefficientwise (Dirichlet convolution, `n ≠ 0`),
* `g ≤ a`, and the partial sums of `∑ b(n) / n` bounded by `B`.

If the Dirichlet series of `a` and of `m` both have a simple pole at `s = 1`
(`(s - 1) L(a, s) → r_a > 0` and `(s - 1) L(m, s) → r_m ≠ 0` as `s → 1⁺`), this is
impossible.  Indeed, for real `s > 1` near `1`,

`L(a, s) ^ 2 ≤ (L(g, s) L(b, s)) ^ 2 ≤ B ^ 2 L(g ⋆ g, s) ≤ B ^ 2 L(m, s)`,

so `((s - 1) L(a, s)) ^ 2 ≤ B ^ 2 (s - 1) · (s - 1) L(m, s)`; the left side tends to
`r_a ^ 2 > 0` and the right side to `0`.

This is the analytic core of the classical proof that a non-square element of a number
field is a non-square modulo infinitely many degree-one primes: `a` counts the ideals of
the base field, `m` those of the quadratic extension, `g` the ideals built from split
degree-one primes and `b` the rest.  Summability of the two series near `s = 1` is not
assumed: it follows from the nonzero limits, since a divergent series has `tsum = 0`.
-/

noncomputable section

namespace ErdosProblems.Shared.DirichletPole

open Filter Topology
open scoped LSeries.notation

/-- The real term `f n / n ^ s` of a Dirichlet series, with the `n = 0` term removed. -/
def rterm (f : ℕ → ℝ) (s : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else f n / (n : ℝ) ^ s

/-- Dirichlet convolution of real sequences. -/
def dconv (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ x ∈ n.divisorsAntidiagonal, f x.1 * g x.2

theorem term_ofReal (f : ℕ → ℝ) (s : ℝ) (n : ℕ) :
    LSeries.term (fun k => (f k : ℂ)) (s : ℂ) n = ((rterm f s n : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [rterm]
  · rw [LSeries.term_of_ne_zero hn, rterm, if_neg hn, Complex.ofReal_div,
      Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]

theorem LSeries_ofReal (f : ℕ → ℝ) (s : ℝ) :
    LSeries (fun k => (f k : ℂ)) (s : ℂ) = ((∑' n, rterm f s n : ℝ) : ℂ) := by
  rw [LSeries, Complex.ofReal_tsum]
  exact tsum_congr fun n => term_ofReal f s n

theorem LSeriesSummable_ofReal_iff (f : ℕ → ℝ) (s : ℝ) :
    LSeriesSummable (fun k => (f k : ℂ)) (s : ℂ) ↔ Summable (rterm f s) := by
  rw [LSeriesSummable, ← Complex.summable_ofReal]
  exact summable_congr fun n => term_ofReal f s n

theorem convolution_ofReal (f g : ℕ → ℝ) :
    ((fun k => (f k : ℂ)) ⍟ (fun k => (g k : ℂ))) = fun n => ((dconv f g n : ℝ) : ℂ) := by
  rw [LSeries.convolution_def]
  funext n
  simp [dconv]

theorem rterm_nonneg {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (s : ℝ) (n : ℕ) :
    0 ≤ rterm f s n := by
  unfold rterm
  split_ifs
  · exact le_rfl
  · exact div_nonneg (hf n) (Real.rpow_nonneg (Nat.cast_nonneg n) s)

theorem rterm_mono {f g : ℕ → ℝ} (h : ∀ n, n ≠ 0 → f n ≤ g n) (s : ℝ) (n : ℕ) :
    rterm f s n ≤ rterm g s n := by
  unfold rterm
  split_ifs with hn
  · exact le_rfl
  · exact div_le_div_of_nonneg_right (h n hn) (Real.rpow_nonneg (Nat.cast_nonneg n) s)

theorem rterm_le_div {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) {s : ℝ} (hs : 1 ≤ s) (n : ℕ) :
    rterm f s n ≤ f n / n := by
  unfold rterm
  split_ifs with hn
  · subst hn
    simp
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hpow : (n : ℝ) ≤ (n : ℝ) ^ s := by
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le hn1 hs
    exact div_le_div_of_nonneg_left (hf n) (by linarith) hpow

/-- The real Dirichlet series of a convolution is the product of the two series. -/
theorem summable_and_tsum_rterm_dconv {f g : ℕ → ℝ} {s : ℝ}
    (hf : Summable (rterm f s)) (hg : Summable (rterm g s)) :
    Summable (rterm (dconv f g) s) ∧
      ∑' n, rterm (dconv f g) s n = (∑' n, rterm f s n) * (∑' n, rterm g s n) := by
  have hf' : LSeriesSummable (fun k => (f k : ℂ)) (s : ℂ) :=
    (LSeriesSummable_ofReal_iff f s).mpr hf
  have hg' : LSeriesSummable (fun k => (g k : ℂ)) (s : ℂ) :=
    (LSeriesSummable_ofReal_iff g s).mpr hg
  have hconv := LSeries_convolution' hf' hg'
  have hsum := LSeriesSummable.convolution hf' hg'
  rw [convolution_ofReal] at hconv hsum
  refine ⟨(LSeriesSummable_ofReal_iff _ s).mp hsum, ?_⟩
  rw [LSeries_ofReal, LSeries_ofReal, LSeries_ofReal] at hconv
  exact_mod_cast hconv

/-- The comparison at one real `s ≥ 1` where the series of `a` and `m` converge. -/
theorem sq_tsum_le {a g b m : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (hg : ∀ n, 0 ≤ g n) (hb : ∀ n, 0 ≤ b n)
    (hga : ∀ n, g n ≤ a n)
    (h1 : ∀ n, n ≠ 0 → a n ≤ dconv g b n)
    (h2 : ∀ n, n ≠ 0 → dconv g g n ≤ m n)
    (B : ℝ) (h3 : ∀ X : ℕ, ∑ n ∈ Finset.range X, b n / n ≤ B)
    {s : ℝ} (hs : 1 ≤ s) (hsa : Summable (rterm a s)) (hsm : Summable (rterm m s)) :
    (∑' n, rterm a s n) ^ 2 ≤ B ^ 2 * ∑' n, rterm m s n := by
  have hsg : Summable (rterm g s) :=
    Summable.of_nonneg_of_le (rterm_nonneg hg s)
      (fun n => rterm_mono (fun k _ => hga k) s n) hsa
  have hdivnn : ∀ n, 0 ≤ b n / (n : ℝ) := fun n => div_nonneg (hb n) (Nat.cast_nonneg n)
  have hsdiv : Summable (fun n => b n / (n : ℝ)) := summable_of_sum_range_le hdivnn h3
  have hsb : Summable (rterm b s) :=
    Summable.of_nonneg_of_le (rterm_nonneg hb s) (rterm_le_div hb hs) hsdiv
  have hBs : ∑' n, rterm b s n ≤ B :=
    (Summable.tsum_le_tsum (rterm_le_div hb hs) hsb hsdiv).trans
      (Real.tsum_le_of_sum_range_le hdivnn h3)
  obtain ⟨hsgb, hgb⟩ := summable_and_tsum_rterm_dconv hsg hsb
  obtain ⟨hsgg, hgg⟩ := summable_and_tsum_rterm_dconv hsg hsg
  have hA_le : ∑' n, rterm a s n ≤ ∑' n, rterm (dconv g b) s n :=
    Summable.tsum_le_tsum (rterm_mono h1 s) hsa hsgb
  have hGG_le : ∑' n, rterm (dconv g g) s n ≤ ∑' n, rterm m s n :=
    Summable.tsum_le_tsum (rterm_mono h2 s) hsgg hsm
  have hA0 : 0 ≤ ∑' n, rterm a s n := tsum_nonneg (rterm_nonneg ha s)
  have hG0 : 0 ≤ ∑' n, rterm g s n := tsum_nonneg (rterm_nonneg hg s)
  have hB0 : 0 ≤ B := by simpa using h3 0
  rw [hgb] at hA_le
  rw [hgg] at hGG_le
  have hAGB : ∑' n, rterm a s n ≤ (∑' n, rterm g s n) * B :=
    hA_le.trans (mul_le_mul_of_nonneg_left hBs hG0)
  calc (∑' n, rterm a s n) ^ 2 ≤ ((∑' n, rterm g s n) * B) ^ 2 :=
        pow_le_pow_left₀ hA0 hAGB 2
    _ = B ^ 2 * ((∑' n, rterm g s n) * (∑' n, rterm g s n)) := by ring
    _ ≤ B ^ 2 * ∑' n, rterm m s n := mul_le_mul_of_nonneg_left hGG_le (sq_nonneg B)

/-- The real part of `(s - 1) L(f, s)` along real `s`. -/
theorem tendsto_real_of_tendsto_LSeries {f : ℕ → ℝ} {r : ℝ}
    (h : Tendsto (fun s : ℝ => ((s : ℂ) - 1) * LSeries (fun n => (f n : ℂ)) s)
      (𝓝[>] 1) (𝓝 (r : ℂ))) :
    Tendsto (fun s : ℝ => (s - 1) * ∑' n, rterm f s n) (𝓝[>] 1) (𝓝 r) := by
  have h' := (Complex.continuous_re.tendsto (r : ℂ)).comp h
  rw [Complex.ofReal_re] at h'
  refine h'.congr fun s => ?_
  simp only [Function.comp_apply, LSeries_ofReal]
  rw [show ((s : ℂ) - 1) * ((∑' n, rterm f s n : ℝ) : ℂ)
      = (((s - 1) * ∑' n, rterm f s n : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]

/-- **The pole comparison.**  Nonnegative sequences with `a ≤ g ⋆ b`, `g ⋆ g ≤ m`, `g ≤ a`
and `∑ b(n) / n` bounded cannot have Dirichlet series with simple poles at `s = 1` of
positive residue for `a` and nonzero residue for `m`. -/
theorem false_of_pole_comparison {a g b m : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (hg : ∀ n, 0 ≤ g n) (hb : ∀ n, 0 ≤ b n)
    (hga : ∀ n, g n ≤ a n)
    (h1 : ∀ n, n ≠ 0 → a n ≤ dconv g b n)
    (h2 : ∀ n, n ≠ 0 → dconv g g n ≤ m n)
    (B : ℝ) (h3 : ∀ X : ℕ, ∑ n ∈ Finset.range X, b n / n ≤ B)
    {ra rm : ℝ} (hra : 0 < ra) (hrm : rm ≠ 0)
    (hA : Tendsto (fun s : ℝ => ((s : ℂ) - 1) * LSeries (fun n => (a n : ℂ)) s)
      (𝓝[>] 1) (𝓝 (ra : ℂ)))
    (hM : Tendsto (fun s : ℝ => ((s : ℂ) - 1) * LSeries (fun n => (m n : ℂ)) s)
      (𝓝[>] 1) (𝓝 (rm : ℂ))) :
    False := by
  have hA' := tendsto_real_of_tendsto_LSeries hA
  have hM' := tendsto_real_of_tendsto_LSeries hM
  have hAev := hA'.eventually_ne hra.ne'
  have hMev := hM'.eventually_ne hrm
  have hkey : ∀ᶠ s in 𝓝[>] (1 : ℝ),
      ((s - 1) * ∑' n, rterm a s n) ^ 2 ≤
        B ^ 2 * (s - 1) * ((s - 1) * ∑' n, rterm m s n) := by
    filter_upwards [hAev, hMev, self_mem_nhdsWithin] with s hAs hMs hs1
    have hs1' : (1 : ℝ) < s := hs1
    have hsa : Summable (rterm a s) := by
      by_contra hns
      exact hAs (by rw [tsum_eq_zero_of_not_summable hns, mul_zero])
    have hsm : Summable (rterm m s) := by
      by_contra hns
      exact hMs (by rw [tsum_eq_zero_of_not_summable hns, mul_zero])
    have hsq := sq_tsum_le ha hg hb hga h1 h2 B h3 hs1'.le hsa hsm
    have hs0 : 0 ≤ (s - 1) ^ 2 := sq_nonneg _
    calc ((s - 1) * ∑' n, rterm a s n) ^ 2 = (s - 1) ^ 2 * (∑' n, rterm a s n) ^ 2 := by ring
      _ ≤ (s - 1) ^ 2 * (B ^ 2 * ∑' n, rterm m s n) := mul_le_mul_of_nonneg_left hsq hs0
      _ = B ^ 2 * (s - 1) * ((s - 1) * ∑' n, rterm m s n) := by ring
  have hlim0 : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have h := ((continuous_id.sub continuous_const).tendsto (1 : ℝ) :
      Tendsto (fun s : ℝ => id s - 1) (𝓝 1) (𝓝 (id 1 - 1)))
    simpa using h
  have hR : Tendsto (fun s : ℝ => B ^ 2 * (s - 1) * ((s - 1) * ∑' n, rterm m s n))
      (𝓝[>] 1) (𝓝 (B ^ 2 * 0 * rm)) :=
    (hlim0.const_mul (B ^ 2)).mul hM'
  have hL : Tendsto (fun s : ℝ => ((s - 1) * ∑' n, rterm a s n) ^ 2) (𝓝[>] 1) (𝓝 (ra ^ 2)) :=
    hA'.pow 2
  have hle := le_of_tendsto_of_tendsto hL hR hkey
  have hpos : 0 < ra ^ 2 := pow_pos hra 2
  simp at hle
  linarith

end ErdosProblems.Shared.DirichletPole

end
end Cook22

-- ErdosProblems.Shared.IdealCountingEuler
section Cook23






/-!
# Counting ideals by their prime factors in a number field

For a number field `K` and a predicate `P` on ideals of `𝓞 K`, `countSupp K P n` is the
number of ideals of absolute norm `n` all of whose prime factors satisfy `P`.  This file
proves the three coefficientwise facts that feed the pole comparison of
`ErdosProblems.Shared.DirichletPole`:

* `card_le_sum_countSupp` (**factorisation into two parts**): every ideal of norm `n` is the
  product of its `P`-part and its `¬P`-part, so the number of ideals of norm `n` is at most the
  Dirichlet convolution of the two restricted counts;
* `sum_countSupp_div_le` (**the bad part converges at `s = 1`**): when `P 𝔭` says that the
  norm of `𝔭` is a prime larger than `N₀`, the series `∑ countSupp K (¬P) n / n` has bounded
  partial sums.  The primes excluded are finitely many primes of small norm and primes of
  norm `p ^ f` with `f ≥ 2`; at most `[K : ℚ]` primes lie over each `p`, so their
  reciprocal norms are dominated by `[K : ℚ] ∑ 1 / p²`, and a finite Euler product over the
  primes involved bounds the whole series;
* `sum_countSupp_mul_le` (**split primes double the count**): if every prime `𝔭` with `P 𝔭`
  has two distinct primes of an extension `M` above it, each of the same norm as `𝔭`, then
  the Dirichlet convolution of the `P`-count with itself is at most the number of ideals of
  `𝓞 M` of norm `n`.  The injection sends a pair of ideals `(I, J)` to the product of the
  first lifts of the prime factors of `I` and the second lifts of those of `J`.
-/

noncomputable section

namespace ErdosProblems.Shared.IdealCounting

open NumberField UniqueFactorizationMonoid Ideal

variable (K : Type*) [Field K] [NumberField K]

/-- The number of ideals of `𝓞 K` of absolute norm `n` all of whose prime factors
satisfy `P`. -/
def countSupp (P : Ideal (𝓞 K) → Prop) (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // absNorm I = n ∧ ∀ 𝔭 ∈ normalizedFactors I, P 𝔭}

theorem natCard_eq_card_filter {α : Type*} (S : Finset α) (p : α → Prop) [DecidablePred p]
    (h : ∀ x, p x → x ∈ S) : Nat.card {x // p x} = (S.filter p).card := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by
    simp only [Finset.mem_filter]
    exact ⟨fun hx => ⟨h x hx, hx⟩, fun hx => hx.2⟩)

variable {K}

/-- The finite set of ideals of norm `n`. -/
abbrev normSet (n : ℕ) : Finset (Ideal (𝓞 K)) :=
  (Ideal.finite_setOf_absNorm_eq (S := 𝓞 K) n).toFinset

theorem mem_normSet {n : ℕ} {I : Ideal (𝓞 K)} : I ∈ normSet n ↔ absNorm I = n := by
  simp [normSet]

theorem card_normSet (n : ℕ) :
    Nat.card {I : Ideal (𝓞 K) // absNorm I = n} = (normSet (K := K) n).card := by
  classical
  rw [natCard_eq_card_filter (normSet n) (fun I : Ideal (𝓞 K) => absNorm I = n)
    (fun I h => mem_normSet.mpr h)]
  congr 1
  exact Finset.filter_true_of_mem fun I hI => mem_normSet.mp hI

theorem countSupp_eq (P : Ideal (𝓞 K) → Prop) (n : ℕ)
    [DecidablePred (fun I : Ideal (𝓞 K) => ∀ 𝔭 ∈ normalizedFactors I, P 𝔭)] :
    countSupp K P n = ((normSet (K := K) n).filter
      (fun I => ∀ 𝔭 ∈ normalizedFactors I, P 𝔭)).card := by
  classical
  rw [countSupp, natCard_eq_card_filter (normSet n)
    (fun I : Ideal (𝓞 K) => absNorm I = n ∧ ∀ 𝔭 ∈ normalizedFactors I, P 𝔭)
    (fun I h => mem_normSet.mpr h.1)]
  congr 1
  ext I
  simp only [Finset.mem_filter, mem_normSet]
  constructor
  · rintro ⟨h1, -, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h1, h2⟩

theorem countSupp_le (P : Ideal (𝓞 K) → Prop) (n : ℕ) :
    countSupp K P n ≤ Nat.card {I : Ideal (𝓞 K) // absNorm I = n} := by
  classical
  rw [countSupp_eq, card_normSet]
  exact Finset.card_filter_le _ _

/-! ### Factorisation into a `P`-part and a `¬P`-part -/

theorem prime_of_mem_normalizedFactors {I 𝔭 : Ideal (𝓞 K)} (h : 𝔭 ∈ normalizedFactors I) :
    𝔭.IsPrime ∧ 𝔭 ≠ ⊥ :=
  ⟨Ideal.isPrime_of_prime (prime_of_normalized_factor 𝔭 h),
    (prime_of_normalized_factor 𝔭 h).ne_zero⟩

theorem normalizedFactors_prod_filter (Q : Ideal (𝓞 K) → Prop) [DecidablePred Q]
    (I : Ideal (𝓞 K)) :
    normalizedFactors ((normalizedFactors I).filter Q).prod = (normalizedFactors I).filter Q :=
  normalizedFactors_prod_of_prime fun 𝔭 h𝔭 =>
    prime_of_normalized_factor 𝔭 (Multiset.mem_of_mem_filter h𝔭)

theorem card_le_sum_countSupp (P : Ideal (𝓞 K) → Prop) {n : ℕ} (hn : n ≠ 0) :
    Nat.card {I : Ideal (𝓞 K) // absNorm I = n} ≤
      ∑ x ∈ n.divisorsAntidiagonal, countSupp K P x.1 * countSupp K (fun 𝔭 => ¬ P 𝔭) x.2 := by
  classical
  let gp : Ideal (𝓞 K) → Ideal (𝓞 K) := fun I => ((normalizedFactors I).filter P).prod
  let bp : Ideal (𝓞 K) → Ideal (𝓞 K) := fun I =>
    ((normalizedFactors I).filter (fun 𝔭 => ¬ P 𝔭)).prod
  have hgb : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → gp I * bp I = I := fun I hI => by
    simp only [gp, bp]
    rw [Multiset.prod_filter_mul_prod_filter_not, prod_normalizedFactors_eq_self hI]
  have hS0 : ∀ I ∈ normSet (K := K) n, I ≠ ⊥ := fun I hI h => by
    apply hn
    rw [← mem_normSet.mp hI, h, absNorm_bot]
  let f : Ideal (𝓞 K) → ℕ × ℕ := fun I => (absNorm (gp I), absNorm (bp I))
  have hmaps : ((normSet (K := K) n : Finset (Ideal (𝓞 K))) : Set (Ideal (𝓞 K))).MapsTo f
      (n.divisorsAntidiagonal : Set (ℕ × ℕ)) := by
    intro I hI
    simp only [Finset.mem_coe, Nat.mem_divisorsAntidiagonal]
    refine ⟨?_, hn⟩
    show absNorm (gp I) * absNorm (bp I) = n
    rw [← map_mul, hgb I (hS0 I hI)]
    exact mem_normSet.mp hI
  rw [card_normSet, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [countSupp_eq, countSupp_eq, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun I => (gp I, bp I)) ?_ ?_
  · intro I hI
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hI
    obtain ⟨-, hfx⟩ := hI
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Set.mem_setOf_eq,
      mem_normSet]
    refine ⟨⟨congrArg Prod.fst hfx, ?_⟩, ⟨congrArg Prod.snd hfx, ?_⟩⟩
    · intro 𝔭 h𝔭
      simp only [gp] at h𝔭
      rw [normalizedFactors_prod_filter] at h𝔭
      exact Multiset.of_mem_filter h𝔭
    · intro 𝔭 h𝔭
      simp only [bp] at h𝔭
      rw [normalizedFactors_prod_filter] at h𝔭
      exact (Multiset.mem_filter.mp h𝔭).2
  · intro I hI J hJ hIJ
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hI hJ
    have h1 : gp I = gp J := congrArg Prod.fst hIJ
    have h2 : bp I = bp J := congrArg Prod.snd hIJ
    rw [← hgb I (hS0 I hI.1), ← hgb J (hS0 J hJ.1), h1, h2]

/-! ### Split primes: the convolution of the `P`-count with itself -/

theorem sum_countSupp_mul_le (M : Type*) [Field M] [NumberField M] [Algebra K M]
    (P : Ideal (𝓞 K) → Prop)
    (hsplit : ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime → 𝔭 ≠ ⊥ → P 𝔭 →
      ∃ Q₁ Q₂ : Ideal (𝓞 M), Q₁.IsPrime ∧ Q₁ ≠ ⊥ ∧ Q₂.IsPrime ∧ Q₂ ≠ ⊥ ∧
        absNorm Q₁ = absNorm 𝔭 ∧ absNorm Q₂ = absNorm 𝔭 ∧
        Q₁.comap (algebraMap (𝓞 K) (𝓞 M)) = 𝔭 ∧ Q₂.comap (algebraMap (𝓞 K) (𝓞 M)) = 𝔭 ∧
        Q₁ ≠ Q₂)
    {n : ℕ} (hn : n ≠ 0) :
    ∑ x ∈ n.divisorsAntidiagonal, countSupp K P x.1 * countSupp K P x.2 ≤
      Nat.card {Q : Ideal (𝓞 M) // absNorm Q = n} := by
  classical
  choose! L₁ L₂ hL using hsplit
  set ι := algebraMap (𝓞 K) (𝓞 M) with hι
  -- goodness of an ideal
  let good : Ideal (𝓞 K) → Prop := fun I => ∀ 𝔭 ∈ normalizedFactors I, P 𝔭
  have hgoodL : ∀ I : Ideal (𝓞 K), good I → ∀ 𝔭 ∈ normalizedFactors I,
      (L₁ 𝔭).IsPrime ∧ L₁ 𝔭 ≠ ⊥ ∧ (L₂ 𝔭).IsPrime ∧ L₂ 𝔭 ≠ ⊥ ∧
        absNorm (L₁ 𝔭) = absNorm 𝔭 ∧ absNorm (L₂ 𝔭) = absNorm 𝔭 ∧
        (L₁ 𝔭).comap ι = 𝔭 ∧ (L₂ 𝔭).comap ι = 𝔭 ∧ L₁ 𝔭 ≠ L₂ 𝔭 := fun I hI 𝔭 h𝔭 =>
    hL 𝔭 (prime_of_mem_normalizedFactors h𝔭).1 (prime_of_mem_normalizedFactors h𝔭).2 (hI 𝔭 h𝔭)
  let X : Ideal (𝓞 K) × Ideal (𝓞 K) → Multiset (Ideal (𝓞 M)) := fun p =>
    (normalizedFactors p.1).map L₁ + (normalizedFactors p.2).map L₂
  let Φ : Ideal (𝓞 K) × Ideal (𝓞 K) → Ideal (𝓞 M) := fun p => (X p).prod
  have hXprime : ∀ p : Ideal (𝓞 K) × Ideal (𝓞 K), good p.1 → good p.2 →
      ∀ Q ∈ X p, Prime Q := by
    intro p h1 h2 Q hQ
    simp only [X, Multiset.mem_add, Multiset.mem_map] at hQ
    rcases hQ with ⟨𝔭, h𝔭, rfl⟩ | ⟨𝔭, h𝔭, rfl⟩
    · obtain ⟨hp, hb, -⟩ := hgoodL _ h1 𝔭 h𝔭
      exact Ideal.prime_of_isPrime hb hp
    · obtain ⟨-, -, hp, hb, -⟩ := hgoodL _ h2 𝔭 h𝔭
      exact Ideal.prime_of_isPrime hb hp
  have hnfΦ : ∀ p : Ideal (𝓞 K) × Ideal (𝓞 K), good p.1 → good p.2 →
      normalizedFactors (Φ p) = X p := fun p h1 h2 =>
    normalizedFactors_prod_of_prime (hXprime p h1 h2)
  -- recovering the two factorisations from `X p`
  have hrec₁ : ∀ p : Ideal (𝓞 K) × Ideal (𝓞 K), good p.1 → good p.2 →
      ((X p).filter (fun Q => L₁ (Q.comap ι) = Q)).map (fun Q => Q.comap ι) =
        normalizedFactors p.1 := by
    intro p h1 h2
    have e1 : ((normalizedFactors p.1).map L₁).filter (fun Q => L₁ (Q.comap ι) = Q) =
        (normalizedFactors p.1).map L₁ := by
      rw [Multiset.filter_eq_self]
      intro Q hQ
      obtain ⟨𝔭, h𝔭, rfl⟩ := Multiset.mem_map.mp hQ
      rw [(hgoodL _ h1 𝔭 h𝔭).2.2.2.2.2.2.1]
    have e2 : ((normalizedFactors p.2).map L₂).filter (fun Q => L₁ (Q.comap ι) = Q) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro Q hQ
      obtain ⟨𝔭, h𝔭, rfl⟩ := Multiset.mem_map.mp hQ
      rw [(hgoodL _ h2 𝔭 h𝔭).2.2.2.2.2.2.2.1]
      exact (hgoodL _ h2 𝔭 h𝔭).2.2.2.2.2.2.2.2
    show (((normalizedFactors p.1).map L₁ + (normalizedFactors p.2).map L₂).filter
      (fun Q => L₁ (Q.comap ι) = Q)).map (fun Q => Q.comap ι) = normalizedFactors p.1
    rw [Multiset.filter_add, e1, e2, add_zero, Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id (normalizedFactors p.1)]
    exact Multiset.map_congr rfl fun 𝔭 h𝔭 => (hgoodL _ h1 𝔭 h𝔭).2.2.2.2.2.2.1
  have hrec₂ : ∀ p : Ideal (𝓞 K) × Ideal (𝓞 K), good p.1 → good p.2 →
      ((X p).filter (fun Q => L₂ (Q.comap ι) = Q)).map (fun Q => Q.comap ι) =
        normalizedFactors p.2 := by
    intro p h1 h2
    have e1 : ((normalizedFactors p.1).map L₁).filter (fun Q => L₂ (Q.comap ι) = Q) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro Q hQ
      obtain ⟨𝔭, h𝔭, rfl⟩ := Multiset.mem_map.mp hQ
      rw [(hgoodL _ h1 𝔭 h𝔭).2.2.2.2.2.2.1]
      exact fun h => (hgoodL _ h1 𝔭 h𝔭).2.2.2.2.2.2.2.2 h.symm
    have e2 : ((normalizedFactors p.2).map L₂).filter (fun Q => L₂ (Q.comap ι) = Q) =
        (normalizedFactors p.2).map L₂ := by
      rw [Multiset.filter_eq_self]
      intro Q hQ
      obtain ⟨𝔭, h𝔭, rfl⟩ := Multiset.mem_map.mp hQ
      rw [(hgoodL _ h2 𝔭 h𝔭).2.2.2.2.2.2.2.1]
    show (((normalizedFactors p.1).map L₁ + (normalizedFactors p.2).map L₂).filter
      (fun Q => L₂ (Q.comap ι) = Q)).map (fun Q => Q.comap ι) = normalizedFactors p.2
    rw [Multiset.filter_add, e1, e2, zero_add, Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id (normalizedFactors p.2)]
    exact Multiset.map_congr rfl fun 𝔭 h𝔭 => (hgoodL _ h2 𝔭 h𝔭).2.2.2.2.2.2.2.1
  -- the norm of `Φ p`
  have hnormΦ : ∀ p : Ideal (𝓞 K) × Ideal (𝓞 K), good p.1 → good p.2 → p.1 ≠ ⊥ → p.2 ≠ ⊥ →
      absNorm (Φ p) = absNorm p.1 * absNorm p.2 := by
    intro p h1 h2 hp1 hp2
    simp only [Φ, X]
    rw [Multiset.prod_add, map_mul, map_multiset_prod, map_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    conv_rhs => rw [← prod_normalizedFactors_eq_self hp1, ← prod_normalizedFactors_eq_self hp2,
      map_multiset_prod, map_multiset_prod]
    congr 1
    · congr 1
      refine Multiset.map_congr rfl fun 𝔭 h𝔭 => ?_
      exact (hgoodL _ h1 𝔭 h𝔭).2.2.2.2.1
    · congr 1
      refine Multiset.map_congr rfl fun 𝔭 h𝔭 => ?_
      exact (hgoodL _ h2 𝔭 h𝔭).2.2.2.2.2.1
  -- the finite set of good pairs
  let G : ℕ → Finset (Ideal (𝓞 K)) := fun m =>
    (normSet (K := K) m).filter (fun I => ∀ 𝔭 ∈ normalizedFactors I, P 𝔭)
  let U : Finset (Ideal (𝓞 K) × Ideal (𝓞 K)) :=
    n.divisorsAntidiagonal.biUnion fun x => G x.1 ×ˢ G x.2
  have hU : ∀ p ∈ U, good p.1 ∧ good p.2 ∧ absNorm p.1 * absNorm p.2 = n := by
    intro p hp
    simp only [U, Finset.mem_biUnion, Finset.mem_product, G, Finset.mem_filter,
      mem_normSet] at hp
    obtain ⟨x, hx, ⟨h1, g1⟩, ⟨h2, g2⟩⟩ := hp
    refine ⟨g1, g2, ?_⟩
    rw [h1, h2]
    exact (Nat.mem_divisorsAntidiagonal.mp hx).1
  have hU0 : ∀ p ∈ U, p.1 ≠ ⊥ ∧ p.2 ≠ ⊥ := by
    intro p hp
    obtain ⟨-, -, hnorm⟩ := hU p hp
    constructor
    · intro h
      apply hn
      rw [← hnorm, h, absNorm_bot, zero_mul]
    · intro h
      apply hn
      rw [← hnorm, h, absNorm_bot, mul_zero]
  have hcardU : U.card = ∑ x ∈ n.divisorsAntidiagonal, countSupp K P x.1 * countSupp K P x.2 := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_product, countSupp_eq, countSupp_eq]
    · intro x _ y _ hxy
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hpx hpy
      simp only [Finset.mem_product, G, Finset.mem_filter, mem_normSet] at hpx hpy
      apply hxy
      exact Prod.ext (hpx.1.1.symm.trans hpy.1.1) (hpx.2.1.symm.trans hpy.2.1)
  rw [← hcardU, card_normSet]
  refine Finset.card_le_card_of_injOn Φ ?_ ?_
  · intro p hp
    have hp' : p ∈ U := hp
    obtain ⟨g1, g2, hnorm⟩ := hU p hp'
    obtain ⟨hb1, hb2⟩ := hU0 p hp'
    simp only [Finset.mem_coe, mem_normSet]
    rw [hnormΦ p g1 g2 hb1 hb2, hnorm]
  · intro p hp q hq hpq
    have hp' : p ∈ U := hp
    have hq' : q ∈ U := hq
    obtain ⟨gp1, gp2, -⟩ := hU p hp'
    obtain ⟨gq1, gq2, -⟩ := hU q hq'
    obtain ⟨hp1, hp2⟩ := hU0 p hp'
    obtain ⟨hq1, hq2⟩ := hU0 q hq'
    have hX : X p = X q := by
      rw [← hnfΦ p gp1 gp2, ← hnfΦ q gq1 gq2]
      exact congrArg normalizedFactors hpq
    have e1 : normalizedFactors p.1 = normalizedFactors q.1 := by
      rw [← hrec₁ p gp1 gp2, ← hrec₁ q gq1 gq2, hX]
    have e2 : normalizedFactors p.2 = normalizedFactors q.2 := by
      rw [← hrec₂ p gp1 gp2, ← hrec₂ q gq1 gq2, hX]
    refine Prod.ext ?_ ?_
    · rw [← prod_normalizedFactors_eq_self hp1, ← prod_normalizedFactors_eq_self hq1, e1]
    · rw [← prod_normalizedFactors_eq_self hp2, ← prod_normalizedFactors_eq_self hq2, e2]

/-! ### A finite Euler product bound -/

theorem sum_inv_absNorm_le_prod (F : Finset (Ideal (𝓞 K))) (hF : ∀ 𝔭 ∈ F, 2 ≤ absNorm 𝔭)
    (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ I ∈ T, I ≠ ⊥ ∧ ∀ 𝔭 ∈ normalizedFactors I, 𝔭 ∈ F) :
    ∑ I ∈ T, ((absNorm I : ℝ))⁻¹ ≤ ∏ 𝔭 ∈ F, (1 - ((absNorm 𝔭 : ℝ))⁻¹)⁻¹ := by
  classical
  set E : ℕ := T.sup (fun I => Multiset.card (normalizedFactors I)) with hE
  let Φ : (F → ℕ) → Ideal (𝓞 K) := fun e => ∏ i : F, (i : Ideal (𝓞 K)) ^ (e i)
  have hsub : T ⊆ (Fintype.piFinset (fun _ : F => Finset.range (E + 1))).image Φ := by
    intro I hI
    obtain ⟨hI0, hIF⟩ := hT I hI
    rw [Finset.mem_image]
    refine ⟨fun i => Multiset.count (i : Ideal (𝓞 K)) (normalizedFactors I), ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact (Multiset.count_le_card _ _).trans
        (Finset.le_sup (f := fun I => Multiset.card (normalizedFactors I)) hI)
    · simp only [Φ]
      rw [Finset.prod_coe_sort F (fun i => i ^ Multiset.count i (normalizedFactors I)),
        ← Finset.prod_multiset_count_of_subset (normalizedFactors I) F]
      · exact prod_normalizedFactors_eq_self hI0
      · intro 𝔭 h𝔭
        exact hIF 𝔭 (Multiset.mem_toFinset.mp h𝔭)
  have hw : ∀ e : F → ℕ, ((absNorm (Φ e) : ℝ))⁻¹ =
      ∏ i : F, (((absNorm (i : Ideal (𝓞 K)) : ℝ))⁻¹) ^ (e i) := by
    intro e
    simp only [Φ, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow, Finset.prod_inv_distrib,
      inv_pow]
  have hnn : ∀ I : Ideal (𝓞 K), 0 ≤ ((absNorm I : ℝ))⁻¹ := fun I =>
    inv_nonneg.mpr (Nat.cast_nonneg _)
  calc ∑ I ∈ T, ((absNorm I : ℝ))⁻¹
      ≤ ∑ I ∈ (Fintype.piFinset (fun _ : F => Finset.range (E + 1))).image Φ,
          ((absNorm I : ℝ))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun I _ _ => hnn I)
    _ ≤ ∑ e ∈ Fintype.piFinset (fun _ : F => Finset.range (E + 1)),
          ((absNorm (Φ e) : ℝ))⁻¹ :=
        Finset.sum_image_le_of_nonneg (fun I _ => hnn I)
    _ = ∑ e ∈ Fintype.piFinset (fun _ : F => Finset.range (E + 1)),
          ∏ i : F, (((absNorm (i : Ideal (𝓞 K)) : ℝ))⁻¹) ^ (e i) :=
        Finset.sum_congr rfl fun e _ => hw e
    _ = ∏ i : F, ∑ k ∈ Finset.range (E + 1), (((absNorm (i : Ideal (𝓞 K)) : ℝ))⁻¹) ^ k :=
        (Finset.prod_univ_sum (ι := F) (fun _ => Finset.range (E + 1))
          (fun (i : F) (k : ℕ) => (((absNorm (i : Ideal (𝓞 K)) : ℝ))⁻¹) ^ k)).symm
    _ ≤ ∏ i : F, (1 - ((absNorm (i : Ideal (𝓞 K)) : ℝ))⁻¹)⁻¹ := by
        apply Finset.prod_le_prod
        · intro i _
          exact Finset.sum_nonneg fun k _ => pow_nonneg (hnn _) k
        · intro i _
          have h2 : (2 : ℝ) ≤ absNorm (i : Ideal (𝓞 K)) := by exact_mod_cast hF i i.2
          have hx0 : 0 ≤ ((absNorm (i : Ideal (𝓞 K)) : ℝ))⁻¹ := hnn _
          have hx1 : ((absNorm (i : Ideal (𝓞 K)) : ℝ))⁻¹ < 1 :=
            inv_lt_one_of_one_lt₀ (by linarith)
          rw [← tsum_geometric_of_lt_one hx0 hx1]
          exact Summable.sum_le_tsum _ (fun k _ => pow_nonneg hx0 k)
            (summable_geometric_of_lt_one hx0 hx1)
    _ = ∏ 𝔭 ∈ F, (1 - ((absNorm 𝔭 : ℝ))⁻¹)⁻¹ :=
        Finset.prod_coe_sort F (fun 𝔭 => (1 - ((absNorm 𝔭 : ℝ))⁻¹)⁻¹)

theorem inv_one_sub_le_exp {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
  have h1x : 0 < 1 - x := by linarith
  calc (1 - x)⁻¹ ≤ 2 * x + 1 := by
        rw [← one_div, div_le_iff₀ h1x]
        nlinarith
    _ ≤ Real.exp (2 * x) := Real.add_one_le_exp _

theorem prod_inv_one_sub_le_exp (F : Finset (Ideal (𝓞 K))) (hF : ∀ 𝔭 ∈ F, 2 ≤ absNorm 𝔭) :
    ∏ 𝔭 ∈ F, (1 - ((absNorm 𝔭 : ℝ))⁻¹)⁻¹ ≤
      Real.exp (2 * ∑ 𝔭 ∈ F, ((absNorm 𝔭 : ℝ))⁻¹) := by
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro 𝔭 h𝔭
    have h2 : (2 : ℝ) ≤ absNorm 𝔭 := by exact_mod_cast hF 𝔭 h𝔭
    have hx1 : ((absNorm 𝔭 : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    exact inv_nonneg.mpr (by linarith)
  · intro 𝔭 h𝔭
    have h2 : (2 : ℝ) ≤ absNorm 𝔭 := by exact_mod_cast hF 𝔭 h𝔭
    apply inv_one_sub_le_exp (inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [one_div]
    exact inv_anti₀ (by norm_num) h2

/-! ### Primes of non-prime norm -/

theorem exists_prime_pow_absNorm {𝔭 : Ideal (𝓞 K)} (hp : 𝔭.IsPrime) (h0 : 𝔭 ≠ ⊥) :
    ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ absNorm 𝔭 = p ^ k ∧ (p : 𝓞 K) ∈ 𝔭 := by
  haveI : 𝔭.IsMaximal := hp.isMaximal h0
  letI : Field (𝓞 K ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  have hne : absNorm 𝔭 ≠ 0 := by rwa [Ne, absNorm_eq_zero_iff]
  haveI hfin : Finite (𝓞 K ⧸ 𝔭) := (absNorm_ne_zero_iff 𝔭).mp hne
  letI : Fintype (𝓞 K ⧸ 𝔭) := Fintype.ofFinite _
  obtain ⟨k, hpr, hcard⟩ := FiniteField.card (𝓞 K ⧸ 𝔭) (ringChar (𝓞 K ⧸ 𝔭))
  refine ⟨ringChar (𝓞 K ⧸ 𝔭), k, hpr, k.pos, ?_, ?_⟩
  · rw [absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, hcard]
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact ringChar.Nat.cast_ringChar

theorem card_le_finrank_of_forall_mem {p : ℕ} (hp : p.Prime) (F : Finset (Ideal (𝓞 K)))
    (hF : ∀ 𝔭 ∈ F, 𝔭.IsPrime ∧ (p : 𝓞 K) ∈ 𝔭) : F.card ≤ Module.finrank ℚ K := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hp0 : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  calc F.card ≤ (primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)).card := by
        apply Finset.card_le_card
        intro 𝔭 h𝔭
        obtain ⟨hprime, hmem⟩ := hF 𝔭 h𝔭
        rw [mem_primesOverFinset_iff hp0]
        refine ⟨hprime, ⟨?_⟩⟩
        refine (Int.ideal_span_isMaximal_of_prime p).eq_of_le ?_ ?_
        · haveI := hprime
          exact Ideal.IsPrime.ne_top (Ideal.IsPrime.comap (algebraMap ℤ (𝓞 K)))
        · rw [Ideal.span_le, Set.singleton_subset_iff]
          simpa using hmem
    _ ≤ Module.finrank ℚ K := Ideal.card_primesOverFinset_le_finrank (𝓞 K) ℚ K hp0

/-- The primes excluded by `P 𝔭 := (absNorm 𝔭 prime ∧ N₀ < absNorm 𝔭)` have uniformly
bounded sums of reciprocal norms. -/
theorem exists_bound_sum_inv_absNorm (N₀ : ℕ) :
    ∃ C : ℝ, ∀ F : Finset (Ideal (𝓞 K)),
      (∀ 𝔭 ∈ F, 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ ¬ (Nat.Prime (absNorm 𝔭) ∧ N₀ < absNorm 𝔭)) →
        ∑ 𝔭 ∈ F, ((absNorm 𝔭 : ℝ))⁻¹ ≤ C := by
  classical
  set F₀ := (Ideal.finite_setOf_absNorm_le (S := 𝓞 K) N₀).toFinset with hF₀
  have hsumm : Summable (fun m : ℕ => ((m : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr one_lt_two
  refine ⟨F₀.card + Module.finrank ℚ K * ∑' m : ℕ, ((m : ℝ) ^ 2)⁻¹, ?_⟩
  intro F hF
  rw [← Finset.sum_filter_add_sum_filter_not F (fun 𝔭 => absNorm 𝔭 ≤ N₀)]
  have hone : ∀ 𝔭 ∈ F, (1 : ℝ) ≤ absNorm 𝔭 := by
    intro 𝔭 h𝔭
    have h0 : absNorm 𝔭 ≠ 0 := by rw [Ne, absNorm_eq_zero_iff]; exact (hF 𝔭 h𝔭).2.1
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
  refine add_le_add ?_ ?_
  · calc ∑ 𝔭 ∈ F.filter (fun 𝔭 => absNorm 𝔭 ≤ N₀), ((absNorm 𝔭 : ℝ))⁻¹
        ≤ ∑ 𝔭 ∈ F.filter (fun 𝔭 => absNorm 𝔭 ≤ N₀), (1 : ℝ) := by
          refine Finset.sum_le_sum fun 𝔭 h𝔭 => ?_
          exact inv_le_one_of_one_le₀ (hone 𝔭 (Finset.mem_of_mem_filter 𝔭 h𝔭))
      _ = ((F.filter (fun 𝔭 => absNorm 𝔭 ≤ N₀)).card : ℝ) := by simp
      _ ≤ F₀.card := by
          apply Nat.cast_le.mpr
          apply Finset.card_le_card
          intro 𝔭 h𝔭
          rw [hF₀, Set.Finite.mem_toFinset]
          exact (Finset.mem_filter.mp h𝔭).2
  · set F₂ := F.filter (fun 𝔭 => ¬ absNorm 𝔭 ≤ N₀) with hF₂
    let q : Ideal (𝓞 K) → ℕ := fun 𝔭 => (absNorm 𝔭).minFac
    have hq : ∀ 𝔭 ∈ F₂, (q 𝔭).Prime ∧ ((q 𝔭 : ℕ) : 𝓞 K) ∈ 𝔭 ∧ (q 𝔭) ^ 2 ≤ absNorm 𝔭 := by
      intro 𝔭 h𝔭
      obtain ⟨h𝔭F, hbig⟩ := Finset.mem_filter.mp h𝔭
      obtain ⟨hprime, hbot, hbad⟩ := hF 𝔭 h𝔭F
      have hnotprime : ¬ Nat.Prime (absNorm 𝔭) := fun h => hbad ⟨h, not_le.mp hbig⟩
      obtain ⟨p, k, hp, hk, hnorm, hmem⟩ := exists_prime_pow_absNorm hprime hbot
      have hqp : q 𝔭 = p := by
        simp only [q]
        rw [hnorm]
        exact Nat.Prime.pow_minFac hp hk.ne'
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        rw [hnorm, hk1, pow_one] at hnotprime
        exact hnotprime hp
      refine ⟨hqp ▸ hp, hqp ▸ hmem, ?_⟩
      rw [hqp, hnorm]
      exact Nat.pow_le_pow_right hp.pos hk2
    have hfib : ∀ r ∈ F₂.image q, (F₂.filter (fun 𝔭 => q 𝔭 = r)).card ≤ Module.finrank ℚ K := by
      intro r hr
      obtain ⟨𝔭₀, h𝔭₀, rfl⟩ := Finset.mem_image.mp hr
      apply card_le_finrank_of_forall_mem (hq 𝔭₀ h𝔭₀).1
      intro 𝔭 h𝔭
      obtain ⟨h𝔭F₂, hqe⟩ := Finset.mem_filter.mp h𝔭
      refine ⟨(hF 𝔭 (Finset.mem_of_mem_filter 𝔭 h𝔭F₂)).1, ?_⟩
      rw [← hqe]
      exact (hq 𝔭 h𝔭F₂).2.1
    calc ∑ 𝔭 ∈ F₂, ((absNorm 𝔭 : ℝ))⁻¹
        ≤ ∑ 𝔭 ∈ F₂, (((q 𝔭 : ℕ) : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun 𝔭 h𝔭 => ?_
          have hq2 := (hq 𝔭 h𝔭).2.2
          have hqpos : (0 : ℝ) < ((q 𝔭 : ℕ) : ℝ) ^ 2 := by
            have := (hq 𝔭 h𝔭).1.pos
            positivity
          exact inv_anti₀ hqpos (by exact_mod_cast hq2)
      _ = ∑ r ∈ F₂.image q, ∑ 𝔭 ∈ F₂.filter (fun 𝔭 => q 𝔭 = r), (((q 𝔭 : ℕ) : ℝ) ^ 2)⁻¹ :=
          (Finset.sum_fiberwise_of_maps_to (fun 𝔭 h𝔭 => Finset.mem_image_of_mem q h𝔭) _).symm
      _ = ∑ r ∈ F₂.image q, ((F₂.filter (fun 𝔭 => q 𝔭 = r)).card : ℝ) * (((r : ℕ) : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_congr rfl (g := fun _ => (((r : ℕ) : ℝ) ^ 2)⁻¹)]
          · rw [Finset.sum_const, nsmul_eq_mul]
          · intro 𝔭 h𝔭
            rw [(Finset.mem_filter.mp h𝔭).2]
      _ ≤ ∑ r ∈ F₂.image q, (Module.finrank ℚ K : ℝ) * (((r : ℕ) : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun r hr => ?_
          apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (by positivity))
          exact_mod_cast hfib r hr
      _ = (Module.finrank ℚ K : ℝ) * ∑ r ∈ F₂.image q, (((r : ℕ) : ℝ) ^ 2)⁻¹ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (Module.finrank ℚ K : ℝ) * ∑' m : ℕ, ((m : ℝ) ^ 2)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          exact Summable.sum_le_tsum _ (fun m _ => inv_nonneg.mpr (by positivity)) hsumm

/-- **The `¬P`-part converges at `s = 1`** for `P 𝔭 := (absNorm 𝔭 prime ∧ N₀ < absNorm 𝔭)`. -/
theorem sum_countSupp_div_le (N₀ : ℕ) :
    ∃ B : ℝ, ∀ X : ℕ, ∑ n ∈ Finset.range X,
      (countSupp K (fun 𝔭 => ¬ (Nat.Prime (absNorm 𝔭) ∧ N₀ < absNorm 𝔭)) n : ℝ) / n ≤ B := by
  classical
  obtain ⟨C, hC⟩ := exists_bound_sum_inv_absNorm (K := K) N₀
  refine ⟨Real.exp (2 * C), fun X => ?_⟩
  have hfinT : {I : Ideal (𝓞 K) | absNorm I < X ∧ I ≠ ⊥ ∧
      ∀ 𝔭 ∈ normalizedFactors I, ¬ (Nat.Prime (absNorm 𝔭) ∧ N₀ < absNorm 𝔭)}.Finite :=
    (Ideal.finite_setOf_absNorm_le (S := 𝓞 K) X).subset fun I hI => le_of_lt hI.1
  set T := hfinT.toFinset with hT
  have hmemT : ∀ I, I ∈ T ↔ absNorm I < X ∧ I ≠ ⊥ ∧
      ∀ 𝔭 ∈ normalizedFactors I, ¬ (Nat.Prime (absNorm 𝔭) ∧ N₀ < absNorm 𝔭) := fun I => by
    rw [hT, Set.Finite.mem_toFinset]
    rfl
  have hsumT : ∑ n ∈ Finset.range X,
      (countSupp K (fun 𝔭 => ¬ (Nat.Prime (absNorm 𝔭) ∧ N₀ < absNorm 𝔭)) n : ℝ) / n =
        ∑ I ∈ T, ((absNorm I : ℝ))⁻¹ := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := Finset.range X)
      (g := fun I => absNorm I) (fun I hI => Finset.mem_range.mpr ((hmemT I).mp hI).1)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => ((n : ℝ))⁻¹)
      (fun I hI => by rw [(Finset.mem_filter.mp hI).2]), Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    congr 1
    have hcard := natCard_eq_card_filter T
      (fun I : Ideal (𝓞 K) => absNorm I = n ∧
        ∀ 𝔭 ∈ normalizedFactors I, ¬ (Nat.Prime (absNorm 𝔭) ∧ N₀ < absNorm 𝔭))
      (fun I hI => by
        refine (hmemT I).mpr ⟨?_, ?_, hI.2⟩
        · rw [hI.1]
          exact Finset.mem_range.mp ‹n ∈ Finset.range X›
        · intro h
          apply hn
          rw [← hI.1, h, absNorm_bot])
    have hfilt : T.filter (fun I : Ideal (𝓞 K) => absNorm I = n ∧
        ∀ 𝔭 ∈ normalizedFactors I, ¬ (Nat.Prime (absNorm 𝔭) ∧ N₀ < absNorm 𝔭)) =
        T.filter (fun I => absNorm I = n) := by
      ext I
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2, -⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2, ((hmemT I).mp h1).2.2⟩
    rw [hfilt] at hcard
    unfold countSupp
    exact_mod_cast hcard
  rw [hsumT]
  have hTprop : ∀ I ∈ T, I ≠ ⊥ ∧
      ∀ 𝔭 ∈ normalizedFactors I, ¬ (Nat.Prime (absNorm 𝔭) ∧ N₀ < absNorm 𝔭) :=
    fun I hI => ((hmemT I).mp hI).2
  let F : Finset (Ideal (𝓞 K)) := T.biUnion fun I => (normalizedFactors I).toFinset
  have hF : ∀ 𝔭 ∈ F, 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ ¬ (Nat.Prime (absNorm 𝔭) ∧ N₀ < absNorm 𝔭) := by
    intro 𝔭 h𝔭
    obtain ⟨I, hI, h𝔭I⟩ := Finset.mem_biUnion.mp h𝔭
    rw [Multiset.mem_toFinset] at h𝔭I
    exact ⟨(prime_of_mem_normalizedFactors h𝔭I).1, (prime_of_mem_normalizedFactors h𝔭I).2,
      (hTprop I hI).2 𝔭 h𝔭I⟩
  have hF2 : ∀ 𝔭 ∈ F, 2 ≤ absNorm 𝔭 := by
    intro 𝔭 h𝔭
    obtain ⟨hprime, hbot, -⟩ := hF 𝔭 h𝔭
    have h0 : absNorm 𝔭 ≠ 0 := by rw [Ne, absNorm_eq_zero_iff]; exact hbot
    have h1 : absNorm 𝔭 ≠ 1 := by rw [Ne, absNorm_eq_one_iff]; exact hprime.ne_top
    omega
  calc ∑ I ∈ T, ((absNorm I : ℝ))⁻¹
      ≤ ∏ 𝔭 ∈ F, (1 - ((absNorm 𝔭 : ℝ))⁻¹)⁻¹ := by
        refine sum_inv_absNorm_le_prod F hF2 T fun I hI => ⟨(hTprop I hI).1, fun 𝔭 h𝔭 => ?_⟩
        exact Finset.mem_biUnion.mpr ⟨I, hI, Multiset.mem_toFinset.mpr h𝔭⟩
    _ ≤ Real.exp (2 * ∑ 𝔭 ∈ F, ((absNorm 𝔭 : ℝ))⁻¹) := prod_inv_one_sub_le_exp F hF2
    _ ≤ Real.exp (2 * C) := by
        apply Real.exp_le_exp.mpr
        have := hC F hF
        linarith

end ErdosProblems.Shared.IdealCounting

end
end Cook23

-- ErdosProblems.Shared.QuadraticSplitPrimes
section Cook24








/-!
# Degree-one primes that split in a quadratic extension

Let `K ⊆ M` be number fields with `[M : K] = 2` and `M = K(γ)`, `γ ^ 2 = b ∈ 𝓞 K`.  A ring
homomorphism `φ : 𝓞 K → ZMod ℓ` (`ℓ` an odd prime) with `φ b = t ^ 2`, `t ≠ 0`, extends to two
distinct ring homomorphisms `𝓞 M → ZMod ℓ`, sending `γ` to `t` and to `-t`.

The ring of integers of `M` is not described explicitly.  Instead every `x ∈ M` satisfies

`2 b x = b · Tr(x) + Tr(γ x) · γ`        (`Tr = Tr_{M/K}`),

because `x = u + v γ` with `Tr x = 2 u` and `Tr (γ x) = 2 b v`.  For `x ∈ 𝓞 M` both traces lie in
`𝓞 K`, so `x ↦ (φ b · φ (Tr x) + φ (Tr (γ x)) · t) / (2 φ b)` is defined on `𝓞 M`; it is
multiplicative because of the two trace identities `trace_identity_one` and
`trace_identity_two`, which follow from the displayed formula.

The kernels of the two extensions are two distinct primes of `𝓞 M` of norm `ℓ`, both lying over
the kernel of `φ`.  `exists_split_primes_of_forall_isSquare` packages this in the form consumed by
`ErdosProblems.Shared.IdealCounting.sum_countSupp_mul_le`.
-/

noncomputable section

namespace ErdosProblems.Shared.QuadraticSplit

open NumberField Polynomial

variable {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

/-! ### The quadratic extension `M = K(γ)` -/

omit [NumberField K] [NumberField M] in
theorem trace_algebraMap_mul (c : K) (y : M) :
    Algebra.trace K M (algebraMap K M c * y) = c * Algebra.trace K M y := by
  rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]

theorem exists_eq_add_mul (hfin : Module.finrank K M = 2) (γ : M)
    (hγK : γ ∉ Set.range (algebraMap K M)) (x : M) :
    ∃ u v : K, x = algebraMap K M u + algebraMap K M v * γ := by
  have hli : LinearIndependent K ![(1 : M), γ] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_cases ht : t = 0
    · subst ht
      simp only [zero_smul, add_zero] at hst
      refine ⟨?_, rfl⟩
      rwa [Algebra.smul_def, mul_one, map_eq_zero_iff _ (algebraMap K M).injective] at hst
    · exfalso
      apply hγK
      refine ⟨-(s / t), ?_⟩
      have htM : algebraMap K M t ≠ 0 := (map_ne_zero_iff _ (algebraMap K M).injective).mpr ht
      rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hst
      apply mul_left_cancel₀ htM
      rw [← map_mul, show t * -(s / t) = -s by field_simp, map_neg]
      linear_combination -hst
  set bs := basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hfin]) with hbs
  have h := bs.sum_repr x
  have h0 : bs 0 = 1 := by rw [hbs, coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
  have h1 : bs 1 = γ := by rw [hbs, coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
  rw [Fin.sum_univ_two, h0, h1, Algebra.smul_def, Algebra.smul_def, mul_one] at h
  exact ⟨_, _, h.symm⟩

theorem trace_algebraMap_eq (hfin : Module.finrank K M = 2) (c : K) :
    Algebra.trace K M (algebraMap K M c) = 2 * c := by
  rw [Algebra.trace_algebraMap, hfin, nsmul_eq_mul, Nat.cast_ofNat]

theorem trace_gen_eq_zero (b : K) (γ : M) (hγ : γ ^ 2 = algebraMap K M b)
    (hγK : γ ∉ Set.range (algebraMap K M)) : Algebra.trace K M γ = 0 := by
  have hirr : Irreducible (X ^ 2 - C b : K[X]) := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [natDegree_X_pow_sub_C]
      simp
    · intro c hc
      apply hγK
      rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hc
      have hc' : algebraMap K M c ^ 2 = algebraMap K M b := by rw [← map_pow, hc]
      have h2 : (γ - algebraMap K M c) * (γ + algebraMap K M c) = 0 := by
        linear_combination hγ - hc'
      rcases mul_eq_zero.mp h2 with h | h
      · exact ⟨c, (sub_eq_zero.mp h).symm⟩
      · exact ⟨-c, by rw [map_neg]; linear_combination -h⟩
  have hmin : minpoly K γ = X ^ 2 - C b :=
    (minpoly.eq_of_irreducible_of_monic hirr (by simp [hγ])
      (monic_X_pow_sub_C b two_ne_zero)).symm
  have hnext : (X ^ 2 - C b : K[X]).nextCoeff = 0 := by
    rw [nextCoeff, natDegree_X_pow_sub_C]
    simp
  rw [trace_eq_finrank_mul_minpoly_nextCoeff, hmin, hnext, neg_zero, mul_zero]

/-- The basic identity `2 b x = b Tr (x) + Tr (γ x) γ`. -/
theorem key_identity (hfin : Module.finrank K M = 2) (b : K) (γ : M)
    (hγ : γ ^ 2 = algebraMap K M b) (hγK : γ ∉ Set.range (algebraMap K M)) (x : M) :
    algebraMap K M (2 * b) * x =
      algebraMap K M (b * Algebra.trace K M x) +
        algebraMap K M (Algebra.trace K M (γ * x)) * γ := by
  obtain ⟨u, v, rfl⟩ := exists_eq_add_mul hfin γ hγK x
  have hT0 := trace_gen_eq_zero b γ hγ hγK
  have e1 : Algebra.trace K M (algebraMap K M u + algebraMap K M v * γ) = 2 * u := by
    rw [map_add, trace_algebraMap_mul, trace_algebraMap_eq hfin, hT0, mul_zero, add_zero]
  have e2 : Algebra.trace K M (γ * (algebraMap K M u + algebraMap K M v * γ)) = 2 * (v * b) := by
    have hsplit : γ * (algebraMap K M u + algebraMap K M v * γ) =
        algebraMap K M u * γ + algebraMap K M (v * b) := by
      rw [map_mul, ← hγ]
      ring
    rw [hsplit, map_add, trace_algebraMap_mul, hT0, mul_zero, zero_add,
      trace_algebraMap_eq hfin]
  rw [e1, e2]
  simp only [map_mul, map_ofNat]
  ring

theorem trace_identity_one (hfin : Module.finrank K M = 2) (b : K) (γ : M)
    (hγ : γ ^ 2 = algebraMap K M b) (hγK : γ ∉ Set.range (algebraMap K M)) (x y : M) :
    2 * b * Algebra.trace K M (x * y) =
      b * Algebra.trace K M x * Algebra.trace K M y +
        Algebra.trace K M (γ * x) * Algebra.trace K M (γ * y) := by
  have h := key_identity hfin b γ hγ hγK x
  have h' : algebraMap K M (2 * b) * (x * y) =
      algebraMap K M (b * Algebra.trace K M x) * y +
        algebraMap K M (Algebra.trace K M (γ * x)) * (γ * y) := by
    rw [← mul_assoc, h]
    ring
  have h'' := congrArg (Algebra.trace K M) h'
  rw [trace_algebraMap_mul, map_add, trace_algebraMap_mul, trace_algebraMap_mul] at h''
  linear_combination h''

theorem trace_identity_two (hfin : Module.finrank K M = 2) (b : K) (γ : M)
    (hγ : γ ^ 2 = algebraMap K M b) (hγK : γ ∉ Set.range (algebraMap K M)) (hb : b ≠ 0)
    (x y : M) :
    2 * Algebra.trace K M (γ * (x * y)) =
      Algebra.trace K M x * Algebra.trace K M (γ * y) +
        Algebra.trace K M (γ * x) * Algebra.trace K M y := by
  have h := key_identity hfin b γ hγ hγK x
  have h' : algebraMap K M (2 * b) * (γ * (x * y)) =
      algebraMap K M (b * Algebra.trace K M x) * (γ * y) +
        algebraMap K M (Algebra.trace K M (γ * x) * b) * y := by
    rw [map_mul (algebraMap K M) (Algebra.trace K M (γ * x)) b, ← hγ]
    calc algebraMap K M (2 * b) * (γ * (x * y)) = γ * (algebraMap K M (2 * b) * x) * y := by
          ring
      _ = γ * (algebraMap K M (b * Algebra.trace K M x) +
            algebraMap K M (Algebra.trace K M (γ * x)) * γ) * y := by rw [h]
      _ = _ := by ring
  have h'' := congrArg (Algebra.trace K M) h'
  rw [trace_algebraMap_mul, map_add, trace_algebraMap_mul, trace_algebraMap_mul] at h''
  have hmul : b * (2 * Algebra.trace K M (γ * (x * y)) -
      (Algebra.trace K M x * Algebra.trace K M (γ * y) +
        Algebra.trace K M (γ * x) * Algebra.trace K M y)) = 0 := by
    linear_combination h''
  rcases mul_eq_zero.mp hmul with h0 | h0
  · exact absurd h0 hb
  · linear_combination h0

/-! ### The two extensions of `φ` to `𝓞 M` -/

/-- The trace `𝓞 M → 𝓞 K`. -/
def trO (x : 𝓞 M) : 𝓞 K :=
  ⟨Algebra.trace K M (x : M), Algebra.isIntegral_trace (RingOfIntegers.isIntegral_coe x)⟩

theorem coe_trO (x : 𝓞 M) :
    algebraMap (𝓞 K) K (trO (K := K) x) = Algebra.trace K M (algebraMap (𝓞 M) M x) := rfl

omit [NumberField K] [NumberField M] in
theorem coe_algebraMap_ringOfIntegers (c : 𝓞 K) :
    algebraMap (𝓞 M) M (algebraMap (𝓞 K) (𝓞 M) c) = algebraMap K M (algebraMap (𝓞 K) K c) :=
  rfl

theorem exists_extension (hfin : Module.finrank K M = 2) (b : 𝓞 K) (γ : 𝓞 M)
    (hγ : (γ : M) ^ 2 = algebraMap K M (b : K)) (hγK : (γ : M) ∉ Set.range (algebraMap K M))
    {ℓ : ℕ} (φ : 𝓞 K →+* ZMod ℓ) (t : ZMod ℓ) (ht : t ^ 2 = φ b)
    (w : ZMod ℓ) (hw1 : 2 * φ b * w = 1) :
    ∃ ψ : 𝓞 M →+* ZMod ℓ, (∀ c : 𝓞 K, ψ (algebraMap (𝓞 K) (𝓞 M) c) = φ c) ∧ ψ γ = t := by
  have hγ' : algebraMap (𝓞 M) M γ ^ 2 = algebraMap K M (algebraMap (𝓞 K) K b) := hγ
  have hγK' : algebraMap (𝓞 M) M γ ∉ Set.range (algebraMap K M) := hγK
  have hb : algebraMap (𝓞 K) K b ≠ 0 := by
    intro h
    apply hγK'
    refine ⟨0, ?_⟩
    rw [map_zero, eq_comm, ← pow_eq_zero_iff two_ne_zero, hγ', h, map_zero]
  have hT0 : Algebra.trace K M (algebraMap (𝓞 M) M γ) = 0 := trace_gen_eq_zero _ _ hγ' hγK'
  -- identities in `𝓞 K`
  have hU1 : trO (K := K) (1 : 𝓞 M) = 2 := by
    apply RingOfIntegers.coe_injective
    rw [coe_trO, map_one, map_ofNat, ← map_one (algebraMap K M), trace_algebraMap_eq hfin,
      mul_one]
  have hV1 : trO (K := K) (γ * 1) = 0 := by
    apply RingOfIntegers.coe_injective
    rw [coe_trO, mul_one, hT0, map_zero]
  have hUalg : ∀ c : 𝓞 K, trO (K := K) (algebraMap (𝓞 K) (𝓞 M) c) = 2 * c := by
    intro c
    apply RingOfIntegers.coe_injective
    rw [coe_trO, coe_algebraMap_ringOfIntegers, trace_algebraMap_eq hfin, map_mul, map_ofNat]
  have hValg : ∀ c : 𝓞 K, trO (K := K) (γ * algebraMap (𝓞 K) (𝓞 M) c) = 0 := by
    intro c
    apply RingOfIntegers.coe_injective
    rw [coe_trO, map_mul, coe_algebraMap_ringOfIntegers, mul_comm, trace_algebraMap_mul, hT0,
      mul_zero, map_zero]
  have hUγ : trO (K := K) γ = 0 := by
    apply RingOfIntegers.coe_injective
    rw [coe_trO, hT0, map_zero]
  have hVγ : trO (K := K) (γ * γ) = 2 * b := by
    apply RingOfIntegers.coe_injective
    rw [coe_trO, map_mul, ← sq, hγ', trace_algebraMap_eq hfin, map_mul, map_ofNat]
  have hUadd : ∀ x y : 𝓞 M, trO (K := K) (x + y) = trO x + trO y := by
    intro x y
    apply RingOfIntegers.coe_injective
    rw [coe_trO, map_add, map_add, map_add, coe_trO, coe_trO]
  have hU0 : trO (K := K) (0 : 𝓞 M) = 0 := by
    apply RingOfIntegers.coe_injective
    rw [coe_trO, map_zero, map_zero, map_zero]
  have hI1 : ∀ x y : 𝓞 M, 2 * b * trO (K := K) (x * y) =
      b * trO x * trO y + trO (γ * x) * trO (γ * y) := by
    intro x y
    apply RingOfIntegers.coe_injective
    simp only [map_add, map_mul, map_ofNat, coe_trO]
    exact trace_identity_one hfin _ _ hγ' hγK' _ _
  have hI2 : ∀ x y : 𝓞 M, 2 * trO (K := K) (γ * (x * y)) =
      trO x * trO (γ * y) + trO (γ * x) * trO y := by
    intro x y
    apply RingOfIntegers.coe_injective
    simp only [map_add, map_mul, map_ofNat, coe_trO]
    exact trace_identity_two hfin _ _ hγ' hγK' hb _ _
  -- the extension
  let ψ : 𝓞 M →+* ZMod ℓ :=
    { toFun := fun x => (φ b * φ (trO x) + φ (trO (γ * x)) * t) * w
      map_one' := by
        show (φ b * φ (trO (1 : 𝓞 M)) + φ (trO (γ * 1)) * t) * w = 1
        rw [hU1, hV1, map_ofNat, map_zero]
        linear_combination hw1
      map_mul' := by
        intro x y
        show (φ b * φ (trO (x * y)) + φ (trO (γ * (x * y))) * t) * w =
          (φ b * φ (trO x) + φ (trO (γ * x)) * t) * w *
            ((φ b * φ (trO y) + φ (trO (γ * y)) * t) * w)
        have e1 := congrArg φ (hI1 x y)
        have e2 := congrArg φ (hI2 x y)
        simp only [map_add, map_mul, map_ofNat] at e1 e2
        linear_combination (-(φ b * φ (trO (x * y)) + φ (trO (γ * (x * y))) * t) * w) * hw1 +
          (w ^ 2 * φ b) * e1 + (w ^ 2 * φ b * t) * e2 -
          (w ^ 2 * φ (trO (γ * x)) * φ (trO (γ * y))) * ht
      map_zero' := by
        show (φ b * φ (trO (0 : 𝓞 M)) + φ (trO (γ * 0)) * t) * w = 0
        rw [mul_zero, hU0, map_zero]
        ring
      map_add' := by
        intro x y
        show (φ b * φ (trO (x + y)) + φ (trO (γ * (x + y))) * t) * w =
          (φ b * φ (trO x) + φ (trO (γ * x)) * t) * w +
            (φ b * φ (trO y) + φ (trO (γ * y)) * t) * w
        rw [mul_add, hUadd, hUadd, map_add, map_add]
        ring }
  refine ⟨ψ, fun c => ?_, ?_⟩
  · show (φ b * φ (trO (algebraMap (𝓞 K) (𝓞 M) c)) +
        φ (trO (γ * algebraMap (𝓞 K) (𝓞 M) c)) * t) * w = φ c
    rw [hUalg, hValg, map_mul, map_ofNat, map_zero]
    linear_combination φ c * hw1
  · show (φ b * φ (trO γ) + φ (trO (γ * γ)) * t) * w = t
    rw [hUγ, hVγ, map_mul, map_ofNat, map_zero]
    linear_combination t * hw1

/-! ### Kernels -/

theorem absNorm_ker {L : Type*} [Field L] [NumberField L] {ℓ : ℕ}
    (ψ : 𝓞 L →+* ZMod ℓ) : Ideal.absNorm (RingHom.ker ψ) = ℓ := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective ψ)).toEquiv,
    Nat.card_zmod]

theorem exists_hom_ker_eq {ℓ : ℕ} (hℓ : ℓ.Prime) (𝔭 : Ideal (𝓞 K))
    (h : Ideal.absNorm 𝔭 = ℓ) : ∃ φ : 𝓞 K →+* ZMod ℓ, RingHom.ker φ = 𝔭 := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hfin : Finite (𝓞 K ⧸ 𝔭) :=
    (Ideal.absNorm_ne_zero_iff 𝔭).mp (by rw [h]; exact hℓ.ne_zero)
  letI : Fintype (𝓞 K ⧸ 𝔭) := Fintype.ofFinite _
  have hcard : Fintype.card (𝓞 K ⧸ 𝔭) = ℓ := by
    rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, h]
  haveI : CharP (𝓞 K ⧸ 𝔭) ℓ := charP_of_card_eq_prime hcard
  let e := ZMod.ringEquiv (𝓞 K ⧸ 𝔭) hcard
  refine ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk 𝔭), ?_⟩
  ext x
  rw [RingHom.mem_ker, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    map_eq_zero_iff _ e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]

theorem two_ne_zero_zmod {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) : (2 : ZMod ℓ) ≠ 0 := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  intro h
  have h' : ((2 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h')

/-- **Split primes.**  If `φ : 𝓞 K → ZMod ℓ` has kernel `𝔭` and `φ b` is a nonzero square, then
`𝔭` has two distinct primes of `𝓞 M` of norm `ℓ` above it. -/
theorem exists_split_primes (hfin : Module.finrank K M = 2) (b : 𝓞 K) (γ : 𝓞 M)
    (hγ : (γ : M) ^ 2 = algebraMap K M (b : K)) (hγK : (γ : M) ∉ Set.range (algebraMap K M))
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (𝔭 : Ideal (𝓞 K)) (φ : 𝓞 K →+* ZMod ℓ)
    (hker : RingHom.ker φ = 𝔭) (hnorm : Ideal.absNorm 𝔭 = ℓ)
    (t : ZMod ℓ) (ht : t ^ 2 = φ b) (ht0 : t ≠ 0) :
    ∃ Q₁ Q₂ : Ideal (𝓞 M), Q₁.IsPrime ∧ Q₁ ≠ ⊥ ∧ Q₂.IsPrime ∧ Q₂ ≠ ⊥ ∧
      Ideal.absNorm Q₁ = Ideal.absNorm 𝔭 ∧ Ideal.absNorm Q₂ = Ideal.absNorm 𝔭 ∧
      Q₁.comap (algebraMap (𝓞 K) (𝓞 M)) = 𝔭 ∧ Q₂.comap (algebraMap (𝓞 K) (𝓞 M)) = 𝔭 ∧
      Q₁ ≠ Q₂ := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have h2 := two_ne_zero_zmod hℓ hℓ2
  have hb0 : φ b ≠ 0 := by
    rw [← ht]
    exact pow_ne_zero 2 ht0
  have h2b : (2 : ZMod ℓ) * φ b ≠ 0 := mul_ne_zero h2 hb0
  obtain ⟨w, hw1⟩ : ∃ w : ZMod ℓ, 2 * φ b * w = 1 := ⟨(2 * φ b)⁻¹, mul_inv_cancel₀ h2b⟩
  obtain ⟨ψ₁, hψ₁, hψ₁γ⟩ := exists_extension hfin b γ hγ hγK φ t ht w hw1
  obtain ⟨ψ₂, hψ₂, hψ₂γ⟩ :=
    exists_extension hfin b γ hγ hγK φ (-t) (by rw [neg_sq, ht]) w hw1
  have hnormQ : ∀ ψ : 𝓞 M →+* ZMod ℓ, Ideal.absNorm (RingHom.ker ψ) = Ideal.absNorm 𝔭 :=
    fun ψ => by rw [absNorm_ker, hnorm]
  have hbot : ∀ ψ : 𝓞 M →+* ZMod ℓ, RingHom.ker ψ ≠ ⊥ := by
    intro ψ h
    have := absNorm_ker ψ
    rw [h, Ideal.absNorm_bot] at this
    exact hℓ.ne_zero this.symm
  have hcomap : ∀ ψ : 𝓞 M →+* ZMod ℓ, (∀ c : 𝓞 K, ψ (algebraMap (𝓞 K) (𝓞 M) c) = φ c) →
      (RingHom.ker ψ).comap (algebraMap (𝓞 K) (𝓞 M)) = 𝔭 := by
    intro ψ hψ
    rw [RingHom.comap_ker, ← hker]
    congr 1
    exact RingHom.ext hψ
  refine ⟨RingHom.ker ψ₁, RingHom.ker ψ₂, RingHom.ker_isPrime ψ₁, hbot ψ₁,
    RingHom.ker_isPrime ψ₂, hbot ψ₂, hnormQ ψ₁, hnormQ ψ₂, hcomap ψ₁ hψ₁, hcomap ψ₂ hψ₂, ?_⟩
  obtain ⟨c, hc⟩ := ZMod.ringHom_surjective φ t
  intro heq
  have hz : γ - algebraMap (𝓞 K) (𝓞 M) c ∈ RingHom.ker ψ₁ := by
    rw [RingHom.mem_ker, map_sub, hψ₁γ, hψ₁, hc, sub_self]
  rw [heq, RingHom.mem_ker, map_sub, hψ₂γ, hψ₂, hc] at hz
  apply ht0
  have h2t : (2 : ZMod ℓ) * t = 0 := by linear_combination -hz
  rcases mul_eq_zero.mp h2t with h | h
  · exact absurd h h2
  · exact h

/-- The hypothesis of `ErdosProblems.Shared.IdealCounting.sum_countSupp_mul_le`, for primes of
prime norm larger than `N₀ ≥ 2`, when `b` is a nonzero square modulo every prime `ℓ > N₀`. -/
theorem exists_split_primes_of_forall_isSquare (hfin : Module.finrank K M = 2) (b : 𝓞 K)
    (γ : 𝓞 M) (hγ : (γ : M) ^ 2 = algebraMap K M (b : K))
    (hγK : (γ : M) ∉ Set.range (algebraMap K M)) (N₀ : ℕ) (hN₀ : 2 ≤ N₀)
    (H : ∀ ℓ : ℕ, ℓ.Prime → N₀ < ℓ → ∀ φ : 𝓞 K →+* ZMod ℓ, φ b ≠ 0 ∧ IsSquare (φ b)) :
    ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime → 𝔭 ≠ ⊥ →
      (Nat.Prime (Ideal.absNorm 𝔭) ∧ N₀ < Ideal.absNorm 𝔭) →
      ∃ Q₁ Q₂ : Ideal (𝓞 M), Q₁.IsPrime ∧ Q₁ ≠ ⊥ ∧ Q₂.IsPrime ∧ Q₂ ≠ ⊥ ∧
        Ideal.absNorm Q₁ = Ideal.absNorm 𝔭 ∧ Ideal.absNorm Q₂ = Ideal.absNorm 𝔭 ∧
        Q₁.comap (algebraMap (𝓞 K) (𝓞 M)) = 𝔭 ∧ Q₂.comap (algebraMap (𝓞 K) (𝓞 M)) = 𝔭 ∧
        Q₁ ≠ Q₂ := by
  intro 𝔭 _ _ hP
  obtain ⟨hpr, hbig⟩ := hP
  obtain ⟨φ, hker⟩ := exists_hom_ker_eq hpr 𝔭 rfl
  obtain ⟨hne, r, hr⟩ := H _ hpr hbig φ
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hne (by rw [hr, mul_zero])
  exact exists_split_primes hfin b γ hγ hγK hpr (by omega) 𝔭 φ hker rfl r
    (by rw [hr, sq]) hr0

end ErdosProblems.Shared.QuadraticSplit

end
end Cook24

-- ErdosProblems.Shared.NonsquareModuloPrimes
section Cook25







/-!
# A non-square of a number field stays a non-square modulo infinitely many primes

**Theorem** (`exists_prime_hom_not_isSquare`).  Let `K ⊆ M` be number fields with
`[M : K] = 2`, `M = K(γ)` and `γ ^ 2 = b ∈ 𝓞 K`.  Then for every `N` there are a prime `ℓ > N`
and a ring homomorphism `φ : 𝓞 K → ZMod ℓ` such that `φ b` is zero or a non-square.

This is the qualitative instance of the Chebotarev density theorem needed for the
square-specialisation lemma of Erdős #243, proved here from the simple pole of the Dedekind
zeta function (`NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`) alone, by the classical
comparison of Dirichlet series at `s = 1`.  Suppose instead that `φ b` is a nonzero square for every
`φ` into every `ZMod ℓ` with `ℓ > N`.  Call a prime `𝔭` of `𝓞 K` good if its norm is a prime
`ℓ > max N 2`.  Then

* every good `𝔭` is the kernel of some `φ : 𝓞 K → ZMod ℓ`, `φ b = t ^ 2` with `t ≠ 0`, and the
  two extensions of `φ` to `𝓞 M` (`γ ↦ ± t`) have distinct kernels of norm `ℓ` above `𝔭`
  (`QuadraticSplit.exists_split_primes_of_forall_isSquare`);
* so the ideals of `𝓞 K` supported on good primes, counted in pairs, inject into the ideals
  of `𝓞 M` with the same norm (`IdealCounting.sum_countSupp_mul_le`), while every ideal of
  `𝓞 K` factors into a good and a bad part (`IdealCounting.card_le_sum_countSupp`), and the
  bad part has a convergent Dirichlet series at `s = 1` (`IdealCounting.sum_countSupp_div_le`);
* hence `ζ_K(s) ^ 2 ≤ B ^ 2 ζ_M(s)` for real `s > 1` near `1`, which is incompatible with both
  zeta functions having a simple pole at `s = 1` (`DirichletPole.false_of_pole_comparison`).
-/

noncomputable section

namespace ErdosProblems.Shared.NonsquareModuloPrimes

open NumberField Ideal Filter Topology

/-- **A non-square is a non-square modulo infinitely many primes.**  If `M = K(γ)` is a
quadratic extension of number fields with `γ ^ 2 = b ∈ 𝓞 K`, then for every `N` some prime
`ℓ > N` carries a ring homomorphism `φ : 𝓞 K → ZMod ℓ` with `φ b` zero or a non-square. -/
theorem exists_prime_hom_not_isSquare {K M : Type*} [Field K] [NumberField K] [Field M]
    [NumberField M] [Algebra K M] (hfin : Module.finrank K M = 2) (b : 𝓞 K) (γ : M)
    (hγ : γ ^ 2 = algebraMap K M (b : K)) (hγK : γ ∉ Set.range (algebraMap K M)) (N : ℕ) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ N < ℓ ∧ ∃ φ : 𝓞 K →+* ZMod ℓ, ¬ (φ b ≠ 0 ∧ IsSquare (φ b)) := by
  classical
  by_contra hcon'
  have hcon : ∀ ℓ : ℕ, ℓ.Prime → N < ℓ → ∀ φ : 𝓞 K →+* ZMod ℓ, φ b ≠ 0 ∧ IsSquare (φ b) := by
    intro ℓ hℓ hlt φ
    by_contra h
    exact hcon' ⟨ℓ, hℓ, hlt, φ, h⟩
  have hγint : IsIntegral ℤ γ := by
    have hb : IsIntegral ℤ (algebraMap K M (b : K)) :=
      (RingOfIntegers.isIntegral_coe b).map (algebraMap K M).toIntAlgHom
    have h2 : IsIntegral ℤ (γ ^ 2) := by rw [hγ]; exact hb
    exact IsIntegral.of_pow two_pos h2
  let γ' : 𝓞 M := ⟨γ, hγint⟩
  set N₀ := max N 2 with hN₀
  have H : ∀ ℓ : ℕ, ℓ.Prime → N₀ < ℓ → ∀ φ : 𝓞 K →+* ZMod ℓ, φ b ≠ 0 ∧ IsSquare (φ b) :=
    fun ℓ hℓ hlt φ => hcon ℓ hℓ (lt_of_le_of_lt (le_max_left _ _) hlt) φ
  have hsplit := QuadraticSplit.exists_split_primes_of_forall_isSquare hfin b γ' hγ hγK N₀
    (le_max_right _ _) H
  obtain ⟨B, hB⟩ := IdealCounting.sum_countSupp_div_le (K := K) N₀
  have hga : ∀ n, (IdealCounting.countSupp K
      (fun 𝔭 => Nat.Prime (absNorm 𝔭) ∧ N₀ < absNorm 𝔭) n : ℝ) ≤
        (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) := fun n => by
    exact_mod_cast IdealCounting.countSupp_le (K := K)
      (fun 𝔭 => Nat.Prime (absNorm 𝔭) ∧ N₀ < absNorm 𝔭) n
  have h1 : ∀ n, n ≠ 0 → (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) ≤
      DirichletPole.dconv
        (fun n => (IdealCounting.countSupp K
          (fun 𝔭 => Nat.Prime (absNorm 𝔭) ∧ N₀ < absNorm 𝔭) n : ℝ))
        (fun n => (IdealCounting.countSupp K
          (fun 𝔭 => ¬ (Nat.Prime (absNorm 𝔭) ∧ N₀ < absNorm 𝔭)) n : ℝ)) n := by
    intro n hn
    simp only [DirichletPole.dconv]
    exact_mod_cast IdealCounting.card_le_sum_countSupp (K := K)
      (fun 𝔭 => Nat.Prime (absNorm 𝔭) ∧ N₀ < absNorm 𝔭) hn
  have h2 : ∀ n, n ≠ 0 →
      DirichletPole.dconv
        (fun n => (IdealCounting.countSupp K
          (fun 𝔭 => Nat.Prime (absNorm 𝔭) ∧ N₀ < absNorm 𝔭) n : ℝ))
        (fun n => (IdealCounting.countSupp K
          (fun 𝔭 => Nat.Prime (absNorm 𝔭) ∧ N₀ < absNorm 𝔭) n : ℝ)) n ≤
        (Nat.card {Q : Ideal (𝓞 M) // absNorm Q = n} : ℝ) := by
    intro n hn
    simp only [DirichletPole.dconv]
    exact_mod_cast IdealCounting.sum_countSupp_mul_le (K := K) M
      (fun 𝔭 => Nat.Prime (absNorm 𝔭) ∧ N₀ < absNorm 𝔭) hsplit hn
  have hA : Tendsto (fun s : ℝ => ((s : ℂ) - 1) *
      LSeries (fun n => ((Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) : ℂ)) s)
      (𝓝[>] 1) (𝓝 ((dedekindZeta_residue K : ℝ) : ℂ)) := by
    simp only [Complex.ofReal_natCast]
    exact tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  have hM : Tendsto (fun s : ℝ => ((s : ℂ) - 1) *
      LSeries (fun n => ((Nat.card {Q : Ideal (𝓞 M) // absNorm Q = n} : ℝ) : ℂ)) s)
      (𝓝[>] 1) (𝓝 ((dedekindZeta_residue M : ℝ) : ℂ)) := by
    simp only [Complex.ofReal_natCast]
    exact tendsto_sub_one_mul_dedekindZeta_nhdsGT M
  exact DirichletPole.false_of_pole_comparison
    (a := fun n => (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ))
    (g := fun n => (IdealCounting.countSupp K
      (fun 𝔭 => Nat.Prime (absNorm 𝔭) ∧ N₀ < absNorm 𝔭) n : ℝ))
    (b := fun n => (IdealCounting.countSupp K
      (fun 𝔭 => ¬ (Nat.Prime (absNorm 𝔭) ∧ N₀ < absNorm 𝔭)) n : ℝ))
    (m := fun n => (Nat.card {Q : Ideal (𝓞 M) // absNorm Q = n} : ℝ))
    (fun n => Nat.cast_nonneg _) (fun n => Nat.cast_nonneg _) (fun n => Nat.cast_nonneg _)
    hga h1 h2 B hB (dedekindZeta_residue_pos K) (dedekindZeta_residue_ne_zero M) hA hM

open Polynomial in
/-- The same statement with `M = K(√b)` realised as `AdjoinRoot (X ^ 2 - b)`, once that
polynomial is known to be irreducible. -/
theorem exists_prime_hom_not_isSquare_of_irreducible {K : Type*} [Field K] [NumberField K]
    (b : 𝓞 K) (hb : ¬ IsSquare (algebraMap (𝓞 K) K b))
    [hirr : Fact (Irreducible (X ^ 2 - C (algebraMap (𝓞 K) K b) : K[X]))] (N : ℕ) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ N < ℓ ∧ ∃ φ : 𝓞 K →+* ZMod ℓ, ¬ (φ b ≠ 0 ∧ IsSquare (φ b)) := by
  have hne : (X ^ 2 - C (algebraMap (𝓞 K) K b) : K[X]) ≠ 0 := hirr.out.ne_zero
  haveI hfinite := (AdjoinRoot.powerBasis hne).finite
  haveI : NumberField (AdjoinRoot (X ^ 2 - C (algebraMap (𝓞 K) K b))) :=
    NumberField.of_module_finite K _
  have hfin := (AdjoinRoot.powerBasis hne).finrank.trans
    ((AdjoinRoot.powerBasis_dim hne).trans (natDegree_X_pow_sub_C (n := 2)))
  have hγ : AdjoinRoot.root (X ^ 2 - C (algebraMap (𝓞 K) K b)) ^ 2 =
      algebraMap K (AdjoinRoot (X ^ 2 - C (algebraMap (𝓞 K) K b))) (algebraMap (𝓞 K) K b) := by
    have h := AdjoinRoot.eval₂_root (X ^ 2 - C (algebraMap (𝓞 K) K b))
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
    rw [AdjoinRoot.algebraMap_eq]
    exact h
  have hγK : AdjoinRoot.root (X ^ 2 - C (algebraMap (𝓞 K) K b)) ∉
      Set.range (algebraMap K (AdjoinRoot (X ^ 2 - C (algebraMap (𝓞 K) K b)))) := by
    rintro ⟨y, hy⟩
    apply hb
    refine ⟨y, ?_⟩
    apply (algebraMap K (AdjoinRoot (X ^ 2 - C (algebraMap (𝓞 K) K b)))).injective
    rw [map_mul, hy, ← sq, hγ]
  exact exists_prime_hom_not_isSquare hfin b _ hγ hγK N

open Polynomial in
/-- **A non-square of `𝓞 K` is a non-square modulo infinitely many primes.**  If
`b ∈ 𝓞 K` is not a square in `K`, then for every `N` some prime `ℓ > N` carries a ring
homomorphism `φ : 𝓞 K → ZMod ℓ` with `φ b` zero or a non-square. -/
theorem exists_prime_hom_not_isSquare_of_not_isSquare {K : Type*} [Field K] [NumberField K]
    (b : 𝓞 K) (hb : ¬ IsSquare (algebraMap (𝓞 K) K b)) (N : ℕ) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ N < ℓ ∧ ∃ φ : 𝓞 K →+* ZMod ℓ, ¬ (φ b ≠ 0 ∧ IsSquare (φ b)) := by
  haveI : Fact (Irreducible (X ^ 2 - C (algebraMap (𝓞 K) K b) : K[X])) := ⟨by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [natDegree_X_pow_sub_C]
      simp
    · intro y hy
      apply hb
      refine ⟨y, ?_⟩
      rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hy
      rw [← hy, sq]⟩
  exact exists_prime_hom_not_isSquare_of_irreducible b hb N

/-- A non-square algebraic integer has genuinely non-square reductions at
arbitrarily large degree-one primes. The zero alternative in the preceding
theorem occurs only at primes dividing the nonzero constant coefficient of
the minimal polynomial of `b`. -/
theorem exists_prime_hom_nonsquare_of_not_isSquare {K : Type*} [Field K] [NumberField K]
    (b : 𝓞 K) (hb : ¬ IsSquare (algebraMap (𝓞 K) K b)) (N : ℕ) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ N < ℓ ∧ ∃ φ : 𝓞 K →+* ZMod ℓ, ¬ IsSquare (φ b) := by
  classical
  have hbne : b ≠ 0 := by
    intro h
    apply hb
    rw [h, map_zero]
    exact ⟨0, by simp⟩
  let g : Polynomial ℤ := minpoly ℤ b
  have hbKne : algebraMap (𝓞 K) K b ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hbne
  have hq0 : (minpoly ℚ (algebraMap (𝓞 K) K b)).coeff 0 ≠ 0 :=
    minpoly.coeff_zero_ne_zero (IsIntegral.of_finite ℚ _) hbKne
  have hrel : minpoly ℚ (algebraMap (𝓞 K) K b) = g.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions ℚ K (RingOfIntegers.isIntegral b)
  have hg0 : g.coeff 0 ≠ 0 := by
    intro hzero
    apply hq0
    rw [hrel, Polynomial.coeff_map, hzero, map_zero]
  obtain ⟨ℓ, hℓ, hbound, φ, hbad⟩ :=
    exists_prime_hom_not_isSquare_of_not_isSquare b hb (max N (g.coeff 0).natAbs)
  have hφb : φ b ≠ 0 := by
    intro hzero
    have hroot : Polynomial.aeval (φ b) g = 0 :=
      minpoly.aeval_algHom ℤ φ.toIntAlgHom b
    have hcoeff : ((g.coeff 0 : ℤ) : ZMod ℓ) = 0 := by
      simpa [Polynomial.aeval_def, hzero, g] using hroot
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hcoeff
    have hle : ℓ ≤ (g.coeff 0).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hg0) (Int.natCast_dvd.mp hcoeff)
    exact (not_lt_of_ge hle) (lt_of_le_of_lt (le_max_right _ _) hbound)
  refine ⟨ℓ, hℓ, lt_of_le_of_lt (le_max_left _ _) hbound, φ, ?_⟩
  exact fun hs => hbad ⟨hφb, hs⟩



end ErdosProblems.Shared.NonsquareModuloPrimes

end
end Cook25

-- ErdosProblems.Erdos243.PaperCompleteR21.SquareSpecialisationDedekind
section Cook26





/-!
# Erdős 243: the square-specialisation lemma without the Chebotarev density theorem

Paper form of `long243:res:squarespec` of `paper/reasoning-parts/erdos243/core.tex`
(lemma at line 303): `f ∈ ℚ[T]` irreducible with root `α`, `H (α) ≠ 0`, and for all but finitely
many primes `ℓ` every root `r` of `f` modulo `ℓ` has `H (r)` a nonzero square modulo `ℓ`
(stated through integral models `G = d f`, `J = d ^ 2 H`); then `H (α)` is a square in `ℚ(α)`.

The paper derives this from the Chebotarev density theorem.  Here it follows from
`ErdosProblems.Shared.NonsquareModuloPrimes.exists_prime_hom_nonsquare_of_not_isSquare`, whose only analytic
input is the simple pole of the Dedekind zeta function at `s = 1`, already in Mathlib.

The reduction.  Put `K = ℚ[T] / (f)` with `α` the class of `T`, and `c` the leading coefficient
of `G`.  Then `a = c α` is integral, and for a polynomial `P ∈ ℤ[T]` and `e ≥ deg P` the element
`∑_{j ≤ e} P_j c ^ (e - j) a ^ j` of `𝓞 K` equals `c ^ e P (α)`; under any ring homomorphism
`φ : 𝓞 K → ZMod ℓ` it becomes `c ^ e P (r)` with `r = φ (a) / c`.  Taking `P = G` shows that
`r` is a root of `G` modulo `ℓ`, and taking `P = J`, `e = 2 deg J`, gives an element
`b = (c ^ (deg J) d) ^ 2 H (α)` of `𝓞 K` with `φ (b) = (c ^ (deg J)) ^ 2 J (r)`.  If `H (α)` were
not a square in `K`, neither would `b` be, and some prime `ℓ` beyond every bound would make
`φ (b)` a non-square, contradicting the hypothesis at the root `r`.

`squareSpecialisation_holds` is the statement of
`ErdosProblems.Erdos243.PaperCompleteR21.SquareSpecialisation` written out in full, so this file
depends on Mathlib and the `Shared` number-field files only.
-/

noncomputable section

namespace ErdosProblems.Erdos243.PaperCompleteR21

open NumberField Polynomial

/-- `∑_{j ≤ e} P_j c ^ (e - j) a ^ j`: the value at `a` of `c ^ e P (T / c)`. -/
def scaledEval {R : Type*} [CommRing R] (P : Polynomial ℤ) (c : ℤ) (e : ℕ) (a : R) : R :=
  ∑ j ∈ Finset.range (e + 1), ((P.coeff j * c ^ (e - j) : ℤ) : R) * a ^ j

theorem map_scaledEval {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (P : Polynomial ℤ) (c : ℤ) (e : ℕ) (a : R) :
    φ (scaledEval P c e a) = scaledEval P c e (φ a) := by
  simp only [scaledEval, map_sum, map_mul, map_pow, map_intCast]

theorem scaledEval_mul {R : Type*} [CommRing R] (P : Polynomial ℤ) (c : ℤ) (e : ℕ)
    (hP : P.natDegree ≤ e) (r : R) :
    scaledEval P c e ((c : R) * r) = (c : R) ^ e * (P.map (Int.castRingHom R)).eval r := by
  rw [scaledEval, Polynomial.eval_eq_sum_range' (n := e + 1)
    (lt_of_le_of_lt (natDegree_map_le) (Nat.lt_succ_of_le hP)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hje : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow : (c : R) ^ e = (c : R) ^ (e - j) * (c : R) ^ j := (pow_sub_mul_pow _ hje).symm
  rw [coeff_map, eq_intCast, hpow]
  push_cast
  ring

theorem eval_map_int_eq_eval₂ {K : Type*} [Field K] [CharZero K] (α : K) (P : Polynomial ℤ) :
    (P.map (Int.castRingHom K)).eval α =
      (P.map (Int.castRingHom ℚ)).eval₂ (Rat.castHom K) α := by
  rw [eval_map, eval₂_map]
  congr 1
  exact RingHom.ext_int _ _

/-- The reduction of the square-specialisation lemma to
`NonsquareModuloPrimes.exists_prime_hom_nonsquare_of_not_isSquare`, over an arbitrary number field containing
a root `α` of `f` in which `H (α)` is not a square. -/
theorem false_of_modular_squares_allow_zero {K : Type*} [Field K] [NumberField K] (α : K)
    (f H : Polynomial ℚ) (hf0 : f ≠ 0) (hfα : f.eval₂ (Rat.castHom K) α = 0)
    (hnsq : ¬ IsSquare (H.eval₂ (Rat.castHom K) α))
    (d : ℕ) (hd : 0 < d) (G J : Polynomial ℤ)
    (hG : G.map (Int.castRingHom ℚ) = Polynomial.C (d : ℚ) * f)
    (hJ : J.map (Int.castRingHom ℚ) = Polynomial.C ((d : ℚ) ^ 2) * H)
    (hmod : ∃ N : ℕ, ∀ ℓ : ℕ, ℓ.Prime → N < ℓ → ∀ r : ZMod ℓ,
        (G.map (Int.castRingHom (ZMod ℓ))).eval r = 0 →
        IsSquare ((J.map (Int.castRingHom (ZMod ℓ))).eval r)) :
    False := by
  classical
  obtain ⟨Nmod, hNmod⟩ := hmod
  -- the leading coefficient of `G` and the integral element `a = c α`
  have hG0 : G ≠ 0 := by
    intro h
    rw [h, Polynomial.map_zero] at hG
    have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    exact hf0 ((mul_eq_zero.mp hG.symm).resolve_left (by simpa using hd0))
  set c : ℤ := G.leadingCoeff with hc
  have hc0 : c ≠ 0 := leadingCoeff_ne_zero.mpr hG0
  have hGeval : (G.map (Int.castRingHom K)).eval α = 0 := by
    rw [eval_map_int_eq_eval₂, hG, eval₂_mul, eval₂_C, hfα, mul_zero]
  have hGα : Polynomial.aeval α G = 0 := by
    rw [aeval_def, algebraMap_int_eq, ← eval_map]
    exact hGeval
  have ha : IsIntegral ℤ (c • α) := isIntegral_leadingCoeff_smul G α hGα
  let a : 𝓞 K := ⟨c • α, ha⟩
  have hacoe : algebraMap (𝓞 K) K a = (c : K) * α := by
    show c • α = (c : K) * α
    rw [zsmul_eq_mul]
  -- the element `b` of `𝓞 K`
  set k := J.natDegree with hk
  obtain ⟨b, hbdef⟩ : ∃ b : 𝓞 K, b = scaledEval J c (2 * k) a := ⟨_, rfl⟩
  have hJeval : (J.map (Int.castRingHom K)).eval α =
      ((d : K) ^ 2) * H.eval₂ (Rat.castHom K) α := by
    rw [eval_map_int_eq_eval₂, hJ, eval₂_mul, eval₂_C]
    simp
  have hbcoe : algebraMap (𝓞 K) K b = ((c : K) ^ k * d) ^ 2 * H.eval₂ (Rat.castHom K) α := by
    rw [hbdef, map_scaledEval, hacoe, scaledEval_mul J c (2 * k) (by omega), hJeval]
    ring
  -- `b` is not a square in `K`
  have hcK : (c : K) ≠ 0 := Int.cast_ne_zero.mpr hc0
  have hdK : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hbnsq : ¬ IsSquare (algebraMap (𝓞 K) K b) := by
    rintro ⟨y, hy⟩
    apply hnsq
    refine ⟨y / ((c : K) ^ k * d), ?_⟩
    have hne : (c : K) ^ k * d ≠ 0 := mul_ne_zero (pow_ne_zero _ hcK) hdK
    rw [hbcoe] at hy
    field_simp
    linear_combination hy
  -- a prime `ℓ` beyond every bound at which `b` is not a square
  obtain ⟨ℓ, hℓ, hℓN, φ, hφ⟩ :=
    ErdosProblems.Shared.NonsquareModuloPrimes.exists_prime_hom_nonsquare_of_not_isSquare b
      hbnsq (max Nmod c.natAbs)
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  -- `c` is a unit modulo `ℓ`
  have hcℓ : (c : ZMod ℓ) ≠ 0 := by
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have hle : ℓ ≤ c.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hc0) (Int.natCast_dvd.mp h)
    exact absurd (lt_of_le_of_lt (le_max_right _ _) hℓN) (not_lt.mpr hle)
  -- the root `r` of `G` modulo `ℓ`
  set r : ZMod ℓ := φ a * (c : ZMod ℓ)⁻¹ with hr
  have hφa : φ a = (c : ZMod ℓ) * r := by
    rw [hr, mul_left_comm, mul_inv_cancel₀ hcℓ, mul_one]
  have hGr : (G.map (Int.castRingHom (ZMod ℓ))).eval r = 0 := by
    have hzero : scaledEval G c G.natDegree a = 0 := by
      apply RingOfIntegers.coe_injective
      rw [map_scaledEval, hacoe, scaledEval_mul G c G.natDegree le_rfl, hGeval, mul_zero,
        map_zero]
    have h := congrArg φ hzero
    rw [map_scaledEval, hφa, scaledEval_mul G c G.natDegree le_rfl, map_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hcℓ)
  obtain ⟨s, hs⟩ := hNmod ℓ hℓ (lt_of_le_of_lt (le_max_left _ _) hℓN) r hGr
  have hφb : φ b = (c : ZMod ℓ) ^ (2 * k) * (J.map (Int.castRingHom (ZMod ℓ))).eval r := by
    rw [hbdef, map_scaledEval, hφa, scaledEval_mul J c (2 * k) (by omega)]
  apply hφ
  refine ⟨(c : ZMod ℓ) ^ k * s, ?_⟩
  rw [hφb, hs]
  ring

/-- Compatibility form of the square-specialisation contradiction, retaining the older
nonzero-square modular hypothesis. -/
theorem false_of_modular_squares {K : Type*} [Field K] [NumberField K] (α : K)
    (f H : Polynomial ℚ) (hf0 : f ≠ 0) (hfα : f.eval₂ (Rat.castHom K) α = 0)
    (hnsq : ¬ IsSquare (H.eval₂ (Rat.castHom K) α))
    (d : ℕ) (hd : 0 < d) (G J : Polynomial ℤ)
    (hG : G.map (Int.castRingHom ℚ) = Polynomial.C (d : ℚ) * f)
    (hJ : J.map (Int.castRingHom ℚ) = Polynomial.C ((d : ℚ) ^ 2) * H)
    (hmod : ∃ N : ℕ, ∀ ℓ : ℕ, ℓ.Prime → N < ℓ → ∀ r : ZMod ℓ,
        (G.map (Int.castRingHom (ZMod ℓ))).eval r = 0 →
        (J.map (Int.castRingHom (ZMod ℓ))).eval r ≠ 0 ∧
          IsSquare ((J.map (Int.castRingHom (ZMod ℓ))).eval r)) :
    False := by
  apply false_of_modular_squares_allow_zero α f H hf0 hfα hnsq d hd G J hG hJ
  obtain ⟨N, hN⟩ := hmod
  refine ⟨N, ?_⟩
  intro ℓ hℓ hlt r hGr
  exact (hN ℓ hℓ hlt r hGr).2

/-- **Polynomial form of `long243:res:squarespec`**: under the paper's modular hypothesis, `H`
is a square modulo the irreducible `f`. -/
theorem sq_sub_dvd_of_modular_squares (f H : Polynomial ℚ) (hf : Irreducible f)
    (d : ℕ) (hd : 0 < d) (G J : Polynomial ℤ)
    (hG : G.map (Int.castRingHom ℚ) = Polynomial.C (d : ℚ) * f)
    (hJ : J.map (Int.castRingHom ℚ) = Polynomial.C ((d : ℚ) ^ 2) * H)
    (hmod : ∃ N : ℕ, ∀ ℓ : ℕ, ℓ.Prime → N < ℓ → ∀ r : ZMod ℓ,
        (G.map (Int.castRingHom (ZMod ℓ))).eval r = 0 →
        (J.map (Int.castRingHom (ZMod ℓ))).eval r ≠ 0 ∧
          IsSquare ((J.map (Int.castRingHom (ZMod ℓ))).eval r)) :
    ∃ B : Polynomial ℚ, f ∣ B ^ 2 - H := by
  classical
  by_contra hno'
  have hno : ∀ B : Polynomial ℚ, ¬ f ∣ B ^ 2 - H := fun B hB => hno' ⟨B, hB⟩
  haveI : Fact (Irreducible f) := ⟨hf⟩
  have hof : AdjoinRoot.of f = Rat.castHom (AdjoinRoot f) := RingHom.ext_rat _ _
  have heval : ∀ P : Polynomial ℚ,
      P.eval₂ (Rat.castHom (AdjoinRoot f)) (AdjoinRoot.root f) = AdjoinRoot.mk f P := by
    intro P
    rw [← hof, ← AdjoinRoot.algebraMap_eq, ← aeval_def, AdjoinRoot.aeval_eq]
  refine false_of_modular_squares (K := AdjoinRoot f) (AdjoinRoot.root f) f H hf.ne_zero
    ?_ ?_ d hd G J hG hJ hmod
  · rw [heval, AdjoinRoot.mk_self]
  · rintro ⟨y, hy⟩
    obtain ⟨B, rfl⟩ := AdjoinRoot.mk_surjective y
    apply hno B
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, sq, ← hy, heval, sub_self]

/-- **`long243:res:squarespec`, unconditionally.**  The statement of
`ErdosProblems.Erdos243.PaperCompleteR21.SquareSpecialisation`, written out in full. -/
theorem squareSpecialisation_holds :
    ∀ (L₀ : Type) [Field L₀] [Algebra ℚ L₀] (α : L₀) (f H : Polynomial ℚ),
      Irreducible f → Polynomial.aeval α f = 0 → Polynomial.aeval α H ≠ 0 →
      ∀ (d : ℕ), 0 < d → ∀ G J : Polynomial ℤ,
      G.map (Int.castRingHom ℚ) = Polynomial.C (d : ℚ) * f →
      J.map (Int.castRingHom ℚ) = Polynomial.C ((d : ℚ) ^ 2) * H →
      (∃ N : ℕ, ∀ ℓ : ℕ, ℓ.Prime → N < ℓ → ∀ r : ZMod ℓ,
          (G.map (Int.castRingHom (ZMod ℓ))).eval r = 0 →
          (J.map (Int.castRingHom (ZMod ℓ))).eval r ≠ 0 ∧
            IsSquare ((J.map (Int.castRingHom (ZMod ℓ))).eval r)) →
      ∃ β ∈ IntermediateField.adjoin ℚ ({α} : Set L₀),
        β ≠ 0 ∧ β ^ 2 = Polynomial.aeval α H := by
  intro L₀ _ _ α f H hf hfα hHα d hd G J hG hJ hmod
  obtain ⟨B, hB⟩ := sq_sub_dvd_of_modular_squares f H hf d hd G J hG hJ hmod
  have hsq : Polynomial.aeval α B ^ 2 = Polynomial.aeval α H := by
    obtain ⟨q, hq⟩ := hB
    have h1 : Polynomial.aeval α (B ^ 2 - H) = Polynomial.aeval α (f * q) := by rw [hq]
    rw [map_sub, map_pow, map_mul, hfα, zero_mul, sub_eq_zero] at h1
    exact h1
  refine ⟨Polynomial.aeval α B, ?_, ?_, hsq⟩
  · have hmem : Polynomial.aeval α B ∈ Algebra.adjoin ℚ ({α} : Set L₀) := by
      rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range]
      exact ⟨B, rfl⟩
    have hle : Algebra.adjoin ℚ ({α} : Set L₀)
        ≤ (IntermediateField.adjoin ℚ ({α} : Set L₀)).toSubalgebra :=
      Algebra.adjoin_le fun x hx => IntermediateField.subset_adjoin ℚ _ hx
    exact hle hmem
  · intro h
    apply hHα
    rw [← hsq, h]
    ring






end ErdosProblems.Erdos243.PaperCompleteR21

end
end Cook26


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
  | h n ih =>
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
    rw [Nat.factorization_mul hu.ne' hc.ne', Finsupp.add_apply]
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
      exact mem_image.mpr ⟨1,mem_Icc.mpr ⟨le_rfl, by have := hw h1 h2; omega⟩,if_pos h1⟩
    have hpp : p^2 ≤ 6*k := (Nat.pow_le_pow_right hp.pos (show 2 ≤ i by omega)).trans h2
    have hpk : p ≤ k/8 := by
      by_contra! h
      have : k < 8*p := by omega
      nlinarith
    have hv1 := hv 1 (by simpa using hpk)
    exact mem_image.mpr ⟨1,mem_Icc.mpr ⟨le_rfl, by omega⟩,by rw [if_neg (by omega : ¬4*k < p),he]⟩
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
  | h k ih =>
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
      simp only [Finsupp.add_apply]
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
    enter [1, 2, k, 2, k']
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
  simp only [finset_sum_coeff, coeff_mul_natCast, coeff_X_pow, ite_mul, zero_mul, ← cast_mul]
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
    rw [show f l = _ from dif_pos hl]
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
#print axioms impossible
end Rates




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
    exact (continuous_const.mul (continuous_finset_prod _ (fun _ _ => continuous_id.add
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
  simpa only [Real.rpow_natCast] using h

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

#print Rate
#check higher
#print axioms higher
end Rates



