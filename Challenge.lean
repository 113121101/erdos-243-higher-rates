module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.SpecificLimits.Basic

public section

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
  sorry
