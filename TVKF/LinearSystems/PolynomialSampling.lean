import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Choose.Sum
import Architect

/-!
# Multiplicity bound for polynomial sampling

This file contains the counting step shared by the polynomial-sampling
arguments. In the paper's Lagrange proof of `eq:polysample`, one first bounds
the value at zero by samples along each stride `h`. Summing those bounds for
`h = 1, …, H` produces samples at indices `(i+1)h`. For a fixed offset `i`,
these indices are distinct and lie below `T`; summing over the `d+1` offsets
therefore counts each sample at most `d+1` times.

`PolynomialSamplingLagrange.lean` uses this lemma on the verified paper route.
`PolynomialSamplingForward.lean` also uses it in the separate forward-
difference proof.
-/

namespace LinearSystems

open Finset Polynomial

open scoped fwdDiff

/-- **Multiplicity count**: summing `F((i+1)·h)` over strides `h ∈ [1, H]` and
offsets `i < d+1` hits each sample point below `T` at most `d+1` times. -/
lemma double_sum_le (d H T : ℕ) (F : ℕ → ℝ) (hF : ∀ k, 0 ≤ F k)
    (hHT : (d + 1) * H ≤ T - 1) (hT : 1 ≤ T) :
    ∑ h ∈ Icc 1 H, ∑ i ∈ range (d + 1), F ((i + 1) * h)
      ≤ (d + 1 : ℝ) * ∑ k ∈ range T, F k := by
  rw [Finset.sum_comm]
  have hoffset_sum_le : ∀ i ∈ range (d + 1),
      ∑ h ∈ Icc 1 H, F ((i + 1) * h) ≤ ∑ k ∈ range T, F k := by
    intro i hi
    rw [Finset.mem_range] at hi
    have himage_sum : ∑ k ∈ (Icc 1 H).image (fun h => (i + 1) * h), F k
        = ∑ h ∈ Icc 1 H, F ((i + 1) * h) := by
      refine Finset.sum_image fun x _ y _ hxy => ?_
      exact Nat.eq_of_mul_eq_mul_left (by omega) hxy
    rw [← himage_sum]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hF k)
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨h, hh, rfl⟩ := hk
    rw [Finset.mem_Icc] at hh
    rw [Finset.mem_range]
    have hsample_le : (i + 1) * h ≤ (d + 1) * H :=
      Nat.mul_le_mul (by omega) hh.2
    exact Nat.lt_of_le_of_lt (le_trans hsample_le hHT) (Nat.sub_lt hT one_pos)
  calc ∑ i ∈ range (d + 1), ∑ h ∈ Icc 1 H, F ((i + 1) * h)
      ≤ ∑ _i ∈ range (d + 1), ∑ k ∈ range T, F k :=
        Finset.sum_le_sum hoffset_sum_le
  _ = (d + 1 : ℝ) * ∑ k ∈ range T, F k := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring

end LinearSystems
