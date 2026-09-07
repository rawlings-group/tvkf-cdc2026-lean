import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Choose.Sum
import Architect

/-!
# Sampled lower bound for polynomials

The quantitative Gramian bound of the C2-necessity argument
(`eq:polysample` of Rawlings–Quah–Müller 2026a) rests on the following fact:
for a complex polynomial `q` of degree at most `d`, the sampled energy
`∑_{k < T} ‖q(k)‖²` grows at least linearly in `T`, with rate proportional
to `‖q(0)‖²` and a constant depending only on `d`:

`∑_{k < T} ‖q(k)‖² ≥ γ_d · T · ‖q(0)‖²`, with `γ_d := 1 / (2 (d+1)³ 4^(d+1))`.

The proof avoids Lagrange interpolation: for every stride `h` the
`(d+1)`-st forward difference of `x ↦ q(hx)` vanishes
(`Polynomial.fwdDiff_iter_eq_zero_of_degree_lt`), which expresses `q(0)` as
a signed binomial combination of `q(h), q(2h), …, q((d+1)h)` and yields
`‖q(0)‖² ≤ (d+1)·4^(d+1) · ∑_{r=1}^{d+1} ‖q(rh)‖²`. Summing over the strides
`h = 1, …, H` with `H := (T-1)/(d+1)` and counting multiplicities (each
sample point `k = r·h` arises for at most `d+1` pairs) gives the linear
growth.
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
  have hinner : ∀ i ∈ range (d + 1),
      ∑ h ∈ Icc 1 H, F ((i + 1) * h) ≤ ∑ k ∈ range T, F k := by
    intro i hi
    rw [Finset.mem_range] at hi
    have himg : ∑ k ∈ (Icc 1 H).image (fun h => (i + 1) * h), F k
        = ∑ h ∈ Icc 1 H, F ((i + 1) * h) := by
      refine Finset.sum_image fun x _ y _ hxy => ?_
      exact Nat.eq_of_mul_eq_mul_left (by omega) hxy
    rw [← himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hF k)
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨h, hh, rfl⟩ := hk
    rw [Finset.mem_Icc] at hh
    rw [Finset.mem_range]
    have h1 : (i + 1) * h ≤ (d + 1) * H :=
      Nat.mul_le_mul (by omega) hh.2
    exact Nat.lt_of_le_of_lt (le_trans h1 hHT) (Nat.sub_lt hT one_pos)
  calc ∑ i ∈ range (d + 1), ∑ h ∈ Icc 1 H, F ((i + 1) * h)
      ≤ ∑ _i ∈ range (d + 1), ∑ k ∈ range T, F k := Finset.sum_le_sum hinner
  _ = (d + 1 : ℝ) * ∑ k ∈ range T, F k := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring

end LinearSystems
