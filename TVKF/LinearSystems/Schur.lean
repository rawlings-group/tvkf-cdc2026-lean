import TVKF.LinearSystems.Complexify
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Architect

/-!
# Schur stability

A real square matrix `A` is *Schur stable* when every complex eigenvalue lies
strictly inside the unit disc. This is the discrete-time stability notion the
`Estimation` track is built on: the closed-loop filter matrices produced by
the Riccati/LQR machinery are Schur, and Schur stability is exactly geometric
decay of the powers `A ^ k`.

Main results:

* `LinearSystems.IsSchurStable` — the defining predicate, via `spectrum ℂ`.
* `LinearSystems.isSchurStable_iff_spectralRadius_lt_one` — the
  `spectralRadius` form.
* `LinearSystems.exists_pow_norm_le_of_spectrum_lt_one` — geometric decay
  `‖M ^ k‖ ≤ c * ρ ^ k` with `ρ < 1` for complex matrices with spectrum in
  the open unit disc (the Gelfand-formula core).
* `LinearSystems.IsSchurStable.exists_pow_norm_le` — Schur stability implies
  `‖A ^ k‖ ≤ c * ρ ^ k` for real matrices (delegates to the complex version
  via `complexify`).
* `LinearSystems.IsSchurStable.transpose` — invariance under transposition.

The converse eigenvector argument and the packaged equivalence live in
`SchurConverse.lean`.

Norm conventions: matrix norms in this file are the `L∞` operator norm
(`Matrix.Norms.Operator`), vector norms the sup norm; by finite-dimensional
norm equivalence the *existence* statements are norm-independent.
-/

namespace LinearSystems

open Matrix Filter

open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real square matrix is **Schur stable** if every eigenvalue of its
complexification lies strictly inside the unit disc of `ℂ`. -/
@[blueprint "def:isSchurStable"
  (statement := /-- A matrix $A \in \mathbb{R}^{n \times n}$ is \emph{Schur stable} if every
    eigenvalue $\mu \in \mathbb{C}$ of $A$ satisfies $|\mu| < 1$. -/)]
def IsSchurStable (A : Matrix ι ι ℝ) : Prop :=
  ∀ μ ∈ spectrum ℂ (complexify A), ‖μ‖ < 1

/-- With an empty index type the matrix algebra is trivial and the spectrum
is empty. -/
private lemma spectrum_complexify_eq_empty (A : Matrix ι ι ℝ)
    (hn : IsEmpty ι) : spectrum ℂ (complexify A) = ∅ := by
  haveI : Subsingleton (Matrix ι ι ℂ) :=
    ⟨fun M N => by ext i j; exact (hn.false i).elim⟩
  exact spectrum.of_subsingleton _

/-- If every element of the spectrum has norm < 1, then `spectralRadius < 1`.
Handles the `isEmpty`/`Nonempty` dispatch on the index type. -/
private lemma spectralRadius_lt_one_of_forall_norm_lt {M : Matrix ι ι ℂ}
    (hM : ∀ μ ∈ spectrum ℂ M, ‖μ‖ < 1) :
    spectralRadius ℂ M < 1 := by
  rcases isEmpty_or_nonempty ι with hn | hn
  · haveI : Subsingleton (Matrix ι ι ℂ) :=
      ⟨fun P Q => by ext i j; exact (hn.false i).elim⟩
    rw [spectralRadius, spectrum.of_subsingleton (a := M)]
    simp
  · haveI : Nontrivial (Matrix ι ι ℂ) := by
      refine ⟨0, 1, fun h => ?_⟩
      obtain ⟨i⟩ := hn
      have hdiagonal := congrFun (congrFun h i) i
      simp at hdiagonal
    have hspectrum_nnnorm_lt : ∀ z ∈ spectrum ℂ M, ‖z‖₊ < 1 := fun z hz => by
      simpa [← NNReal.coe_lt_coe] using hM z hz
    simpa using spectrum.spectralRadius_lt_of_forall_lt M hspectrum_nnnorm_lt

/-- Schur stability is equivalent to `spectralRadius ℂ A < 1`. -/
@[blueprint "lem:isSchurStable-iff-spectralRadius"
  (statement := /-- $A$ is Schur stable if and only if its spectral radius satisfies $\rho(A) <
    1$. -/)
  (proof := /-- The spectral radius is the supremum of $|\mu|$ over the
    spectrum, which over $\mathbb{C}$ is nonempty and compact, so the
    supremum is attained; the two conditions coincide. -/)]
theorem isSchurStable_iff_spectralRadius_lt_one (A : Matrix ι ι ℝ) :
    IsSchurStable A ↔ spectralRadius ℂ (complexify A) < 1 := by
  constructor
  · exact spectralRadius_lt_one_of_forall_norm_lt
  · intro hrad μ hμ
    have hle : (‖μ‖₊ : ENNReal) ≤ spectralRadius ℂ (complexify A) :=
      le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ (complexify A)) => (‖k‖₊ : ENNReal)) μ hμ
    have hnorm_lt : ‖μ‖₊ < 1 := ENNReal.coe_lt_one_iff.mp (lt_of_le_of_lt hle hrad)
    exact_mod_cast hnorm_lt

/-- **Geometric decay for complex matrices** with spectrum inside the
open unit disc. The Gelfand-formula core: pick `r` between the spectral
radius and `1`, use the `limsup` root bound to get `‖M ^ k‖ ≤ r ^ k`
eventually, then absorb the finite prefix into a multiplicative constant. -/
theorem exists_pow_norm_le_of_spectrum_lt_one {M : Matrix ι ι ℂ}
    (hM : ∀ μ ∈ spectrum ℂ M, ‖μ‖ < 1) :
    ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k : ℕ, ‖M ^ k‖ ≤ c * ρ ^ k := by
  -- stage: establish spectralRadius < 1 from the pointwise hypothesis
  have hrad : spectralRadius ℂ M < 1 := spectralRadius_lt_one_of_forall_norm_lt hM
  -- stage: pick r with spectralRadius < r < 1
  obtain ⟨r, hrad_lt_r, hr_lt_one⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hrad
  have hr0 : 0 < r := by
    rcases eq_or_lt_of_le (zero_le r) with hr_zero | hr_pos
    · exact absurd (hr_zero ▸ hrad_lt_r) (by simp)
    · exact hr_pos
  have hrlt1 : (r : ℝ) < 1 := by exact_mod_cast hr_lt_one
  -- stage: Gelfand limsup bound gives ‖M ^ k‖^(1/k) < r eventually
  have hev : ∀ᶠ k : ℕ in atTop,
      (‖M ^ k‖₊ : ENNReal) ^ (1 / (k : ℝ)) < (r : ENNReal) :=
    Filter.eventually_lt_of_limsup_lt
      (lt_of_le_of_lt
        (spectrum.limsup_pow_nnnorm_pow_one_div_le_spectralRadius M) hrad_lt_r)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  -- stage: convert the root bound into ‖M ^ k‖ ≤ r ^ k for k ≥ K + 1
  have heventual_pow_bound : ∀ k : ℕ, K + 1 ≤ k → ‖M ^ k‖ ≤ (r : ℝ) ^ k := by
    intro k hk
    have hknz : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hroot_bound := hK k (le_trans (Nat.le_succ K) hk)
    have hpowered_bound : ((‖M ^ k‖₊ : ENNReal) ^ (1 / (k : ℝ))) ^ (k : ℝ)
        ≤ ((r : ENNReal)) ^ (k : ℝ) :=
      ENNReal.rpow_le_rpow hroot_bound.le (Nat.cast_nonneg k)
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hknz,
      ENNReal.rpow_one, ENNReal.rpow_natCast] at hpowered_bound
    have hpow_bound : ‖M ^ k‖₊ ≤ r ^ k := by exact_mod_cast hpowered_bound
    calc ‖M ^ k‖ = ((‖M ^ k‖₊ : ℝ)) := rfl
    _ ≤ ((r ^ k : NNReal) : ℝ) := by exact_mod_cast hpow_bound
    _ = (r : ℝ) ^ k := by push_cast; ring
  -- stage: absorb the finite prefix into the constant
  set ρ : ℝ := (r : ℝ)
  refine ⟨1 + ∑ j ∈ Finset.range (K + 1), ‖M ^ j‖ / ρ ^ j, ρ,
    by positivity, hr0, hrlt1, fun k => ?_⟩
  rcases lt_or_ge k (K + 1) with hk | hk
  · -- k in the finite prefix: its own term of the sum dominates.
    have hterm : ‖M ^ k‖ / ρ ^ k
        ≤ ∑ j ∈ Finset.range (K + 1), ‖M ^ j‖ / ρ ^ j :=
      Finset.single_le_sum (f := fun j => ‖M ^ j‖ / ρ ^ j)
        (fun j _ => by positivity) (Finset.mem_range.mpr hk)
    have hpow : (0 : ℝ) < ρ ^ k := by positivity
    calc ‖M ^ k‖ = ‖M ^ k‖ / ρ ^ k * ρ ^ k := by field_simp
    _ ≤ (1 + ∑ j ∈ Finset.range (K + 1), ‖M ^ j‖ / ρ ^ j) * ρ ^ k := by
        have hnormalized_le : ‖M ^ k‖ / ρ ^ k
            ≤ 1 + ∑ j ∈ Finset.range (K + 1), ‖M ^ j‖ / ρ ^ j :=
          le_trans hterm (by linarith)
        exact mul_le_mul_of_nonneg_right hnormalized_le hpow.le
  · -- k beyond the prefix: the Gelfand bound applies and the constant is ≥ 1.
    have htail_bound : ‖M ^ k‖ ≤ ρ ^ k := heventual_pow_bound k hk
    have hconstant_ge_one :
        (1 : ℝ) ≤ 1 + ∑ j ∈ Finset.range (K + 1), ‖M ^ j‖ / ρ ^ j := by
      have hsum_nonneg :
          (0 : ℝ) ≤ ∑ j ∈ Finset.range (K + 1), ‖M ^ j‖ / ρ ^ j :=
        Finset.sum_nonneg fun j _ => by positivity
      linarith
    calc ‖M ^ k‖ ≤ ρ ^ k := htail_bound
    _ = 1 * ρ ^ k := (one_mul _).symm
    _ ≤ (1 + ∑ j ∈ Finset.range (K + 1), ‖M ^ j‖ / ρ ^ j) * ρ ^ k :=
        mul_le_mul_of_nonneg_right hconstant_ge_one (by positivity)

/-- **Schur stability implies geometric decay of powers.** If every eigenvalue
of `A` lies strictly inside the unit disc, then `‖A ^ k‖ ≤ c * ρ ^ k` for some
`c > 0` and `ρ ∈ (0, 1)`, in the `L∞` operator norm. Delegates to the complex
Gelfand argument (`exists_pow_norm_le_of_spectrum_lt_one`) applied to
`complexify A`, transferring the operator norm via `linfty_opNorm_complexify`. -/
@[blueprint "thm:schur-pow-decay"
  (statement := /-- If $A$ is Schur stable, there exist $c > 0$ and $\rho \in (0, 1)$ with
    $\|A^{k}\| \le c\,\rho^{k}$ for every $k \ge 0$. -/)
  (proof := /-- Pick $\rho$ with $\rho(A) < \rho < 1$. By the Gelfand
    formula $\|A^{k}\|^{1/k} \to \rho(A)$, so $\|A^{k}\| \le \rho^{k}$ for
    all large $k$; enlarging the constant covers the finite prefix. -/)]
theorem IsSchurStable.exists_pow_norm_le {A : Matrix ι ι ℝ}
    (hA : IsSchurStable A) :
    ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k : ℕ, ‖A ^ k‖ ≤ c * ρ ^ k := by
  -- Apply the complex Gelfand argument to complexify A, then transfer the norm.
  obtain ⟨c, ρ, hc, hρ0, hρ1, hbound⟩ := exists_pow_norm_le_of_spectrum_lt_one hA
  exact ⟨c, ρ, hc, hρ0, hρ1, fun k => by
    have := hbound k
    rwa [← complexify_pow, linfty_opNorm_complexify] at this⟩

/-- Schur stability is invariant under transposition (the spectrum is). -/
lemma IsSchurStable.transpose {A : Matrix ι ι ℝ}
    (hA : IsSchurStable A) : IsSchurStable Aᵀ := by
  intro μ hμ
  refine hA μ ?_
  rcases isEmpty_or_nonempty ι with hn | hn
  · exfalso
    rw [spectrum_complexify_eq_empty Aᵀ hn] at hμ
    exact absurd hμ (Set.notMem_empty μ)
  · rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hμ ⊢
    rwa [show complexify Aᵀ = (complexify A)ᵀ from rfl,
      Matrix.charpoly_transpose] at hμ

end LinearSystems
