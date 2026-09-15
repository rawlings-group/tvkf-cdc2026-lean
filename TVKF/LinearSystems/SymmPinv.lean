import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Real.StarOrdered
import Mathlib.Analysis.Matrix.PosDef
import TVKF.LinearSystems.QuadForm
/-!
# Pseudoinverse of a real symmetric matrix

The estimation development needs the Moore–Penrose pseudoinverse only for
real symmetric (in practice positive semidefinite) matrices — the prior
penalty `‖·‖²_{Σ₀†}` — where it is cheap: diagonalize by the spectral
theorem and invert the nonzero eigenvalues. Junk-value inversion in `ℝ`
(`(0 : ℝ)⁻¹ = 0`) makes the definition uniform.

* `LinearSystems.symmPinv hP` — the pseudoinverse of a symmetric `P`.
* `symmPinv_isHermitian`, `self_mul_symmPinv_mul_self` (`P P† P = P`),
  `PosSemidef.symmPinv` (positive semidefiniteness).

Further API (range identities, the quadratic-form bound `eq:rangebound` of
the C2-necessity argument) is added as the `Estimation` track consumes it.
-/

namespace LinearSystems

open Matrix

variable {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}

/-- The Moore–Penrose pseudoinverse of a real symmetric matrix, via the
spectral theorem: invert the nonzero eigenvalues in the eigenbasis. -/
noncomputable def symmPinv (hP : P.IsHermitian) : Matrix (Fin n) (Fin n) ℝ :=
  (hP.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
    diagonal (fun i => (hP.eigenvalues i)⁻¹) *
    star (hP.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)

/-- Spectral decomposition of `P` in the `U * D * Uᴴ` form. -/
lemma isHermitian_spectral_eq (hP : P.IsHermitian) :
    P = (hP.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      diagonal hP.eigenvalues *
      star (hP.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
  have hspec := hP.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  simpa using hspec

/-- The pseudoinverse of a symmetric matrix is symmetric. -/
lemma symmPinv_isHermitian (hP : P.IsHermitian) :
    (symmPinv hP).IsHermitian := by
  unfold symmPinv
  rw [star_eq_conjTranspose]
  exact isHermitian_mul_mul_conjTranspose _
    (isHermitian_diagonal (fun i => (hP.eigenvalues i)⁻¹))

/-- Conjugation by a matrix with `star U * U = 1` is multiplicative. -/
private lemma conj_mul (U A B : Matrix (Fin n) (Fin n) ℝ)
    (hUU : star U * U = 1) :
    (U * A * star U) * (U * B * star U) = U * (A * B) * star U := by
  have hassoc : (U * A * star U) * (U * B * star U)
      = U * A * (star U * U) * (B * star U) := by noncomm_ring
  rw [hassoc, hUU, mul_one]
  noncomm_ring

private lemma conj_mul₃ (U A B C : Matrix (Fin n) (Fin n) ℝ)
    (hUU : star U * U = 1) :
    (U * A * star U) * (U * B * star U) * (U * C * star U)
      = U * (A * B * C) * star U := by
  rw [conj_mul U A B hUU, conj_mul U (A * B) C hUU]

/-- `P` and `P†` commute (both are diagonal in the eigenbasis). -/
private lemma self_mul_symmPinv_comm (hP : P.IsHermitian) :
    P * symmPinv hP = symmPinv hP * P := by
  have hUU := Unitary.coe_star_mul_self hP.eigenvectorUnitary
  have hdiag : diagonal hP.eigenvalues
        * diagonal (fun i => (hP.eigenvalues i)⁻¹)
      = diagonal (fun i => (hP.eigenvalues i)⁻¹)
        * diagonal hP.eigenvalues := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    ring
  -- conjugation absorbs the product D · D⁻¹ and D⁻¹ · D
  have hconj_D_Dinv := conj_mul
    (hP.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    (diagonal hP.eigenvalues)
    (diagonal (fun i => (hP.eigenvalues i)⁻¹)) hUU
  have hconj_Dinv_D := conj_mul
    (hP.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    (diagonal (fun i => (hP.eigenvalues i)⁻¹))
    (diagonal hP.eigenvalues) hUU
  have hPinv_spectral : symmPinv hP =
      (hP.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        diagonal (fun i => (hP.eigenvalues i)⁻¹) *
        star (hP.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := rfl
  have hspec := isHermitian_spectral_eq hP
  calc P * symmPinv hP
      = ((hP.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
          diagonal hP.eigenvalues *
          star (hP.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *
        ((hP.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
          diagonal (fun i => (hP.eigenvalues i)⁻¹) *
          star (hP.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) := by
        rw [← hspec, ← hPinv_spectral]
    _ = (hP.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        (diagonal hP.eigenvalues
          * diagonal (fun i => (hP.eigenvalues i)⁻¹)) *
        star (hP.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) :=
        hconj_D_Dinv
    _ = (hP.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        (diagonal (fun i => (hP.eigenvalues i)⁻¹)
          * diagonal hP.eigenvalues) *
        star (hP.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
        rw [hdiag]
    _ = ((hP.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
          diagonal (fun i => (hP.eigenvalues i)⁻¹) *
          star (hP.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *
        ((hP.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
          diagonal hP.eigenvalues *
          star (hP.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) :=
        hconj_Dinv_D.symm
    _ = symmPinv hP * P := by
        rw [← hspec, ← hPinv_spectral]

/-- `P P† P = P`. -/
lemma self_mul_symmPinv_mul_self (hP : P.IsHermitian) :
    P * symmPinv hP * P = P := by
  have hUU := Unitary.coe_star_mul_self hP.eigenvectorUnitary
  have hdiag : diagonal hP.eigenvalues *
      diagonal (fun i => (hP.eigenvalues i)⁻¹) * diagonal hP.eigenvalues
        = diagonal hP.eigenvalues := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    rcases eq_or_ne (hP.eigenvalues i) 0 with h | h
    · simp [h]
    · field_simp
  have hconj_triple := conj_mul₃
    (hP.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    (diagonal hP.eigenvalues) (diagonal (fun i => (hP.eigenvalues i)⁻¹))
    (diagonal hP.eigenvalues) hUU
  rw [hdiag, ← isHermitian_spectral_eq hP] at hconj_triple
  have hPinv_spectral : symmPinv hP =
      (hP.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        diagonal (fun i => (hP.eigenvalues i)⁻¹) *
        star (hP.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := rfl
  rw [hPinv_spectral]
  exact hconj_triple

/-- The pseudoinverse of a positive semidefinite matrix is positive
semidefinite. -/
lemma _root_.Matrix.PosSemidef.symmPinv (hP : P.PosSemidef) :
    (LinearSystems.symmPinv hP.1).PosSemidef := by
  have hev : ∀ i, 0 ≤ (hP.1.eigenvalues i)⁻¹ := fun i =>
    inv_nonneg.mpr (hP.eigenvalues_nonneg i)
  have hdiag : (diagonal (fun i => (hP.1.eigenvalues i)⁻¹)).PosSemidef :=
    posSemidef_diagonal_iff.mpr hev
  have hconj_psd := hdiag.mul_mul_conjTranspose_same
    (hP.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  unfold LinearSystems.symmPinv
  rw [star_eq_conjTranspose]
  exact hconj_psd

/-- **Range as kernel annihilator** (SVD-free `U₂'v = 0` criterion):
for symmetric PSD `P`, a vector lies in the range of `P` iff it is
orthogonal to the kernel of `P`. -/
lemma mem_range_iff_forall_ker {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (v : Fin n → ℝ) :
    (∃ z, v = P *ᵥ z) ↔ ∀ u, P *ᵥ u = 0 → u ⬝ᵥ v = 0 := by
  have hPt : Pᵀ = P := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hP.1
  constructor
  · rintro ⟨z, rfl⟩ u hu
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hPt, hu,
      zero_dotProduct]
  · -- reverse: orthogonality to ker P implies v ∈ range P
    intro horth
    refine ⟨symmPinv hP.1 *ᵥ v, ?_⟩
    -- w is the residual v − P P† v; show w = 0
    set w := v - P *ᵥ (symmPinv hP.1 *ᵥ v) with hw_def
    have hPPinv : P * (P * symmPinv hP.1) = P := by
      rw [self_mul_symmPinv_comm hP.1, ← Matrix.mul_assoc,
        self_mul_symmPinv_mul_self hP.1]
    have hw_ker : P *ᵥ w = 0 := by
      rw [hw_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]
      rw [show P * P * symmPinv hP.1 = P from by
        rw [Matrix.mul_assoc]; exact hPPinv]
      simp
    have hw_orth_v : w ⬝ᵥ v = 0 := horth w hw_ker
    have hw_orth_img : w ⬝ᵥ (P *ᵥ (symmPinv hP.1 *ᵥ v)) = 0 := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hPt, hw_ker,
        zero_dotProduct]
    have hw_self_zero : w ⬝ᵥ w = 0 := by
      have hw_dot_split : w ⬝ᵥ v
          = w ⬝ᵥ w + w ⬝ᵥ (P *ᵥ (symmPinv hP.1 *ᵥ v)) := by
        rw [← dotProduct_add]
        congr 1
        rw [hw_def]
        module
      rw [hw_orth_v, hw_orth_img] at hw_dot_split
      linarith
    have hw_zero : w = 0 := dotProduct_self_eq_zero.mp hw_self_zero
    have hv_eq : v = P *ᵥ (symmPinv hP.1 *ᵥ v) + w := by
      rw [hw_def]
      module
    rw [hw_zero, add_zero] at hv_eq
    exact hv_eq

/-- For `P ≻ 0` the symmetric pseudoinverse is the inverse (`Σ₀† = Σ₀⁻¹`). -/
lemma symmPinv_eq_inv {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    symmPinv hP.1 = P⁻¹ := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hPPinvP := self_mul_symmPinv_mul_self hP.1
  calc symmPinv hP.1 = (P⁻¹ * P) * symmPinv hP.1 * (P * P⁻¹) := by
        rw [Matrix.nonsing_inv_mul P hdet, Matrix.mul_nonsing_inv P hdet,
          Matrix.one_mul, Matrix.mul_one]
    _ = P⁻¹ * (P * symmPinv hP.1 * P) * P⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = P⁻¹ * P * P⁻¹ := by rw [hPPinvP]
    _ = P⁻¹ := by rw [Matrix.nonsing_inv_mul P hdet, Matrix.one_mul]

/-- The prior energy of an image point: `(Wz)'W†(Wz) = z'Wz`. -/
theorem quadForm_symmPinv_image {k : ℕ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hW : W.PosSemidef) (z : Fin k → ℝ) :
    quadForm (symmPinv hW.1) (W *ᵥ z) = quadForm W z := by
  have hWt : Wᵀ = W := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hW.1
  rw [quadForm_mulVec, hWt, self_mul_symmPinv_mul_self hW.1]


end LinearSystems
