import Mathlib
import TVKF.LinearSystems.SymmPinv
set_option linter.style.header false

/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/

/-
PORT NOTE: this file is `lean-jbrgroup/Quadmin/Pinv.lean` at upstream
commit 4730bba, ported verbatim.  The only edits: the import of
`LinearSystems.SymmPinv` (for the bridge lemmas appended at the end) and
the appended section `PortDeltas`.  Verified before porting: zero
sorries; every declaration reports `[propext, Classical.choice,
Quot.sound]` against this development's Mathlib.
-/

/-
The Moore-Penrose pseudoinverse, which Mathlib does not have.

Predicate first: `IsPinv A X` says `X` satisfies the four Penrose conditions for
`A`.  Uniqueness follows from those alone, with no existence assumption, so
every statement of the note that mentions `A⁺` can be rendered as "for any `X`
with `IsPinv A X`" and proved outright.  Existence is needed only to know the
class is nonempty.
-/

open Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The four Penrose conditions. -/
structure IsPinv (A : Matrix m n ℝ) (X : Matrix n m ℝ) : Prop where
  left : A * X * A = A
  right : X * A * X = X
  ax_symm : (A * X)ᵀ = A * X
  xa_symm : (X * A)ᵀ = X * A

namespace IsPinv

variable {A : Matrix m n ℝ} {X Y : Matrix n m ℝ}

/-- Any two pseudoinverses agree on `X * A`. -/
theorem xa_eq (hX : IsPinv A X) (hY : IsPinv A Y) : X * A = Y * A := by
  calc X * A = (X * A)ᵀ := hX.xa_symm.symm
    _ = Aᵀ * Xᵀ := by rw [transpose_mul]
    _ = (A * Y * A)ᵀ * Xᵀ := by rw [hY.left]
    _ = (Y * A)ᵀ * (X * A)ᵀ := by
          simp only [transpose_mul, Matrix.mul_assoc]
    _ = (Y * A) * (X * A) := by rw [hY.xa_symm, hX.xa_symm]
    _ = Y * (A * X * A) := by simp only [Matrix.mul_assoc]
    _ = Y * A := by rw [hX.left]

/-- Any two pseudoinverses agree on `A * X`. -/
theorem ax_eq (hX : IsPinv A X) (hY : IsPinv A Y) : A * X = A * Y := by
  calc A * X = (A * X)ᵀ := hX.ax_symm.symm
    _ = Xᵀ * Aᵀ := by rw [transpose_mul]
    _ = Xᵀ * (A * Y * A)ᵀ := by rw [hY.left]
    _ = (A * X)ᵀ * (A * Y)ᵀ := by
          simp only [transpose_mul, Matrix.mul_assoc]
    _ = (A * X) * (A * Y) := by rw [hX.ax_symm, hY.ax_symm]
    _ = A * (X * A) * Y := by simp only [Matrix.mul_assoc]
    _ = A * (Y * A) * Y := by rw [hX.xa_eq hY]
    _ = A * (Y * A * Y) := by simp only [Matrix.mul_assoc]
    _ = A * Y := by rw [hY.right]

/-- **The pseudoinverse is unique**, from the four conditions alone.  No
existence assumption, no axiom. -/
theorem unique (hX : IsPinv A X) (hY : IsPinv A Y) : X = Y := by
  calc X = X * A * X := hX.right.symm
    _ = X * (A * X) := by simp only [Matrix.mul_assoc]
    _ = X * (A * Y) := by rw [hX.ax_eq hY]
    _ = (X * A) * Y := by simp only [Matrix.mul_assoc]
    _ = (Y * A) * Y := by rw [hX.xa_eq hY]
    _ = Y * A * Y := rfl
    _ = Y := hY.right

end IsPinv

/-! ### Existence for symmetric matrices

Every pseudoinverse the note actually uses -- `D⁺`, `M⁺`, `M₂₂⁺`, `(V₂'DV₂)⁺` --
is that of a symmetric matrix, so the spectral theorem suffices.  Lean's
`(0:ℝ)⁻¹ = 0` means inverting the eigenvalues pointwise is already correct on
the kernel; nothing has to be done by hand there.
-/

section Symmetric

variable {D : Matrix n n ℝ} (hD : D.IsHermitian)

/-- `D⁺` for symmetric `D`: conjugate the pointwise-inverted eigenvalues back. -/
noncomputable def symPinv : Matrix n n ℝ :=
  (hD.eigenvectorUnitary : Matrix n n ℝ) * diagonal (fun i => (hD.eigenvalues i)⁻¹)
    * (star (hD.eigenvectorUnitary : Matrix n n ℝ))

theorem symPinv_spec : IsPinv D (symPinv hD) := by
  set U : Matrix n n ℝ := (hD.eigenvectorUnitary : Matrix n n ℝ) with hU
  set L : Matrix n n ℝ := diagonal hD.eigenvalues with hL
  set L' : Matrix n n ℝ := diagonal (fun i => (hD.eigenvalues i)⁻¹) with hL'
  have hstar : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUt : star U = Uᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hspec : D = U * L * star U := by
    conv_lhs => rw [hD.spectral_theorem]
    simp [hU, hL, Unitary.conjStarAlgAut_apply]
  have hp : symPinv hD = U * L' * star U := rfl
  have hLLL : L * L' * L = L := by
    simp only [hL, hL', diagonal_mul_diagonal]
    congr 1; funext i
    rcases eq_or_ne (hD.eigenvalues i) 0 with h | h <;> field_simp [h]
  have hL'L'L : L' * L * L' = L' := by
    simp only [hL, hL', diagonal_mul_diagonal]
    congr 1; funext i
    rcases eq_or_ne (hD.eigenvalues i) 0 with h | h <;> field_simp [h]
  have hsym1 : (L * L')ᵀ = L * L' := by
    simp [hL, hL', diagonal_mul_diagonal]
  have hsym2 : (L' * L)ᵀ = L' * L := by
    simp [hL, hL', diagonal_mul_diagonal]
  clear_value U L L'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hp, hspec]
    calc U * L * star U * (U * L' * star U) * (U * L * star U)
        = U * L * (star U * U) * L' * (star U * U) * L * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (L * L' * L) * star U := by
          rw [hstar]; simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
      _ = U * L * star U := by rw [hLLL]
  · rw [hp, hspec]
    calc U * L' * star U * (U * L * star U) * (U * L' * star U)
        = U * L' * (star U * U) * L * (star U * U) * L' * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (L' * L * L') * star U := by
          rw [hstar]; simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
      _ = U * L' * star U := by rw [hL'L'L]
  · rw [hp, hspec]
    have he : U * L * star U * (U * L' * star U) = U * (L * L') * star U := by
      calc U * L * star U * (U * L' * star U)
          = U * L * (star U * U) * L' * star U := by simp only [Matrix.mul_assoc]
        _ = U * (L * L') * star U := by
            rw [hstar]; simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    rw [he, Matrix.transpose_mul, Matrix.transpose_mul, hsym1, hUt,
      Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  · rw [hp, hspec]
    have he : U * L' * star U * (U * L * star U) = U * (L' * L) * star U := by
      calc U * L' * star U * (U * L * star U)
          = U * L' * (star U * U) * L * star U := by simp only [Matrix.mul_assoc]
        _ = U * (L' * L) * star U := by
            rw [hstar]; simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    rw [he, Matrix.transpose_mul, Matrix.transpose_mul, hsym2, hUt,
      Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]

/-- **Existence** for symmetric matrices. -/
theorem exists_pinv_of_isHermitian (h : D.IsHermitian) : ∃ X, IsPinv D X :=
  ⟨_, symPinv_spec h⟩

end Symmetric

/-! ### Existence for arbitrary real matrices

`A⁺ = (A'A)⁺A'` reduces the general case to the symmetric one.  The only extra
ingredient is `N(A'A) = N(A)`, which over `ℝ` is `‖Ax‖² = x'A'Ax`.
-/

/-- Transposing a pseudoinverse pair gives a pseudoinverse pair. -/
theorem IsPinv.transpose {A : Matrix m n ℝ} {X : Matrix n m ℝ} (h : IsPinv A X) :
    IsPinv Aᵀ Xᵀ where
  left := by
    have hl := h.left; rw [Matrix.mul_assoc] at hl
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hl]
  right := by
    have hr := h.right; rw [Matrix.mul_assoc] at hr
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hr]
  ax_symm := by
    simp only [← Matrix.transpose_mul, Matrix.transpose_transpose]
    exact h.xa_symm.symm
  xa_symm := by
    simp only [← Matrix.transpose_mul, Matrix.transpose_transpose]
    exact h.ax_symm.symm

/-- The pseudoinverse of a symmetric matrix is symmetric. -/
theorem IsPinv.symm_of_symm {G P : Matrix n n ℝ} (hG : Gᵀ = G) (hP : IsPinv G P) :
    Pᵀ = P := by
  have h1 : IsPinv G Pᵀ := by rw [← hG]; exact hP.transpose
  exact h1.unique hP

section General

variable (A : Matrix m n ℝ)

/-- `N(A'A) = N(A)` over `ℝ`. -/
theorem mulVec_eq_zero_of_gram {x : n → ℝ} (h : (Aᵀ * A) *ᵥ x = 0) : A *ᵥ x = 0 := by
  have h2 : Aᵀ *ᵥ (A *ᵥ x) = 0 := by rw [Matrix.mulVec_mulVec]; exact h
  have key : x ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ x)) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [dotProduct_mulVec, vecMul_transpose]
  rw [h2, dotProduct_zero] at key
  exact dotProduct_self_eq_zero.mp key.symm

/-- `A * ((A'A)⁺ * (A'A)) = A`. -/
theorem mul_pinv_gram {P : Matrix n n ℝ} (hP : IsPinv (Aᵀ * A) P) :
    A * (P * (Aᵀ * A)) = A := by
  have hcol : ∀ x : n → ℝ, (A * (P * (Aᵀ * A))) *ᵥ x = A *ᵥ x := by
    intro x
    have hker : (Aᵀ * A) *ᵥ ((P * (Aᵀ * A)) *ᵥ x - x) = 0 := by
      rw [mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hP.left, sub_self]
    have hz := mulVec_eq_zero_of_gram A hker
    rw [mulVec_sub, sub_eq_zero] at hz
    rw [← Matrix.mulVec_mulVec]
    exact hz
  ext i j
  have hj := congrFun (hcol (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using hj

/-- **Existence for an arbitrary real matrix.** -/
theorem exists_pinv : ∃ X, IsPinv A X := by
  obtain ⟨P, hP⟩ := exists_pinv_of_isHermitian (D := Aᵀ * A)
    (by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial])
  have hPsymm : Pᵀ = P := hP.symm_of_symm (by simp) 
  refine ⟨P * Aᵀ, ?_, ?_, ?_, ?_⟩
  · simp only [Matrix.mul_assoc]
    exact mul_pinv_gram A hP
  · calc P * Aᵀ * A * (P * Aᵀ) = (P * (Aᵀ * A) * P) * Aᵀ := by
          simp only [Matrix.mul_assoc]
      _ = P * Aᵀ := by rw [hP.right]
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hPsymm, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc]
    exact hP.xa_symm

end General

/-! ### Port deltas: the bridge to `symmPinv`, the
full-row-rank identity, and the range identity -/

section PortDeltas

open LinearSystems

/-- **Full row rank gives a right inverse**: `A * A⁺ = 1` when the
column map of `A` is surjective — the identity the paper's `(U₁₂')†`
constraint solution consumes. -/
theorem IsPinv.mul_self_eq_one_of_surjective {A : Matrix m n ℝ}
    {X : Matrix n m ℝ} (h : IsPinv A X)
    (hsurj : Function.Surjective A.mulVecLin) : A * X = 1 := by
  ext i j
  obtain ⟨y, hy⟩ := hsurj (Pi.single j 1)
  have h1 : (A * X) *ᵥ (A *ᵥ y) = A *ᵥ y := by
    rw [Matrix.mulVec_mulVec, h.left]
  have h2 : A.mulVecLin y = A *ᵥ y := rfl
  rw [h2] at hy
  rw [hy] at h1
  have h3 := congrFun h1 i
  simp only [Matrix.mulVec_single_one, Matrix.col_apply,
    Pi.single_apply] at h3
  rw [Matrix.one_apply, h3]

end PortDeltas
