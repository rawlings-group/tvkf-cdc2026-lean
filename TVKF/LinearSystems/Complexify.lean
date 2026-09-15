import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Matrix.Normed
/-!
# Complexification of real matrices and vectors

The estimator formalized by the `Estimation` track lives over `ℝ`, while the
eigenvalue arguments (Hautus tests, Schur stability, spectral growth bounds)
live over `ℂ`, following `LinearSystems.Hautus`. This file provides the
entrywise complexification maps

* `LinearSystems.complexify A = A.map Complex.ofReal` for matrices, and
* `LinearSystems.complexifyVec v = fun i => (v i : ℂ)` for vectors,

together with the compatibility lemmas the `ℝ`/`ℂ` boundary needs:
multiplicativity, powers, `mulVec`, injectivity, and preservation of the
`L∞` operator norm (`Matrix.Norms.Operator`) and of the sup norm on vectors.
-/

namespace LinearSystems

open Matrix

set_option linter.unusedDecidableInType false

variable {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι]

/-- Entrywise complexification of a real matrix. -/
def complexify (A : Matrix ι κ ℝ) : Matrix ι κ ℂ :=
  A.map Complex.ofReal

/-- Entrywise complexification of a real vector. -/
def complexifyVec (v : ι → ℝ) : ι → ℂ :=
  fun i => v i

omit [Fintype ι] [Fintype κ] in
@[simp]
lemma complexify_apply (A : Matrix ι κ ℝ) (i : ι) (j : κ) :
    complexify A i j = (A i j : ℂ) :=
  rfl

omit [Fintype ι] in
@[simp]
lemma complexifyVec_apply (v : ι → ℝ) (i : ι) :
    complexifyVec v i = (v i : ℂ) :=
  rfl

omit [Fintype ι] [Fintype κ] in
@[simp]
lemma complexify_zero : complexify (0 : Matrix ι κ ℝ) = 0 := by
  ext i j
  simp

omit [Fintype ι] in
@[simp]
lemma complexify_one : complexify (1 : Matrix ι ι ℝ) = 1 :=
  Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one

omit [Fintype ι] in
@[simp]
lemma complexifyVec_zero : complexifyVec (0 : ι → ℝ) = 0 := by
  funext i
  simp

omit [Fintype ι] [Fintype κ] in
lemma complexify_injective :
    Function.Injective (complexify : Matrix ι κ ℝ → _) := by
  intro A B h
  ext i j
  exact Complex.ofReal_injective (congrFun (congrFun h i) j)

omit [Fintype ι] in
lemma complexifyVec_injective :
    Function.Injective (complexifyVec : (ι → ℝ) → _) := by
  intro v w h
  funext i
  exact Complex.ofReal_injective (congrFun h i)

omit [Fintype ι] in
@[simp]
lemma complexifyVec_eq_zero_iff {v : ι → ℝ} :
    complexifyVec v = 0 ↔ v = 0 :=
  ⟨fun h => complexifyVec_injective (h.trans complexifyVec_zero.symm), fun h => by
    rw [h, complexifyVec_zero]⟩

omit [Fintype ι] [Fintype κ] in
@[simp]
lemma complexify_add (A B : Matrix ι κ ℝ) :
    complexify (A + B) = complexify A + complexify B := by
  ext i j
  simp

omit [Fintype ι] [Fintype σ] in
lemma complexify_mul (A : Matrix ι κ ℝ) (B : Matrix κ σ ℝ) :
    complexify (A * B) = complexify A * complexify B :=
  Matrix.map_mul (f := Complex.ofRealHom)

lemma complexify_pow (A : Matrix ι ι ℝ) (k : ℕ) :
    complexify (A ^ k) = complexify A ^ k := by
  simpa [complexify, RingHom.mapMatrix_apply] using
    map_pow Complex.ofRealHom.mapMatrix A k

omit [Fintype ι] [Fintype κ] in
lemma complexify_transpose (A : Matrix ι κ ℝ) :
    complexify Aᵀ = (complexify A)ᵀ :=
  rfl

omit [Fintype ι] [Fintype κ] in
@[simp]
lemma complexify_neg (A : Matrix ι κ ℝ) : complexify (-A) = -complexify A := by
  ext i j
  simp

omit [Fintype ι] [Fintype κ] in
@[simp]
lemma complexify_sub (A B : Matrix ι κ ℝ) :
    complexify (A - B) = complexify A - complexify B := by
  ext i j
  simp

omit [Fintype ι] in
/-- Real part of a complexified action on a complex vector. -/
lemma complexify_mulVec_re (A : Matrix ι κ ℝ) (w : κ → ℂ) (i : ι) :
    ((complexify A *ᵥ w) i).re = (A *ᵥ fun j => (w j).re) i := by
  simp only [Matrix.mulVec, dotProduct, complexify_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => Complex.re_ofReal_mul _ _

omit [Fintype ι] in
/-- Imaginary part of a complexified action on a complex vector. -/
lemma complexify_mulVec_im (A : Matrix ι κ ℝ) (w : κ → ℂ) (i : ι) :
    ((complexify A *ᵥ w) i).im = (A *ᵥ fun j => (w j).im) i := by
  simp only [Matrix.mulVec, dotProduct, complexify_apply, Complex.im_sum]
  exact Finset.sum_congr rfl fun j _ => Complex.im_ofReal_mul _ _

omit [Fintype ι] in
/-- A complexified action vanishes when it kills both real and imaginary parts. -/
lemma complexify_mulVec_eq_zero (M : Matrix ι κ ℝ) (w : κ → ℂ)
    (hre : M *ᵥ (fun j => (w j).re) = 0)
    (him : M *ᵥ (fun j => (w j).im) = 0) :
    complexify M *ᵥ w = 0 := by
  funext i
  refine Complex.ext ?_ ?_
  · rw [complexify_mulVec_re M w i, hre]
    rfl
  · rw [complexify_mulVec_im M w i, him]
    rfl

omit [Fintype ι] in
lemma complexify_mulVec (A : Matrix ι κ ℝ) (v : κ → ℝ) :
    complexify A *ᵥ complexifyVec v = complexifyVec (A *ᵥ v) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, complexify_apply, complexifyVec_apply]
  push_cast
  rfl

section Norms

open scoped Matrix.Norms.Operator

/-- Complexification preserves the `L∞` operator norm (`nnnorm` version). -/
lemma linfty_opNNNorm_complexify (A : Matrix ι κ ℝ) :
    ‖complexify A‖₊ = ‖A‖₊ := by
  simp only [Matrix.linfty_opNNNorm_def, complexify_apply, Complex.nnnorm_real]

/-- Complexification preserves the `L∞` operator norm. -/
lemma linfty_opNorm_complexify (A : Matrix ι κ ℝ) :
    ‖complexify A‖ = ‖A‖ :=
  congrArg NNReal.toReal (linfty_opNNNorm_complexify A)

/-- Complexification preserves the sup norm on vectors (`nnnorm` version). -/
lemma nnnorm_complexifyVec (v : ι → ℝ) : ‖complexifyVec v‖₊ = ‖v‖₊ := by
  simp only [Pi.nnnorm_def, complexifyVec_apply, Complex.nnnorm_real]

/-- Complexification preserves the sup norm on vectors. -/
lemma norm_complexifyVec (v : ι → ℝ) : ‖complexifyVec v‖ = ‖v‖ :=
  congrArg NNReal.toReal (nnnorm_complexifyVec v)

end Norms

end LinearSystems
