import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Real.StarOrdered
import Architect

/-!
# Real quadratic forms of matrices

The value functions of the estimation problems are quadratic forms `x ⬝ᵥ (M *ᵥ x)` of real
matrices over general finite index types (the estimation layer works over
`Fin n₁ ⊕ Fin n₂`). This file fixes the conventions and provides the
`fact:psd-bounds` glue:

* `LinearSystems.quadForm M x = x ⬝ᵥ (M *ᵥ x)`;
* expansion, nonnegativity/positivity from `PosSemidef`/`PosDef`;
* two-sided norm bounds in the sup norm:
  `PosDef.exists_le_quadForm` (`c‖x‖² ≤ x'Mx`) and
  `exists_quadForm_le` (`x'Mx ≤ c‖x‖²`), using the spectral theorem for the
  lower bound and the matrix operator norm for the upper bound.

Matrix norms, where they appear, are the `L∞` operator norm.
-/

namespace LinearSystems

open Matrix

variable {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ]

/-- The quadratic form of a real matrix: `quadForm M x = x ⬝ᵥ (M *ᵥ x)`. -/
def quadForm (M : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  x ⬝ᵥ (M *ᵥ x)

@[simp]
lemma quadForm_zero_matrix (x : ι → ℝ) : quadForm (0 : Matrix ι ι ℝ) x = 0 := by
  simp [quadForm]

@[simp]
lemma quadForm_zero (M : Matrix ι ι ℝ) : quadForm M 0 = 0 := by
  simp [quadForm]

lemma quadForm_add_matrix (M N : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm (M + N) x = quadForm M x + quadForm N x := by
  simp [quadForm, Matrix.add_mulVec, dotProduct_add]

lemma quadForm_smul_matrix (M : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    quadForm (c • M) x = c * quadForm M x := by
  simp only [quadForm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

lemma quadForm_smul (M : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    quadForm M (c • x) = c ^ 2 * quadForm M x := by
  simp only [quadForm, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul]
  ring

lemma quadForm_neg (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm M (-x) = quadForm M x := by
  simpa using quadForm_smul M (-1) x

/-- Expansion of the quadratic form of a sum (no symmetry required). -/
lemma quadForm_add (M : Matrix ι ι ℝ) (x y : ι → ℝ) :
    quadForm M (x + y)
      = quadForm M x + x ⬝ᵥ (M *ᵥ y) + y ⬝ᵥ (M *ᵥ x) + quadForm M y := by
  simp only [quadForm, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  ring

/-- `|v|₂² ≥ 0`. -/
lemma dot_self_nonneg (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- The Euclidean `‖u + v‖² ≤ 2‖u‖² + 2‖v‖²`. -/
lemma dot_add_le_two_mul (u v : ι → ℝ) :
    (u + v) ⬝ᵥ (u + v) ≤ 2 * (u ⬝ᵥ u) + 2 * (v ⬝ᵥ v) := by
  have hdiff_nonneg := dot_self_nonneg (u - v)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_comm v u] at hdiff_nonneg
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm v u]
  linarith

/-- Move a matrix across the dot product. -/
lemma mulVec_dotProduct_eq (A : Matrix ι κ ℝ) (x : κ → ℝ) (y : ι → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

/-- Move a matrix across the dot product, transposed version. -/
lemma dotProduct_mulVec_eq (A : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y := by
  rw [mulVec_dotProduct_eq, transpose_transpose]

/-- Quadratic form of an image vector: `(Ny)'M(Ny) = y'(NᵀMN)y`. -/
lemma quadForm_mulVec (M : Matrix ι ι ℝ) (N : Matrix ι κ ℝ) (y : κ → ℝ) :
    quadForm M (N *ᵥ y) = quadForm (Nᵀ * M * N) y := by
  rw [quadForm, quadForm, mulVec_dotProduct_eq, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]

/-- Bilinear form of two image vectors:
`(Ny)'M(N'z) = y'(NᵀMN')z`. -/
lemma mulVec_dotProduct_mulVec_mulVec {κ' : Type*} [Fintype κ']
    (M : Matrix ι ι ℝ) (N : Matrix ι κ ℝ) (N' : Matrix ι κ' ℝ)
    (y : κ → ℝ) (z : κ' → ℝ) :
    (N *ᵥ y) ⬝ᵥ (M *ᵥ (N' *ᵥ z)) = y ⬝ᵥ ((Nᵀ * M * N') *ᵥ z) := by
  rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- `Mᵀ = M` for a real symmetric matrix (transposed form of
`IsHermitian`). -/
lemma _root_.Matrix.IsHermitian.transpose_eq_self {ι' : Type*}
    {M : Matrix ι' ι' ℝ} (hM : M.IsHermitian) : Mᵀ = M := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hM

/-- Bilinear symmetry for a symmetric matrix. -/
lemma dotProduct_mulVec_comm {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (x y : ι → ℝ) : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec_eq, hM.transpose_eq_self, dotProduct_comm]

/-- Expansion of the quadratic form of a sum, symmetric version. -/
lemma quadForm_add_of_isHermitian {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (x y : ι → ℝ) :
    quadForm M (x + y) = quadForm M x + 2 * (x ⬝ᵥ (M *ᵥ y)) + quadForm M y := by
  rw [quadForm_add, dotProduct_mulVec_comm hM y x]
  ring

lemma _root_.Matrix.PosSemidef.quadForm_nonneg {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (x : ι → ℝ) : 0 ≤ quadForm M x := by
  simpa [quadForm] using hM.re_dotProduct_nonneg x

lemma _root_.Matrix.PosDef.quadForm_pos {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {x : ι → ℝ} (hx : x ≠ 0) : 0 < quadForm M x := by
  simpa [quadForm] using hM.re_dotProduct_pos hx

section NormBounds

open scoped Matrix.Norms.Operator

/-- `‖x‖² ≤ x ⬝ᵥ x` in the sup norm. -/
lemma sq_norm_le_dotProduct (x : ι → ℝ) : ‖x‖ ^ 2 ≤ x ⬝ᵥ x := by
  have hxx := dot_self_nonneg x
  have hnorm : ‖x‖ ≤ Real.sqrt (x ⬝ᵥ x) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    have hcoordinate_sq_le : x i ^ 2 ≤ x ⬝ᵥ x := by
      have hsingle_le := Finset.single_le_sum (f := fun j => x j * x j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
      simpa [dotProduct, sq] using hsingle_le
    calc ‖x i‖ = Real.sqrt (x i ^ 2) := by
          rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
    _ ≤ Real.sqrt (x ⬝ᵥ x) := Real.sqrt_le_sqrt hcoordinate_sq_le
  calc ‖x‖ ^ 2 ≤ Real.sqrt (x ⬝ᵥ x) ^ 2 := by
        have hnorm_nonneg : (0 : ℝ) ≤ ‖x‖ := norm_nonneg x
        gcongr
  _ = x ⬝ᵥ x := Real.sq_sqrt hxx

/-- `x ⬝ᵥ x ≤ card ι * ‖x‖²` in the sup norm. -/
lemma dotProduct_le_card_mul_sq_norm (x : ι → ℝ) :
    x ⬝ᵥ x ≤ (Fintype.card ι : ℝ) * ‖x‖ ^ 2 := by
  calc x ⬝ᵥ x = ∑ i, x i * x i := rfl
  _ ≤ ∑ _i : ι, ‖x‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hcoordinate_norm_le : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
      calc x i * x i = ‖x i‖ ^ 2 := by
            rw [Real.norm_eq_abs, sq_abs, sq]
      _ ≤ ‖x‖ ^ 2 := by
            have hcoordinate_nonneg : (0 : ℝ) ≤ ‖x i‖ := norm_nonneg _
            gcongr
  _ = (Fintype.card ι : ℝ) * ‖x‖ ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Pointwise upper bound: `x'Mx ≤ card · ‖M‖ · ‖x‖²` via coordinate-wise
Cauchy–Schwarz on the dot product. -/
lemma quadForm_le_card_norm (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm M x ≤ (Fintype.card ι : ℝ) * ‖M‖ * ‖x‖ ^ 2 := by
  calc quadForm M x ≤ |x ⬝ᵥ (M *ᵥ x)| := le_abs_self _
  -- triangle inequality on the dot-product sum
  _ ≤ ∑ i, |x i| * |(M *ᵥ x) i| := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      refine Finset.sum_le_sum fun i _ => le_of_eq ?_
      rw [abs_mul]
  -- bound each coordinate by the sup norm and the operator norm
  _ ≤ ∑ _i : ι, ‖x‖ * (‖M‖ * ‖x‖) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hcoord_le : |x i| ≤ ‖x‖ := by
        rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x i
      have hMx_coord_le : |(M *ᵥ x) i| ≤ ‖M‖ * ‖x‖ := by
        rw [← Real.norm_eq_abs]
        exact le_trans (norm_le_pi_norm _ i) (Matrix.linfty_opNorm_mulVec _ _)
      exact mul_le_mul hcoord_le hMx_coord_le (abs_nonneg _) (norm_nonneg _)
  _ = (Fintype.card ι : ℝ) * ‖M‖ * ‖x‖ ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Any quadratic form is bounded above by a multiple of `‖x‖²`. -/
lemma exists_quadForm_le (M : Matrix ι ι ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ι → ℝ, quadForm M x ≤ c * ‖x‖ ^ 2 :=
  ⟨(Fintype.card ι : ℝ) * ‖M‖ + 1, by positivity, fun x =>
    calc quadForm M x
        ≤ (Fintype.card ι : ℝ) * ‖M‖ * ‖x‖ ^ 2 := quadForm_le_card_norm M x
      _ ≤ ((Fintype.card ι : ℝ) * ‖M‖ + 1) * ‖x‖ ^ 2 := by
          nlinarith [sq_nonneg ‖x‖]⟩

/-- A positive definite quadratic form dominates a multiple of `‖x‖²`
(the `λ_min` bound of `fact:psd-bounds`, in the sup norm). -/
lemma _root_.Matrix.PosDef.exists_le_quadForm {M : Matrix ι ι ℝ}
    (hM : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ι → ℝ, c * ‖x‖ ^ 2 ≤ quadForm M x := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun x => by
      simp [quadForm, Subsingleton.elim x 0]⟩
  · -- `x'Mx = ∑ λᵢ cᵢ²` with `c = Uᵀx`; bound below by `λ_min · x⬝ᵥx`.
    set lmin : ℝ := Finset.univ.inf' Finset.univ_nonempty hM.1.eigenvalues
      with hlmin
    have hlmin_pos : 0 < lmin := by
      rw [hlmin, Finset.lt_inf'_iff]
      exact fun i _ => hM.eigenvalues_pos i
    refine ⟨lmin, hlmin_pos, fun x => ?_⟩
    set U : Matrix ι ι ℝ := (hM.1.eigenvectorUnitary : Matrix ι ι ℝ) with hU
    set c : ι → ℝ := star U *ᵥ x with hc
    have hstar : star U = Uᵀ := by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    have hUU : U * star U = 1 := by
      rw [hU]
      exact Unitary.coe_mul_star_self _
    have hUdecomp : M = U * diagonal hM.1.eigenvalues * star U := by
      have hspec := hM.1.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hspec
      simpa [hU] using hspec
    have heigenvalue_bound : lmin * (x ⬝ᵥ x) ≤ quadForm M x := by
      have hMx : quadForm M x = ∑ i, hM.1.eigenvalues i * c i ^ 2 := by
        have hdecomposed_quadForm : quadForm M x
            = quadForm (U * diagonal hM.1.eigenvalues * star U) x := by
          conv_lhs => rw [hUdecomp]
        rw [hdecomposed_quadForm, quadForm, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec,
          dotProduct_mulVec_eq, ← hstar, ← hc]
        simp only [dotProduct, mulVec_diagonal, sq]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hcc : x ⬝ᵥ x = ∑ i, c i ^ 2 := by
        have hdot_as_sum : ∑ i, c i ^ 2 = c ⬝ᵥ c := by
          simp only [dotProduct, sq]
        rw [hdot_as_sum, hc, mulVec_dotProduct_eq, hstar, transpose_transpose,
          Matrix.mulVec_mulVec, ← hstar, hUU, Matrix.one_mulVec]
      rw [hMx, hcc, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hlmin_le : lmin ≤ hM.1.eigenvalues i :=
        Finset.inf'_le _ (Finset.mem_univ i)
      have hsq_nonneg : (0 : ℝ) ≤ c i ^ 2 := sq_nonneg _
      exact mul_le_mul_of_nonneg_right hlmin_le hsq_nonneg
    calc lmin * ‖x‖ ^ 2 ≤ lmin * (x ⬝ᵥ x) :=
          mul_le_mul_of_nonneg_left (sq_norm_le_dotProduct x) hlmin_pos.le
    _ ≤ quadForm M x := heigenvalue_bound

end NormBounds

section QuadSolve

set_option linter.unusedDecidableInType false

variable [DecidableEq ι]

/-- A positive semidefinite quadratic form vanishes only along the kernel:
`x'Mx = 0` forces `Mx = 0`. -/
lemma _root_.Matrix.PosSemidef.mulVec_eq_zero_of_quadForm_eq_zero
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {x : ι → ℝ}
    (hx : quadForm M x = 0) : M *ᵥ x = 0 := by
  funext j
  -- For every `y`, expanding `0 ≤ quadForm M (x + t • y)` in `t` forces the
  -- cross term to vanish; take `y = eⱼ`.
  have hall_dot_zero : ∀ y : ι → ℝ, y ⬝ᵥ (M *ᵥ x) = 0 := by
    intro y
    by_contra hne
    set b : ℝ := y ⬝ᵥ (M *ᵥ x) with hb
    set q : ℝ := quadForm M y with hq
    have hexp : ∀ t : ℝ, 0 ≤ t ^ 2 * q + 2 * t * b := by
      intro t
      have hsum_nonneg := hM.quadForm_nonneg (x + t • y)
      rw [quadForm_add, hx] at hsum_nonneg
      have hcross_left : x ⬝ᵥ (M *ᵥ (t • y)) = t * (x ⬝ᵥ (M *ᵥ y)) := by
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      have hcross_right : (t • y) ⬝ᵥ (M *ᵥ x) = t * b := by
        rw [smul_dotProduct, smul_eq_mul, hb]
      have hscaled_quadForm : quadForm M (t • y) = t ^ 2 * q := by
        rw [quadForm_smul, hq]
      rw [hcross_left, hcross_right, hscaled_quadForm] at hsum_nonneg
      -- symmetric cross term: x'My = y'Mx = b
      have hcross_symm : x ⬝ᵥ (M *ᵥ y) = b := by
        rw [dotProduct_mulVec_comm hM.1, hb]
      rw [hcross_symm] at hsum_nonneg
      linarith
    -- a quadratic `q t² + 2bt` with `b ≠ 0` takes negative values
    have hqnn : 0 ≤ q := hM.quadForm_nonneg y
    have hb2 : 0 < b ^ 2 :=
      lt_of_le_of_ne (sq_nonneg b) (Ne.symm (pow_ne_zero 2 hne))
    rcases eq_or_ne q 0 with hq0 | hq0
    · have hnegative_at_neg_b := hexp (-b)
      rw [hq0] at hnegative_at_neg_b
      nlinarith
    · have hqpos : 0 < q := lt_of_le_of_ne hqnn (Ne.symm hq0)
      have hnegative_at_vertex := hexp (-(b / q))
      have hvertex_value :
          (-(b / q)) ^ 2 * q + 2 * (-(b / q)) * b = -(b ^ 2 / q) := by
        field_simp
        ring
      rw [hvertex_value] at hnegative_at_vertex
      have hquotient_pos : 0 < b ^ 2 / q := div_pos hb2 hqpos
      linarith
  have hcoordinate_zero := hall_dot_zero (Pi.single j 1)
  rw [dotProduct_comm] at hcoordinate_zero
  simpa [dotProduct, Pi.single_apply] using hcoordinate_zero

end QuadSolve

/-! ### `eq:quadmin`: minimum of a strictly convex quadratic -/

section Quadmin

variable [DecidableEq ι]

/-- The completion-of-squares expansion behind `eq:quadmin`: for `H ≻ 0`
the quadratic `V(x) = ½x'Hx + d'x + f` satisfies
`V(x) = V(x⁰) + ½‖x − x⁰‖²_H` at `x⁰ = −H⁻¹d`. -/
@[blueprint "eq:quadmin:expand"
  (title := "Expansion about the minimizer")
  (latexEnv := "fact")
  (statement := /-- Let $V(x) = \tfrac12 x'Hx + x'd + f$ with $H > 0$ and $x^0 = -H^{-1}d$. Then
    $V(x) = V(x^0) + \tfrac12 \norm{x - x^0}_H^2$ for all $x$. -/)]
theorem quadmin_expand {H : Matrix ι ι ℝ} (hH : H.PosDef) (d : ι → ℝ)
    (f : ℝ) (x : ι → ℝ) :
    quadForm H x / 2 + d ⬝ᵥ x + f
      = (quadForm H (-(H⁻¹ *ᵥ d)) / 2 + d ⬝ᵥ -(H⁻¹ *ᵥ d) + f)
        + quadForm H (x - -(H⁻¹ *ᵥ d)) / 2 := by
  set x0 : ι → ℝ := -(H⁻¹ *ᵥ d) with hx0def
  have hdet : IsUnit H.det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
  have hHx0 : H *ᵥ x0 = -d := by
    rw [hx0def, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hexpansion := quadForm_add_of_isHermitian hH.1 (x - x0) x0
  have hxsplit : (x - x0) + x0 = x := by module
  rw [hxsplit] at hexpansion
  have hcross : (x - x0) ⬝ᵥ (H *ᵥ x0) = d ⬝ᵥ x0 - d ⬝ᵥ x := by
    rw [hHx0, dotProduct_neg, sub_dotProduct, dotProduct_comm x d,
      dotProduct_comm x0 d]
    ring
  have hq0 : quadForm H x0 = -(d ⬝ᵥ x0) := by
    rw [quadForm, hHx0, dotProduct_neg, dotProduct_comm]
  rw [hcross] at hexpansion
  linarith

/-- **`eq:quadmin`**: for `H ≻ 0` the quadratic `V(x) = ½x'Hx + d'x + f`
attains its minimum at the unique point `x⁰ = −H⁻¹d`. -/
@[blueprint "eq:quadmin"
  (title := "Minimum of a strictly convex quadratic")
  (latexEnv := "fact")
  (statement := /-- Let $V(x) = \tfrac12 x'Hx + x'd + f$ with $H > 0$. Then $\min_x V(x)$ has the
    unique solution $x^0 = -H^{-1}d$. -/)]
theorem quadmin {H : Matrix ι ι ℝ} (hH : H.PosDef) (d : ι → ℝ) (f : ℝ)
    (x : ι → ℝ) :
    (quadForm H (-(H⁻¹ *ᵥ d)) / 2 + d ⬝ᵥ -(H⁻¹ *ᵥ d) + f
        ≤ quadForm H x / 2 + d ⬝ᵥ x + f)
      ∧ (quadForm H x / 2 + d ⬝ᵥ x + f
            = quadForm H (-(H⁻¹ *ᵥ d)) / 2 + d ⬝ᵥ -(H⁻¹ *ᵥ d) + f
          ↔ x = -(H⁻¹ *ᵥ d)) := by
  have hcompletion := quadmin_expand hH d f x
  have hremainder_nonneg : 0 ≤ quadForm H (x - -(H⁻¹ *ᵥ d)) :=
    hH.posSemidef.quadForm_nonneg _
  refine ⟨by linarith, ?_, ?_⟩
  · intro heq
    have hremainder_zero : quadForm H (x - -(H⁻¹ *ᵥ d)) = 0 := by linarith
    by_contra hne
    have hx : x - -(H⁻¹ *ᵥ d) ≠ 0 := sub_ne_zero.mpr hne
    exact absurd hremainder_zero (ne_of_gt (hH.quadForm_pos hx))
  · intro hxmin
    rw [hxmin]

end Quadmin

end LinearSystems
