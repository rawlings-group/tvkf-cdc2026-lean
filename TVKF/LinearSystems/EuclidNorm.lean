import TVKF.LinearSystems.EigenBounds
/-!
# The Euclidean norm `‖·‖₂` and the spectral norm

Every display of the paper measures a real vector in the Euclidean norm
`‖x‖ = √(x'x)` and a matrix in the induced operator norm `‖M‖ =
sup_{x≠0} ‖Mx‖/‖x‖ = √λ̄(MM')`. Mathlib's `‖·‖` on `ι → ℝ` is the sup
norm, so the two are written out here: `norm₂ x = √(x ⬝ᵥ x)` and
`opNorm₂ M = √(eigMax (M * Mᵀ))`, with the facts the paper uses
about them — `‖Mx‖₂ ≤ ‖M‖₂‖x‖₂`, `‖M‖₂² ≤ Σ_j ‖Mе_j‖₂²` (the column
trick), the triangle inequality, and the comparison with the sup norm
(`‖x‖∞ ≤ ‖x‖₂ ≤ √|ι|·‖x‖∞`).
-/

namespace LinearSystems

open Matrix Filter Topology

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### The Euclidean norm -/

/-- The Euclidean norm `‖x‖₂ = √(x ⬝ᵥ x)` of a real vector — the norm of
every display in the paper. -/
noncomputable def norm₂ (x : ι → ℝ) : ℝ := Real.sqrt (x ⬝ᵥ x)

lemma norm₂_nonneg (x : ι → ℝ) : 0 ≤ norm₂ x := Real.sqrt_nonneg _

lemma norm₂_sq (x : ι → ℝ) : norm₂ x ^ 2 = x ⬝ᵥ x :=
  Real.sq_sqrt (dot_self_nonneg x)

lemma norm₂_mul_self (x : ι → ℝ) : norm₂ x * norm₂ x = x ⬝ᵥ x :=
  Real.mul_self_sqrt (dot_self_nonneg x)

@[simp] lemma norm₂_zero : norm₂ (0 : ι → ℝ) = 0 := by
  simp [norm₂]

lemma norm₂_eq_zero_iff {x : ι → ℝ} : norm₂ x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hdot_nonpos : x ⬝ᵥ x ≤ 0 := Real.sqrt_eq_zero'.mp h
    exact dotProduct_self_eq_zero.mp (le_antisymm hdot_nonpos (dot_self_nonneg x))
  · rintro rfl
    exact norm₂_zero

lemma norm₂_pos_iff {x : ι → ℝ} : 0 < norm₂ x ↔ x ≠ 0 := by
  constructor
  · intro h hx
    rw [hx, norm₂_zero] at h
    exact lt_irrefl _ h
  · intro hx
    exact lt_of_le_of_ne (norm₂_nonneg x) fun h => hx (norm₂_eq_zero_iff.mp h.symm)

lemma norm₂_smul (c : ℝ) (x : ι → ℝ) : norm₂ (c • x) = |c| * norm₂ x := by
  unfold norm₂
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self_eq_abs]

/-- Cauchy–Schwarz: `|x'y| ≤ ‖x‖₂‖y‖₂`. -/
lemma abs_dotProduct_le_norm₂_mul_norm₂ (x y : ι → ℝ) :
    |x ⬝ᵥ y| ≤ norm₂ x * norm₂ y := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have hsq_le : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    simpa [dotProduct, sq] using hCS
  calc |x ⬝ᵥ y| = Real.sqrt ((x ⬝ᵥ y) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((x ⬝ᵥ x) * (y ⬝ᵥ y)) := Real.sqrt_le_sqrt hsq_le
    _ = norm₂ x * norm₂ y := by
        rw [Real.sqrt_mul (dot_self_nonneg x)]
        rfl

lemma dotProduct_le_norm₂_mul_norm₂ (x y : ι → ℝ) :
    x ⬝ᵥ y ≤ norm₂ x * norm₂ y :=
  (le_abs_self _).trans (abs_dotProduct_le_norm₂_mul_norm₂ x y)

/-- `‖x‖₂ = ‖y‖₂` when `x'x = y'y`. -/
lemma norm₂_eq_of_dot_eq {x : ι → ℝ} {y : κ → ℝ} (h : x ⬝ᵥ x = y ⬝ᵥ y) :
    norm₂ x = norm₂ y := by
  unfold norm₂
  rw [h]

/-! ### Comparison with the sup norm -/

/-- `‖x‖∞ ≤ ‖x‖₂`. -/
lemma norm_le_enorm (x : ι → ℝ) : ‖x‖ ≤ norm₂ x := by
  calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ ≤ Real.sqrt (x ⬝ᵥ x) := Real.sqrt_le_sqrt (sq_norm_le_dotProduct x)

/-- `‖x‖₂ ≤ √|ι|·‖x‖∞`. -/
lemma norm₂_le_sqrt_card_mul_norm (x : ι → ℝ) :
    norm₂ x ≤ Real.sqrt (Fintype.card ι : ℝ) * ‖x‖ := by
  unfold norm₂
  calc Real.sqrt (x ⬝ᵥ x)
      ≤ Real.sqrt ((Fintype.card ι : ℝ) * ‖x‖ ^ 2) :=
        Real.sqrt_le_sqrt (dotProduct_le_card_mul_sq_norm x)
    _ = Real.sqrt (Fintype.card ι : ℝ) * ‖x‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- `|x'y| ≤ |ι| ‖x‖∞ ‖y‖∞`. -/
lemma abs_dotProduct_le (x y : ι → ℝ) :
    |x ⬝ᵥ y| ≤ (Fintype.card ι : ℝ) * ‖x‖ * ‖y‖ := by
  calc |x ⬝ᵥ y| ≤ ∑ i, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, ‖x‖ * ‖y‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i)
          (abs_nonneg _) (norm_nonneg _)
    _ = (Fintype.card ι : ℝ) * ‖x‖ * ‖y‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

lemma continuous_norm₂ : Continuous (norm₂ : (ι → ℝ) → ℝ) :=
  Real.continuous_sqrt.comp (continuous_id.dotProduct continuous_id)

/-- Convergence to zero is the same in either norm. -/
lemma tendsto_norm₂_zero_iff {α : Type*} {f : α → ι → ℝ} {l : Filter α} :
    Tendsto (fun a => norm₂ (f a)) l (𝓝 0) ↔ Tendsto f l (𝓝 0) := by
  constructor
  · intro h
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun a => norm_nonneg _) (fun a => norm_le_enorm _) h
  · intro h
    have hnorm_tend := (tendsto_zero_iff_norm_tendsto_zero.mp h).const_mul
      (Real.sqrt (Fintype.card ι : ℝ))
    rw [mul_zero] at hnorm_tend
    exact squeeze_zero (fun a => norm₂_nonneg _)
      (fun a => norm₂_le_sqrt_card_mul_norm _) hnorm_tend

/-! ### The spectral norm -/

omit [Fintype ι] in
private lemma isHermitian_mul_transpose_self (M : Matrix ι κ ℝ) : (M * Mᵀ).IsHermitian := by
  have hconj := isHermitian_mul_conjTranspose_self M
  rwa [conjTranspose_eq_transpose_of_trivial] at hconj

private lemma posSemidef_mul_transpose_self (M : Matrix ι κ ℝ) : (M * Mᵀ).PosSemidef := by
  have hconj := posSemidef_self_mul_conjTranspose M
  rwa [conjTranspose_eq_transpose_of_trivial] at hconj

variable [DecidableEq ι]

/-- The spectral norm `‖M‖₂ = √λ̄(MM')` — the Euclidean operator norm, the
paper's `‖M‖`. -/
noncomputable def opNorm₂ (M : Matrix ι κ ℝ) : ℝ :=
  Real.sqrt (eigMax (isHermitian_mul_transpose_self M))

lemma opNorm₂_nonneg (M : Matrix ι κ ℝ) : 0 ≤ opNorm₂ M :=
  Real.sqrt_nonneg _

private lemma opNorm₂_sq (M : Matrix ι κ ℝ) :
    opNorm₂ M ^ 2 = eigMax (isHermitian_mul_transpose_self M) :=
  Real.sq_sqrt (eigMax_nonneg' (posSemidef_mul_transpose_self M))

/-- `‖M'y‖₂ ≤ ‖M‖₂‖y‖₂` (the transpose side, from `eq:quadbound` on `MM'`). -/
private lemma norm₂_transpose_mulVec_le (M : Matrix ι κ ℝ) (y : ι → ℝ) :
    norm₂ (Mᵀ *ᵥ y) ≤ opNorm₂ M * norm₂ y := by
  have hdot_eq_quad : (Mᵀ *ᵥ y) ⬝ᵥ (Mᵀ *ᵥ y) = quadForm (M * Mᵀ) y := by
    rw [quadForm, ← Matrix.mulVec_mulVec, dotProduct_mulVec_eq, Matrix.transpose_transpose,
      dotProduct_comm]
  have hquad_le := quadForm_le_eigMax_dotProduct (isHermitian_mul_transpose_self M) y
  refine Real.sqrt_le_iff.mpr
    ⟨mul_nonneg (opNorm₂_nonneg M) (norm₂_nonneg y), ?_⟩
  rw [hdot_eq_quad, mul_pow, opNorm₂_sq, norm₂_sq]
  exact hquad_le

/-- **`‖Mx‖₂ ≤ ‖M‖₂‖x‖₂`**. -/
theorem norm₂_mulVec_le (M : Matrix ι κ ℝ) (x : κ → ℝ) :
    norm₂ (M *ᵥ x) ≤ opNorm₂ M * norm₂ x := by
  -- write ‖Mx‖₂² = x'M'Mx ≤ ‖x‖₂·‖M'(Mx)‖₂ ≤ ‖x‖₂·‖M‖₂·‖Mx‖₂ and cancel
  set y := M *ᵥ x with hy
  have hdot_factor : y ⬝ᵥ y = x ⬝ᵥ (Mᵀ *ᵥ y) := by
    conv_lhs => rw [hy]
    rw [mulVec_dotProduct_eq]
  have hCS := dotProduct_le_norm₂_mul_norm₂ x (Mᵀ *ᵥ y)
  have htransp := norm₂_transpose_mulVec_le M y
  have hsq_le : norm₂ y * norm₂ y ≤ norm₂ x * (opNorm₂ M * norm₂ y) := by
    rw [norm₂_mul_self, hdot_factor]
    exact hCS.trans (mul_le_mul_of_nonneg_left htransp (norm₂_nonneg x))
  rcases eq_or_lt_of_le (norm₂_nonneg y) with hy0 | hy_pos
  · rw [← hy0]
    exact mul_nonneg (opNorm₂_nonneg M) (norm₂_nonneg x)
  · have hcancel : norm₂ y * norm₂ y ≤ (opNorm₂ M * norm₂ x) * norm₂ y := by
      linarith [hsq_le]
    exact le_of_mul_le_mul_right hcancel hy_pos

/-- The dot-product form: `(Mx)'(Mx) ≤ ‖M‖₂²·x'x`. -/
lemma dotProduct_mulVec_self_le (M : Matrix ι κ ℝ) (x : κ → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ opNorm₂ M ^ 2 * (x ⬝ᵥ x) := by
  have hle := norm₂_mulVec_le M x
  have hMx_nonneg := norm₂_nonneg (M *ᵥ x)
  rw [← norm₂_sq, ← norm₂_sq, ← mul_pow]
  exact pow_le_pow_left₀ hMx_nonneg hle 2

/-- A nonzero matrix has positive spectral norm. -/
lemma opNorm₂_pos_of_ne_zero [DecidableEq κ] {M : Matrix ι κ ℝ} (hM : M ≠ 0) :
    0 < opNorm₂ M := by
  refine lt_of_le_of_ne (opNorm₂_nonneg M) fun hnorm_zero => hM ?_
  ext i j
  -- the j-th column has zero Euclidean norm, so every entry vanishes
  have hcol_le := norm₂_mulVec_le M (Pi.single j 1)
  rw [← hnorm_zero, zero_mul] at hcol_le
  have hcol_zero : M *ᵥ Pi.single j 1 = 0 :=
    norm₂_eq_zero_iff.mp (le_antisymm hcol_le (norm₂_nonneg _))
  have hentry := congrFun hcol_zero i
  rw [Matrix.mulVec_single_one] at hentry
  simpa using hentry

/-- `λ̄(P) ≤ tr P` for `P ⪰ 0`. -/
private lemma eigMax_le_trace {P : Matrix ι ι ℝ} (hP : P.PosSemidef) :
    eigMax hP.1 ≤ P.trace := by
  have htr : P.trace = ∑ i, hP.1.eigenvalues i := by
    simpa using hP.1.trace_eq_sum_eigenvalues
  rw [htr]
  rcases isEmpty_or_nonempty ι with hemp | hne
  · rw [eigMax, Real.iSup_of_isEmpty]
    exact Finset.sum_nonneg fun i _ => hP.eigenvalues_nonneg i
  · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := hP.1.eigenvalues)
    rw [eigMax, ← hi]
    exact Finset.single_le_sum (fun j _ => hP.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- **The column trick**: `‖M‖₂² ≤ Σ_j ‖Me_j‖₂²` (through `λ̄(MM') ≤ tr(MM')
= ‖M‖_F²`). -/
theorem opNorm₂_sq_le_sum_col [DecidableEq κ] (M : Matrix ι κ ℝ) :
    opNorm₂ M ^ 2 ≤ ∑ j, norm₂ (M *ᵥ Pi.single j 1) ^ 2 := by
  rw [opNorm₂_sq]
  refine (eigMax_le_trace (posSemidef_mul_transpose_self M)).trans (le_of_eq ?_)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    norm₂_sq, dotProduct, Matrix.mulVec_single_one]
  rw [Finset.sum_comm]
  rfl

end LinearSystems
