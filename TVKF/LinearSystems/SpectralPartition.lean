import TVKF.LinearSystems.SymmPinv
import TVKF.LinearSystems.QuadForm
/-!
# The spectral partition `U = [U₁ U₂]`

The paper's `eq:SigmaSVD` apparatus for a symmetric matrix: the
orthonormal eigenbasis split into the support columns `U₁` (nonzero
eigenvalues) and the kernel columns `U₂` (zero eigenvalues), with the
identities the proofs consume — `U₁ᵀU₁ = 1`, `U₂ᵀU₂ = 1`, `U₁ᵀU₂ = 0`,
`P = U₁ Σ̃ U₁ᵀ`, `P† = U₁ Σ̃⁻¹ U₁ᵀ`, the kernel as the span of `U₂`,
and the constraint equivalence `x ∈ ran(P) ↔ U₂ᵀx = 0` (the paper's
`U₂'(χ(0)−x̄₀) = 0` form).
-/

namespace LinearSystems

open Matrix

attribute [local instance] Classical.propDecidable

variable {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}

namespace SpectralPartition

variable (hP : P.IsHermitian)

/-- Indices of nonzero eigenvalues (the support). -/
def SuppIdx : Type := {i : Fin n // hP.eigenvalues i ≠ 0}

/-- Indices of zero eigenvalues (the kernel block). -/
def KerIdx : Type := {i : Fin n // hP.eigenvalues i = 0}

noncomputable instance : Fintype (SuppIdx hP) := by
  unfold SuppIdx; infer_instance

noncomputable instance : Fintype (KerIdx hP) := by
  unfold KerIdx; infer_instance

instance : DecidableEq (SuppIdx hP) := fun a b =>
  decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

instance : DecidableEq (KerIdx hP) := fun a b =>
  decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

/-- The index partition as an equivalence. -/
private noncomputable def idxEquiv : SuppIdx hP ⊕ KerIdx hP ≃ Fin n where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun := fun i =>
    if h : hP.eigenvalues i ≠ 0 then Sum.inl ⟨i, h⟩
    else Sum.inr ⟨i, not_not.mp h⟩
  left_inv := by
    rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · simp [hi]
    · simp [hi]
  right_inv := by
    intro i
    by_cases h : hP.eigenvalues i ≠ 0
    · simp [h]
    · simp [h]

/-- Split a `Fin n` sum along the support/kernel partition. -/
private lemma sum_split (f : Fin n → ℝ) :
    ∑ i, f i = (∑ j : SuppIdx hP, f j.1) + ∑ j : KerIdx hP, f j.1 := by
  rw [← Fintype.sum_equiv (idxEquiv hP) (fun s => f (idxEquiv hP s)) f
    (fun s => rfl)]
  rw [Fintype.sum_sum_type]
  rfl

/-- The full orthonormal eigenvector matrix `U`. -/
private noncomputable def Ufull : Matrix (Fin n) (Fin n) ℝ :=
  (hP.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)

/-- The support columns `U₁`. -/
noncomputable def U₁ : Matrix (Fin n) (SuppIdx hP) ℝ :=
  (Ufull hP).submatrix id Subtype.val

/-- The kernel columns `U₂`. -/
noncomputable def U₂ : Matrix (Fin n) (KerIdx hP) ℝ :=
  (Ufull hP).submatrix id Subtype.val

/-- The reduced positive part `Σ̃` (diagonal of nonzero eigenvalues). -/
noncomputable def sigTilde : Matrix (SuppIdx hP) (SuppIdx hP) ℝ :=
  diagonal (fun j => hP.eigenvalues j.1)

/-- Its inverse `Σ̃⁻¹`. -/
noncomputable def sigTildeInv : Matrix (SuppIdx hP) (SuppIdx hP) ℝ :=
  diagonal (fun j => (hP.eigenvalues j.1)⁻¹)

private lemma Ufull_orthonormal : (Ufull hP)ᵀ * Ufull hP = 1 := by
  have hunit := Unitary.coe_star_mul_self hP.eigenvectorUnitary
  simpa only [star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, Unitary.coe_star] using hunit

private lemma Ufull_mul_transpose : Ufull hP * (Ufull hP)ᵀ = 1 := by
  have hunit := Unitary.coe_mul_star_self hP.eigenvectorUnitary
  simpa only [star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, Unitary.coe_star] using hunit

private lemma star_eigenvectorUnitary_eq_transpose :
    (star (hP.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) = (Ufull hP)ᵀ := by
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]; rfl

/-- The spectral decomposition in transpose form. -/
private lemma spectral_eq_transpose :
    P = Ufull hP * diagonal hP.eigenvalues * (Ufull hP)ᵀ := by
  have hspec := isHermitian_spectral_eq hP
  conv_lhs => rw [hspec]
  rw [star_eigenvectorUnitary_eq_transpose]
  rfl

/-- `symmPinv` in transpose form. -/
private lemma symmPinv_eq_transpose :
    symmPinv hP = Ufull hP
      * diagonal (fun i => (hP.eigenvalues i)⁻¹) * (Ufull hP)ᵀ := by
  unfold symmPinv
  rw [star_eigenvectorUnitary_eq_transpose]
  rfl

private lemma entry_orth (i j : Fin n) :
    ∑ k, Ufull hP k i * Ufull hP k j = if i = j then 1 else 0 := by
  have horth := congrFun (congrFun (Ufull_orthonormal hP) i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.one_apply] at horth
  exact horth

/-- Any submatrix of the orthonormal `U` with injective column indexing
    has orthonormal columns. -/
private lemma submatrix_orth_cols {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : ι → Fin n} (hf : Function.Injective f) :
    ((Ufull hP).submatrix id f)ᵀ * (Ufull hP).submatrix id f = 1 := by
  ext j j'
  simp only [Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, id_eq, Matrix.one_apply]
  rw [entry_orth hP (f j) (f j')]
  by_cases h : j = j'
  · simp [h]
  · simp [h, show f j ≠ f j' from fun hc => h (hf hc)]

/-- `U₁ᵀU₁ = 1`. -/
lemma U₁t_mul_U₁ : (U₁ hP)ᵀ * U₁ hP = 1 := by
  unfold U₁; exact submatrix_orth_cols hP Subtype.val_injective

/-- `U₂ᵀU₂ = 1`. -/
lemma U₂t_mul_U₂ : (U₂ hP)ᵀ * U₂ hP = 1 := by
  unfold U₂; exact submatrix_orth_cols hP Subtype.val_injective

/-- `U₁ᵀU₂ = 0` — the two blocks are orthogonal. -/
lemma U₁t_mul_U₂ : (U₁ hP)ᵀ * U₂ hP = 0 := by
  ext j j'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, U₁, U₂,
    Matrix.submatrix_apply, id_eq, Matrix.zero_apply]
  rw [entry_orth hP j.1 j'.1]
  have hval_ne : j.1 ≠ j'.1 := by
    intro hc
    exact j.2 (hc ▸ j'.2)
  simp [hval_ne]

/-- Entry formula for `U · diag d · Uᵀ` over the full index. -/
private lemma full_entry (d : Fin n → ℝ) (i j : Fin n) :
    (Ufull hP * diagonal d * (Ufull hP)ᵀ) i j
      = ∑ k, d k * Ufull hP i k * Ufull hP j k := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  ring

/-- Entry formula for `U₁ · diag d · U₁ᵀ` over the support index. -/
private lemma supp_entry (d : SuppIdx hP → ℝ) (i j : Fin n) :
    (U₁ hP * diagonal d * (U₁ hP)ᵀ) i j
      = ∑ l : SuppIdx hP, d l * Ufull hP i l.1 * Ufull hP j l.1 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  simp only [U₁, Matrix.submatrix_apply, id_eq]
  ring

/-- When `d` vanishes on kernel indices, the full spectral product
    `U diag(d) Uᵀ` reduces to `U₁ diag(d|supp) U₁ᵀ`. -/
private lemma full_diag_eq_supp_diag (d : Fin n → ℝ)
    (hker : ∀ j : KerIdx hP, d j.1 = 0) :
    Ufull hP * diagonal d * (Ufull hP)ᵀ
      = U₁ hP * diagonal (fun j : SuppIdx hP => d j.1) * (U₁ hP)ᵀ := by
  ext i j
  rw [full_entry hP d i j, supp_entry hP _ i j]
  rw [sum_split hP (fun k => d k * Ufull hP i k * Ufull hP j k)]
  -- kernel terms vanish because d = 0 on KerIdx
  have hker_zero : ∑ l : KerIdx hP, d l.1 * Ufull hP i l.1
      * Ufull hP j l.1 = 0 := by
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [hker l]; ring
  rw [hker_zero, add_zero]

/-- **`eq:SigmaSVD`**: `P = U₁ Σ̃ U₁ᵀ` — the kernel columns drop out. -/
theorem eq_U₁_sigTilde_U₁t : P = U₁ hP * sigTilde hP * (U₁ hP)ᵀ := by
  conv_lhs => rw [spectral_eq_transpose hP]
  exact full_diag_eq_supp_diag hP _ (fun j => j.2)

/-- `P† = U₁ Σ̃⁻¹ U₁ᵀ` — the paper's pseudoinverse display. -/
theorem symmPinv_eq_U₁_sigTildeInv_U₁t :
    symmPinv hP = U₁ hP * sigTildeInv hP * (U₁ hP)ᵀ := by
  rw [symmPinv_eq_transpose]
  exact full_diag_eq_supp_diag hP _ (fun j => by rw [j.2]; exact inv_zero)

lemma sigTildeInv_posDef (hpsd : P.PosSemidef) :
    (sigTildeInv hpsd.1).PosDef := by
  unfold sigTildeInv
  refine posDef_diagonal_iff.mpr fun j => ?_
  exact inv_pos.mpr
    (lt_of_le_of_ne (hpsd.eigenvalues_nonneg j.1) (Ne.symm j.2))

/-- The prior-cost coordinates: `quadForm P† (U₁α) = quadForm Σ̃⁻¹ α` —
the paper's `‖χ(0)−x̄₀‖²_{Σ₀†} = ‖α₁‖²_{Σ̃₀⁻¹}`. -/
theorem quadForm_symmPinv_U₁ (α : SuppIdx hP → ℝ) :
    quadForm (symmPinv hP) (U₁ hP *ᵥ α)
      = quadForm (sigTildeInv hP) α := by
  rw [quadForm_mulVec, symmPinv_eq_U₁_sigTildeInv_U₁t]
  have hcancel : (U₁ hP)ᵀ * (U₁ hP * sigTildeInv hP * (U₁ hP)ᵀ) * U₁ hP
      = sigTildeInv hP := by
    calc (U₁ hP)ᵀ * (U₁ hP * sigTildeInv hP * (U₁ hP)ᵀ) * U₁ hP
        = ((U₁ hP)ᵀ * U₁ hP) * sigTildeInv hP
          * ((U₁ hP)ᵀ * U₁ hP) := by
          simp only [Matrix.mul_assoc]
      _ = sigTildeInv hP := by
          rw [U₁t_mul_U₁, Matrix.one_mul, Matrix.mul_one]
  rw [hcancel]

/-- `U₁ᵀ(U₁ α) = α`. -/
private lemma U₁t_mulVec_U₁ (α : SuppIdx hP → ℝ) :
    (U₁ hP)ᵀ *ᵥ (U₁ hP *ᵥ α) = α := by
  rw [Matrix.mulVec_mulVec, U₁t_mul_U₁, Matrix.one_mulVec]

/-- `U₂ᵀ(U₁ α) = 0`. -/
private lemma U₂t_mulVec_U₁ (α : SuppIdx hP → ℝ) :
    (U₂ hP)ᵀ *ᵥ (U₁ hP *ᵥ α) = 0 := by
  rw [Matrix.mulVec_mulVec]
  have hU₂t_U₁ : (U₂ hP)ᵀ * U₁ hP = 0 := by
    have htransp := congrArg Matrix.transpose (U₁t_mul_U₂ hP)
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_zero] at htransp
  rw [hU₂t_U₁, Matrix.zero_mulVec]

/-- The support block reproduces range vectors: `U₁(U₁ᵀx) = x` for
`x ∈ ran(P)`. -/
lemma U₁_mulVec_U₁t_of_range (hpsd : P.PosSemidef) {x : Fin n → ℝ}
    (hx : ∃ z, x = P *ᵥ z) :
    U₁ hpsd.1 *ᵥ ((U₁ hpsd.1)ᵀ *ᵥ x) = x := by
  obtain ⟨z, rfl⟩ := hx
  have hPz_eq : P *ᵥ z
      = U₁ hpsd.1 *ᵥ ((sigTilde hpsd.1 * (U₁ hpsd.1)ᵀ) *ᵥ z) := by
    rw [show P *ᵥ z = (U₁ hpsd.1 * sigTilde hpsd.1 * (U₁ hpsd.1)ᵀ) *ᵥ z
      from congrFun (congrArg Matrix.mulVec (eq_U₁_sigTilde_U₁t hpsd.1)) _]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hPz_eq, U₁t_mulVec_U₁]

/-- Membership in the range in `U₂` form: `x ∈ ran(P) ↔ U₂ᵀx = 0` —
the paper's constraint (`P` symmetric psd). -/
theorem mem_range_iff_U₂t_eq_zero (hpsd : P.PosSemidef)
    (x : Fin n → ℝ) :
    (∃ z, x = P *ᵥ z) ↔ (U₂ hpsd.1)ᵀ *ᵥ x = 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    -- Stage 1: rewrite P as U₁ Σ̃ U₁ᵀ
    have hrewrite := congrArg (fun M => (U₂ hpsd.1)ᵀ *ᵥ (M *ᵥ z))
      (eq_U₁_sigTilde_U₁t hpsd.1)
    simp only at hrewrite
    rw [hrewrite]
    -- Stage 2: reassociate to expose U₂ᵀ(U₁ ...)
    have hassoc : (U₁ hpsd.1 * sigTilde hpsd.1 * (U₁ hpsd.1)ᵀ) *ᵥ z
        = U₁ hpsd.1 *ᵥ (sigTilde hpsd.1 *ᵥ ((U₁ hpsd.1)ᵀ *ᵥ z)) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hassoc, U₂t_mulVec_U₁]
  · intro hU₂t_zero
    set c : Fin n → ℝ := (Ufull hpsd.1)ᵀ *ᵥ x with hc
    have hx : x = Ufull hpsd.1 *ᵥ c := by
      rw [hc, Matrix.mulVec_mulVec, Ufull_mul_transpose,
        Matrix.one_mulVec]
    -- Stage 1: the kernel coordinates of c are zero (from U₂ᵀx = 0)
    have hker : ∀ j : KerIdx hpsd.1, c j.1 = 0 := by
      intro j
      have hentry := congrFun hU₂t_zero j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        U₂, Matrix.submatrix_apply, id_eq, Pi.zero_apply] at hentry
      simp only [hc, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact hentry
    -- Witness: z = U₁(Σ̃⁻¹ c₁)
    refine ⟨U₁ hpsd.1
      *ᵥ (fun j => (hpsd.1.eigenvalues j.1)⁻¹ * c j.1), ?_⟩
    rw [show P *ᵥ (U₁ hpsd.1
        *ᵥ (fun j => (hpsd.1.eigenvalues j.1)⁻¹ * c j.1))
      = (U₁ hpsd.1 * sigTilde hpsd.1 * (U₁ hpsd.1)ᵀ)
        *ᵥ (U₁ hpsd.1
          *ᵥ (fun j => (hpsd.1.eigenvalues j.1)⁻¹ * c j.1))
      from congrFun (congrArg Matrix.mulVec (eq_U₁_sigTilde_U₁t hpsd.1)) _]
    -- Stage 2: reassociate to cancel U₁ᵀU₁
    have hassoc : (U₁ hpsd.1 * sigTilde hpsd.1 * (U₁ hpsd.1)ᵀ)
        *ᵥ (U₁ hpsd.1 *ᵥ (fun j => (hpsd.1.eigenvalues j.1)⁻¹ * c j.1))
        = U₁ hpsd.1 *ᵥ (sigTilde hpsd.1
          *ᵥ (fun j => (hpsd.1.eigenvalues j.1)⁻¹ * c j.1)) := by
      have hassoc_expand : (U₁ hpsd.1 * sigTilde hpsd.1 * (U₁ hpsd.1)ᵀ)
          *ᵥ (U₁ hpsd.1
            *ᵥ (fun j => (hpsd.1.eigenvalues j.1)⁻¹ * c j.1))
          = (U₁ hpsd.1 * sigTilde hpsd.1)
            *ᵥ ((U₁ hpsd.1)ᵀ *ᵥ (U₁ hpsd.1
              *ᵥ (fun j => (hpsd.1.eigenvalues j.1)⁻¹ * c j.1))) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hassoc_expand, U₁t_mulVec_U₁, Matrix.mulVec_mulVec]
    rw [hassoc]
    -- Stage 3: Σ̃ · Σ̃⁻¹ cancels (each eigenvalue times its inverse)
    have hsig_cancel : sigTilde hpsd.1
        *ᵥ (fun j => (hpsd.1.eigenvalues j.1)⁻¹ * c j.1)
        = fun j => c j.1 := by
      funext j
      simp only [sigTilde, mulVec_diagonal]
      rw [← mul_assoc, mul_inv_cancel₀ j.2, one_mul]
    rw [hsig_cancel, hx]
    funext i
    simp only [Matrix.mulVec, dotProduct, U₁, Matrix.submatrix_apply,
      id_eq]
    rw [sum_split hpsd.1 (fun k => Ufull hpsd.1 i k * c k)]
    -- Stage 4: the kernel columns drop out (c_j = 0 for j ∈ KerIdx)
    have hker_zero : ∑ j : KerIdx hpsd.1, Ufull hpsd.1 i j.1 * c j.1 = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hker j]
      ring
    rw [hker_zero, add_zero]

/-- The kernel is spanned by the `U₂` columns: `Pu = 0 ↔ u = U₂w`
(any symmetric `P`). -/
theorem mulVec_eq_zero_iff_exists_U₂ (u : Fin n → ℝ) :
    P *ᵥ u = 0 ↔ ∃ w, u = U₂ hP *ᵥ w := by
  constructor
  · intro hPu_zero
    set c : Fin n → ℝ := (Ufull hP)ᵀ *ᵥ u with hc
    have hu : u = Ufull hP *ᵥ c := by
      rw [hc, Matrix.mulVec_mulVec, Ufull_mul_transpose,
        Matrix.one_mulVec]
    -- Stage 1: Pu = 0 implies Λc = 0 (inject through U)
    have hLc : diagonal hP.eigenvalues *ᵥ c = 0 := by
      have hU_prod_zero : Ufull hP *ᵥ (diagonal hP.eigenvalues *ᵥ c) = 0 := by
        have hPu_expand : P *ᵥ u
            = Ufull hP *ᵥ (diagonal hP.eigenvalues *ᵥ c) := by
          -- expand `P` spectrally
          rw [show P *ᵥ u
              = (Ufull hP * diagonal hP.eigenvalues * (Ufull hP)ᵀ) *ᵥ u
            from congrFun (congrArg Matrix.mulVec (spectral_eq_transpose hP)) _]
          rw [hc]
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [← hPu_expand, hPu_zero]
      have hU_inject := congrArg (fun v => (Ufull hP)ᵀ *ᵥ v) hU_prod_zero
      simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at hU_inject
      rwa [← Matrix.mul_assoc, Ufull_orthonormal, Matrix.one_mul] at hU_inject
    -- Stage 2: each support coordinate is zero (λ_j ≠ 0 and λ_j · c_j = 0)
    have hsupp_zero : ∀ j : SuppIdx hP, c j.1 = 0 := by
      intro j
      have hLc_entry := congrFun hLc j.1
      rw [mulVec_diagonal] at hLc_entry
      simp only [Pi.zero_apply] at hLc_entry
      rcases mul_eq_zero.mp hLc_entry with h | h
      · exact absurd h j.2
      · exact h
    refine ⟨fun j => c j.1, ?_⟩
    rw [hu]
    funext i
    simp only [Matrix.mulVec, dotProduct, U₂, Matrix.submatrix_apply,
      id_eq]
    rw [sum_split hP (fun k => Ufull hP i k * c k)]
    -- Stage 3: the support columns drop out (c_j = 0 for j ∈ SuppIdx)
    have hsupp_sum_zero : ∑ j : SuppIdx hP, Ufull hP i j.1 * c j.1 = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hsupp_zero j]
      ring
    rw [hsupp_sum_zero, zero_add]
  · rintro ⟨w, rfl⟩
    rw [show P *ᵥ (U₂ hP *ᵥ w)
        = (U₁ hP * sigTilde hP * (U₁ hP)ᵀ) *ᵥ (U₂ hP *ᵥ w)
      from congrFun (congrArg Matrix.mulVec (eq_U₁_sigTilde_U₁t hP)) _]
    have hassoc : (U₁ hP * sigTilde hP * (U₁ hP)ᵀ) *ᵥ (U₂ hP *ᵥ w)
        = (U₁ hP * sigTilde hP)
          *ᵥ (((U₁ hP)ᵀ * U₂ hP) *ᵥ w) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hassoc, U₁t_mul_U₂, Matrix.zero_mulVec, Matrix.mulVec_zero]


/-! ### `λ̲(Σ̃₀)`: the smallest positive eigenvalue -/

/-- The paper's `λ̲(Σ̃₀)`: the smallest nonzero eigenvalue (junk `0` when
`P = 0`). -/
noncomputable def minPosEig : ℝ := ⨅ j : SuppIdx hP, hP.eigenvalues j.1

private lemma minPosEig_le (j : SuppIdx hP) : minPosEig hP ≤ hP.eigenvalues j.1 :=
  ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) j

lemma minPosEig_nonneg (hpsd : P.PosSemidef) : 0 ≤ minPosEig hpsd.1 := by
  rcases isEmpty_or_nonempty (SuppIdx hpsd.1) with h | h
  · rw [minPosEig, iInf_of_isEmpty]
    exact le_of_eq Real.sInf_empty.symm
  · exact le_ciInf fun j => hpsd.eigenvalues_nonneg j.1

private lemma minPosEig_pos (hpsd : P.PosSemidef) [Nonempty (SuppIdx hpsd.1)] :
    0 < minPosEig hpsd.1 := by
  obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite
    (f := fun j : SuppIdx hpsd.1 => hpsd.1.eigenvalues j.1)
  rw [minPosEig, ← hj]
  exact lt_of_le_of_ne (hpsd.eigenvalues_nonneg j.1) (Ne.symm j.2)

/-- **The paper's step (f)**: `‖α₁‖²_{Σ̃₀⁻¹} ≤ (1/λ̲(Σ̃₀))‖α₁‖²`. -/
private theorem quadForm_sigTildeInv_le (hpsd : P.PosSemidef)
    (α : SuppIdx hpsd.1 → ℝ) :
    quadForm (sigTildeInv hpsd.1) α ≤ (minPosEig hpsd.1)⁻¹ * (α ⬝ᵥ α) := by
  rcases isEmpty_or_nonempty (SuppIdx hpsd.1) with hemp | hne
  · have hq_zero : quadForm (sigTildeInv hpsd.1) α = 0 := by
      simp [quadForm, dotProduct]
    have hαα_zero : α ⬝ᵥ α = 0 := by simp [dotProduct]
    rw [hq_zero, hαα_zero, mul_zero]
  · have hpos := minPosEig_pos hpsd
    have hq : quadForm (sigTildeInv hpsd.1) α
        = ∑ j, (hpsd.1.eigenvalues j.1)⁻¹ * α j ^ 2 := by
      unfold sigTildeInv quadForm
      simp only [dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hαα : α ⬝ᵥ α = ∑ j, α j ^ 2 := by
      simp only [dotProduct]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hq, hαα, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hlj : 0 < hpsd.1.eigenvalues j.1 :=
      lt_of_le_of_ne (hpsd.eigenvalues_nonneg j.1) (Ne.symm j.2)
    have hinv_le : (hpsd.1.eigenvalues j.1)⁻¹ ≤ (minPosEig hpsd.1)⁻¹ :=
      inv_anti₀ hpos (minPosEig_le hpsd.1 j)
    exact mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)

/-- The prior penalty of a feasible deviation is controlled by the
smallest positive eigenvalue: `‖v‖²_{Σ₀†} ≤ (1/λ̲(Σ̃₀))‖v‖²` for
`v ∈ ran(Σ₀)` — step (f) of the paper's uniform value bound, in the
paper's `α₁ = U₁'v` coordinates. -/
theorem quadForm_symmPinv_le_of_range (hpsd : P.PosSemidef)
    {v : Fin n → ℝ} (hv : ∃ z, v = P *ᵥ z) :
    quadForm (symmPinv hpsd.1) v ≤ (minPosEig hpsd.1)⁻¹ * (v ⬝ᵥ v) := by
  set α : SuppIdx hpsd.1 → ℝ := (U₁ hpsd.1)ᵀ *ᵥ v
  have hvα : U₁ hpsd.1 *ᵥ α = v := U₁_mulVec_U₁t_of_range hpsd hv
  have hvv : v ⬝ᵥ v = α ⬝ᵥ α := by
    conv_lhs => rw [← hvα]
    rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec, U₁t_mul_U₁,
      Matrix.one_mulVec]
  have hq : quadForm (symmPinv hpsd.1) v = quadForm (sigTildeInv hpsd.1) α := by
    conv_lhs => rw [← hvα]
    exact quadForm_symmPinv_U₁ hpsd.1 α
  rw [hq, hvv]
  exact quadForm_sigTildeInv_le hpsd α

end SpectralPartition

end LinearSystems
