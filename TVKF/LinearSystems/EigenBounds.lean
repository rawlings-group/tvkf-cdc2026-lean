import TVKF.LinearSystems.SymmPinv
import TVKF.LinearSystems.QuadForm
import TVKF.LinearSystems.SpectralPartition
import Architect

/-!
# Eigenvalue constants and Rayleigh bounds in dotProduct form (B6)

The paper's `eq:quadbound` display,
`λ̲(P)‖x‖² ≤ x'Px ≤ λ̄(P)‖x‖²`, stated literally: over `ℝ` the
Euclidean square norm IS the dot product, `‖x‖₂² = x ⬝ᵥ x`, so the
bounds below are the paper's inequalities character for character, with
`eigMin`/`eigMax` the extreme eigenvalues of the spectral theorem. No
norm-instance gymnastics; no dimension factors.
-/

namespace LinearSystems

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}

/-- `λ̄(P)`: the largest eigenvalue (junk `0` for an empty index). -/
noncomputable def eigMax (hP : P.IsHermitian) : ℝ :=
  ⨆ i, hP.eigenvalues i

/-- `λ̲(P)`: the smallest eigenvalue (junk `0` for an empty index). -/
noncomputable def eigMin (hP : P.IsHermitian) : ℝ :=
  ⨅ i, hP.eigenvalues i

lemma eigMin_le_eigenvalue (hP : P.IsHermitian) (i : ι) :
    eigMin hP ≤ hP.eigenvalues i :=
  ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) i

lemma eigenvalue_le_eigMax (hP : P.IsHermitian) (i : ι) :
    hP.eigenvalues i ≤ eigMax hP :=
  le_ciSup (Set.Finite.bddAbove (Set.finite_range _)) i

lemma eigMin_pos (hP : P.PosDef) (hn : Nonempty ι) : 0 < eigMin hP.1 := by
  haveI := hn
  have h1 : ∀ i, 0 < hP.1.eigenvalues i := fun i => hP.eigenvalues_pos i
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := hP.1.eigenvalues)
  rw [eigMin, ← hi]
  exact h1 i

lemma eigMax_nonneg (hP : P.PosSemidef) (hn : Nonempty ι) :
    0 ≤ eigMax hP.1 := by
  haveI := hn
  obtain ⟨i⟩ := hn
  exact le_trans (hP.eigenvalues_nonneg i) (eigenvalue_le_eigMax hP.1 i)

/-- Spectral decomposition of `P` in the `U * D * Uᴴ` form, any finite index. -/
private lemma spectral_eq' (hP : P.IsHermitian) :
    P = (hP.eigenvectorUnitary : Matrix ι ι ℝ) *
      diagonal hP.eigenvalues *
      star (hP.eigenvectorUnitary : Matrix ι ι ℝ) := by
  have h := hP.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  simpa using h

/-- The quadratic form of `U D U*` in the coordinates `c = U*x`, for any
`U` with `U*U = 1` and diagonal `D`. -/
private lemma quadForm_conj_diagonal {U : Matrix ι ι ℝ} (hsU : star U * U = 1)
    (d : ι → ℝ) (x : ι → ℝ) :
    quadForm (U * diagonal d * star U) x = ∑ i, d i * (star U *ᵥ x) i ^ 2 := by
  have hstar : star U = Uᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have h1 : quadForm (U * diagonal d * star U) x
      = (star U *ᵥ x) ⬝ᵥ (diagonal d *ᵥ (star U *ᵥ x)) := by
    rw [quadForm, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec_eq, ← hstar]
  rw [h1]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma dot_self_eq_sum_conj {U : Matrix ι ι ℝ} (hsU : star U * U = 1)
    (hUs : U * star U = 1) (x : ι → ℝ) :
    x ⬝ᵥ x = ∑ i, (star U *ᵥ x) i ^ 2 := by
  have hstar : star U = Uᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hx : U *ᵥ (star U *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, hUs, Matrix.one_mulVec]
  conv_lhs => rw [← hx]
  rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec, ← hstar, hsU,
    Matrix.one_mulVec]
  simp only [dotProduct]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma star_mul_self_eigU (hP : P.IsHermitian) :
    star (hP.eigenvectorUnitary : Matrix ι ι ℝ) * (hP.eigenvectorUnitary : Matrix ι ι ℝ) = 1 :=
  Unitary.coe_star_mul_self _

private lemma self_mul_star_eigU (hP : P.IsHermitian) :
    (hP.eigenvectorUnitary : Matrix ι ι ℝ) * star (hP.eigenvectorUnitary : Matrix ι ι ℝ) = 1 :=
  Unitary.coe_mul_star_self _

/-- The quadratic form in spectral coordinates `c = U*x`. -/
private lemma spectral_quadForm (hP : P.IsHermitian) (x : ι → ℝ) :
    quadForm P x = ∑ i, hP.eigenvalues i
      * (star (hP.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ x) i ^ 2 := by
  conv_lhs => rw [spectral_eq' hP]
  exact quadForm_conj_diagonal (star_mul_self_eigU hP) _ x

/-- Parseval in spectral coordinates. -/
private lemma spectral_dot (hP : P.IsHermitian) (x : ι → ℝ) :
    x ⬝ᵥ x = ∑ i, (star (hP.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ x) i ^ 2 :=
  dot_self_eq_sum_conj (star_mul_self_eigU hP) (self_mul_star_eigU hP) x

/-- Spectral coordinates: `c = U*x`, with the two Parseval-type
identities the Rayleigh bounds ride on. -/
private lemma spectral_coords (hP : P.IsHermitian) (x : ι → ℝ) :
    ∃ c : ι → ℝ,
      quadForm P x = ∑ i, hP.eigenvalues i * c i ^ 2
        ∧ x ⬝ᵥ x = ∑ i, c i ^ 2 :=
  ⟨_, spectral_quadForm hP x, spectral_dot hP x⟩

/-- The `i₀`-th column of `U` is a unit vector whose spectral coordinates
are `e_{i₀}`. -/
private lemma eigU_col_coords (hP : P.IsHermitian) (i₀ : ι) :
    star (hP.eigenvectorUnitary : Matrix ι ι ℝ)
      *ᵥ ((hP.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ Pi.single i₀ 1) = Pi.single i₀ 1 := by
  rw [Matrix.mulVec_mulVec, star_mul_self_eigU hP, Matrix.one_mulVec]

/-- **`eq:quadbound`, lower half, literal**: `λ̲(P)‖x‖₂² ≤ x'Px` for
symmetric `P` — the paper's display with `‖x‖₂² = x ⬝ᵥ x`. -/
@[blueprint "eq:quadbound:lower"
  (title := "Quadratic form bound, lower")
  (latexEnv := "fact")
  (statement := /-- For symmetric $P$ with smallest eigenvalue $\ulambda(P)$, $\ulambda(P)\norm{x}^2 \leq x'Px$ for all $x$. -/)]
theorem eigMin_dotProduct_le_quadForm (hP : P.IsHermitian)
    (x : ι → ℝ) : eigMin hP * (x ⬝ᵥ x) ≤ quadForm P x := by
  obtain ⟨c, hq, hx⟩ := spectral_coords hP x
  rw [hq, hx, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := eigMin_le_eigenvalue hP i
  have h2 : (0:ℝ) ≤ c i ^ 2 := sq_nonneg _
  nlinarith

/-- **`eq:quadbound`, upper half, literal**: `x'Px ≤ λ̄(P)‖x‖₂²` for
symmetric `P`. -/
@[blueprint "eq:quadbound"
  (title := "Quadratic form bound, upper")
  (latexEnv := "fact")
  (statement := /-- For symmetric $P$ with largest eigenvalue $\olambda(P)$, $x'Px \leq \olambda(P)\norm{x}^2$ for all $x$. -/)]
theorem quadForm_le_eigMax_dotProduct (hP : P.IsHermitian)
    (x : ι → ℝ) : quadForm P x ≤ eigMax hP * (x ⬝ᵥ x) := by
  obtain ⟨c, hq, hx⟩ := spectral_coords hP x
  rw [hq, hx, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := eigenvalue_le_eigMax hP i
  have h2 : (0:ℝ) ≤ c i ^ 2 := sq_nonneg _
  nlinarith

/-- **The Rayleigh quotient attains `λ̲(P)`**. -/
theorem exists_unit_quadForm_eq_eigMin (hP : P.IsHermitian) [Nonempty ι] :
    ∃ x : ι → ℝ, x ⬝ᵥ x = 1 ∧ quadForm P x = eigMin hP := by
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciInf_of_finite (f := hP.eigenvalues)
  refine ⟨(hP.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ Pi.single i₀ 1, ?_, ?_⟩
  · rw [spectral_dot hP, eigU_col_coords hP i₀]
    simp [Pi.single_apply]
  · rw [spectral_quadForm hP, eigU_col_coords hP i₀, eigMin, ← hi₀]
    simp [Pi.single_apply]

/-- `P⁻¹ = U D⁻¹ U*` in the quadratic form, `P ≻ 0`. -/
private lemma spectral_quadForm_inv (hP : P.PosDef) (x : ι → ℝ) :
    quadForm P⁻¹ x = ∑ i, (hP.1.eigenvalues i)⁻¹
      * (star (hP.1.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ x) i ^ 2 := by
  set U : Matrix ι ι ℝ := (hP.1.eigenvectorUnitary : Matrix ι ι ℝ) with hU
  have hsU : star U * U = 1 := star_mul_self_eigU hP.1
  have hUs : U * star U = 1 := self_mul_star_eigU hP.1
  have hspec := spectral_eq' hP.1
  have hDD : diagonal hP.1.eigenvalues * diagonal (fun i => (hP.1.eigenvalues i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.diagonal_apply, mul_inv_cancel₀ (hP.eigenvalues_pos i).ne']
    · simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
  have hPinv : P⁻¹ = U * diagonal (fun i => (hP.1.eigenvalues i)⁻¹) * star U := by
    refine Matrix.inv_eq_right_inv ?_
    calc P * (U * diagonal (fun i => (hP.1.eigenvalues i)⁻¹) * star U)
        = (U * diagonal hP.1.eigenvalues * star U)
          * (U * diagonal (fun i => (hP.1.eigenvalues i)⁻¹) * star U) := by
          rw [← hspec]
      _ = U * (diagonal hP.1.eigenvalues * ((star U * U)
          * diagonal (fun i => (hP.1.eigenvalues i)⁻¹))) * star U := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hsU, Matrix.one_mul, hDD, Matrix.mul_one, hUs]
  rw [hPinv]
  exact quadForm_conj_diagonal hsU _ x

/-- **`λ̲(P⁻¹) = 1/λ̄(P)`** for `P ≻ 0` — the identity behind the paper's
`c_y = ‖C‖²/(2λ̲(R))` written against `R⁻¹`. -/
theorem eigMin_inv (hP : P.PosDef) [Nonempty ι] :
    eigMin hP.inv.1 = (eigMax hP.1)⁻¹ := by
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := hP.1.eigenvalues)
  have hmax : eigMax hP.1 = hP.1.eigenvalues i₀ := by rw [eigMax, ← hi₀]
  have hmaxpos : 0 < eigMax hP.1 := by rw [hmax]; exact hP.eigenvalues_pos i₀
  have hpos : ∀ i, 0 < hP.1.eigenvalues i := fun i => hP.eigenvalues_pos i
  apply le_antisymm
  · -- the column `U e_{i₀}` has `x'P⁻¹x = λ̄(P)⁻¹` and unit length
    set x : ι → ℝ := (hP.1.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ Pi.single i₀ 1 with hx
    have hx1 : x ⬝ᵥ x = 1 := by
      rw [hx, spectral_dot hP.1, eigU_col_coords hP.1 i₀]
      simp [Pi.single_apply]
    have hxq : quadForm P⁻¹ x = (eigMax hP.1)⁻¹ := by
      rw [hx, spectral_quadForm_inv hP, eigU_col_coords hP.1 i₀, hmax]
      simp [Pi.single_apply]
    have h := eigMin_dotProduct_le_quadForm hP.inv.1 x
    rwa [hx1, mul_one, hxq] at h
  · -- every unit vector has `x'P⁻¹x ≥ λ̄(P)⁻¹`, in particular the minimizer
    obtain ⟨y, hy1, hyq⟩ := exists_unit_quadForm_eq_eigMin hP.inv.1
    rw [← hyq, spectral_quadForm_inv hP y]
    have hy1' := hy1
    rw [spectral_dot hP.1 y] at hy1'
    calc (eigMax hP.1)⁻¹
        = ∑ i, (eigMax hP.1)⁻¹ * (star (hP.1.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y) i ^ 2 := by
          rw [← Finset.mul_sum, hy1', mul_one]
      _ ≤ ∑ i, (hP.1.eigenvalues i)⁻¹
            * (star (hP.1.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y) i ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact inv_anti₀ (hpos i) (eigenvalue_le_eigMax hP.1 i)

/-! ### The paper's constants for the sup-norm proof interiors (G4)

The main proofs measure vectors in the sup norm. The paper's eigenvalue
constants transfer through `‖x‖∞² ≤ x ⬝ᵥ x ≤ |ι|·‖x‖∞²`: the lower
bounds keep the paper's `λ̲` exactly; the upper bounds pick up the
dimension factor `|ι|` that the sup norm forces. -/

lemma eigMax_nonneg' (hP : P.PosSemidef) : 0 ≤ eigMax hP.1 := by
  rcases isEmpty_or_nonempty ι with h | h
  · rw [eigMax, Real.iSup_of_isEmpty]
  · exact eigMax_nonneg hP h

/-- The paper's `λ̲(P)` for `P ≻ 0`, as a positive constant — `1` for the
empty matrix, where every term it multiplies is absent. -/
noncomputable def eigMinPos (hP : P.PosDef) : ℝ :=
  open Classical in if Nonempty ι then eigMin hP.1 else 1

lemma eigMinPos_pos (hP : P.PosDef) : 0 < eigMinPos hP := by
  unfold eigMinPos
  split_ifs with h
  · exact eigMin_pos hP h
  · exact one_pos

lemma eigMinPos_eq (hP : P.PosDef) (hn : Nonempty ι) :
    eigMinPos hP = eigMin hP.1 := by
  unfold eigMinPos
  rw [if_pos hn]

/-! ### The paper's constants, Euclidean forms (sprint 3, S3.5) -/

/-- **`eq:quadbound`, lower half, Euclidean**: `λ̲(P)|x|₂² ≤ x'Px` for
`P ≻ 0` (`eigMinPos`, so the empty case is covered). -/
theorem eigMinPos_mul_dotProduct_le_quadForm (hP : P.PosDef) (x : ι → ℝ) :
    eigMinPos hP * (x ⬝ᵥ x) ≤ quadForm P x := by
  rcases isEmpty_or_nonempty ι with h | h
  · have hx : x = 0 := Subsingleton.elim _ _
    rw [hx]
    simp [quadForm]
  · rw [eigMinPos_eq hP h]
    exact eigMin_dotProduct_le_quadForm hP.1 x
/-! ### Range bounds through `Σ₀†` (the pseudoinverse layer is indexed by
`Fin n`) -/

section FinIndex

variable {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}

open SpectralPartition in
/-- **`eq:rangebound`, paper-literal**: for symmetric psd `P` and
`x ∈ ran(P)`, `‖x‖₂² ≤ λ̄(P)·x'P†x` — the paper's display with
`‖x‖₂² = x ⬝ᵥ x` and `P† = symmPinv`, constant the top eigenvalue. -/
@[blueprint "eq:rangebound"
  (title := "Pseudoinverse range bound")
  (latexEnv := "fact")
  (statement := /-- For $P \geq 0$ with pseudoinverse $P^\dagger = U\Lambda^\dagger U'$ and $x \in \mc{R}(P)$, $\norm{x}^2 \leq \olambda(P)\, x'P^\dagger x$. -/)]
theorem dotProduct_le_eigMax_quadForm_symmPinv (hP : P.PosSemidef)
    {x : Fin n → ℝ} (hx : ∃ z, x = P *ᵥ z) :
    x ⬝ᵥ x ≤ eigMax hP.1 * quadForm (symmPinv hP.1) x := by
  classical
  set α : SuppIdx hP.1 → ℝ := (U₁ hP.1)ᵀ *ᵥ x with hα
  have hxα : U₁ hP.1 *ᵥ α = x := U₁_mulVec_U₁t_of_range hP hx
  -- x ⬝ᵥ x = α ⬝ᵥ α  (orthonormal support columns)
  have hxx : x ⬝ᵥ x = α ⬝ᵥ α := by
    conv_lhs => rw [← hxα]
    rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec, U₁t_mul_U₁,
      Matrix.one_mulVec]
  -- x'P†x = α' Σ̃⁻¹ α
  have hq : quadForm (symmPinv hP.1) x = quadForm (sigTildeInv hP.1) α := by
    conv_lhs => rw [← hxα]
    exact quadForm_symmPinv_U₁ hP.1 α
  rw [hxx, hq]
  -- diagonal quadratic forms, term by term
  have hqd : quadForm (sigTildeInv hP.1) α
      = ∑ i, (hP.1.eigenvalues i.1)⁻¹ * α i ^ 2 := by
    unfold sigTildeInv quadForm
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hαα : α ⬝ᵥ α = ∑ i, α i ^ 2 := by
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hqd, hαα, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hlpos : 0 < hP.1.eigenvalues i.1 :=
    lt_of_le_of_ne (hP.eigenvalues_nonneg i.1) (Ne.symm i.2)
  have hlle : hP.1.eigenvalues i.1 ≤ eigMax hP.1 :=
    eigenvalue_le_eigMax hP.1 i.1
  have h1 : (1:ℝ) ≤ eigMax hP.1 * (hP.1.eigenvalues i.1)⁻¹ := by
    rw [le_mul_inv_iff₀ hlpos, one_mul]
    exact hlle
  nlinarith [sq_nonneg (α i), h1]

/-- **`eq:rangebound`, Euclidean, on an image**: `|Pz|₂² ≤ λ̄(P)·z'Pz`
(the paper's constant `λ̄(P)`, no dimension factor). -/
theorem dotProduct_mulVec_le_eigMax_mul_quadForm (hP : P.PosSemidef) (z : Fin n → ℝ) :
    (P *ᵥ z) ⬝ᵥ (P *ᵥ z) ≤ eigMax hP.1 * quadForm P z := by
  have h2 := dotProduct_le_eigMax_quadForm_symmPinv hP ⟨z, rfl⟩
  have h3 : quadForm (symmPinv hP.1) (P *ᵥ z) = quadForm P z := by
    rw [quadForm_mulVec, hP.1.transpose_eq_self, self_mul_symmPinv_mul_self]
  rwa [h3] at h2
