import TVKF.Estimation.InfhorGeneral
import Architect

/-!
# The time-varying Kalman filter layer (`eq:dre`, `eq:Lk`, `eq:Mk`)

The discrete Riccati iteration on the error covariance, the filter
gains, and the error-transition products, for a `GeneralSystem`
(whose stored data are the *inverse* covariances `Qi = Q⁻¹`,
`Ri = R⁻¹`). Well-posedness (`Σ(k) ⪰ 0`, invertible innovation
covariance) is proven, and the measurement-update algebra needed by
the arrival-cost recursion (`lem:arrival-step`) is developed here:
everything is image-parameterized — no pseudoinverses, no matrix
square roots.
-/

namespace Estimation

open Matrix LinearSystems

/-- Real-matrix specialization of `Matrix.PosSemidef.mul_mul_conjTranspose_same`:
conjugation by any real matrix `B` (as `B · X · Bᵀ`) preserves positive
semidefiniteness. -/
private lemma real_mul_mul_transpose_posSemidef {n m : ℕ}
    (B : Matrix (Fin n) (Fin m) ℝ) {X : Matrix (Fin m) (Fin m) ℝ}
    (hX : X.PosSemidef) : (B * X * Bᵀ).PosSemidef := by
  have hconj := hX.mul_mul_conjTranspose_same B
  rwa [show Bᴴ = Bᵀ from
    Matrix.conjTranspose_eq_transpose_of_trivial _] at hconj

namespace GeneralSystem

variable {n m p : ℕ} (S : GeneralSystem n m p)

/-! ### Covariance data -/

/-- The process covariance `Q = Qi⁻¹`. -/
noncomputable def Qcov : Matrix (Fin m) (Fin m) ℝ := S.Qi⁻¹

/-- The measurement covariance `R = Ri⁻¹`. -/
noncomputable def Rcov : Matrix (Fin p) (Fin p) ℝ := S.Ri⁻¹

lemma Qcov_posDef : S.Qcov.PosDef := S.hQi.inv

private lemma Rcov_posDef : S.Rcov.PosDef := S.hRi.inv

lemma Qi_mul_Qcov : S.Qi * S.Qcov = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    S.hQi.isUnit)

private lemma Ri_mul_Rcov : S.Ri * S.Rcov = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    S.hRi.isUnit)

lemma Rcov_mul_Ri : S.Rcov * S.Ri = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    S.hRi.isUnit)

/-! ### One covariance step -/

variable (Sg : Matrix (Fin n) (Fin n) ℝ)

/-- The innovation covariance `S = CΣC' + R`. -/
noncomputable def innovS : Matrix (Fin p) (Fin p) ℝ :=
  S.C * Sg * S.Cᵀ + S.Rcov

/-- The measurement-update factor `M = I − ΣC'S⁻¹C`. -/
noncomputable def measM : Matrix (Fin n) (Fin n) ℝ :=
  1 - Sg * S.Cᵀ * (S.innovS Sg)⁻¹ * S.C

/-- One step of the covariance recursion (`eq:dre`):
`Σ⁺ = A(MΣ)A' + GQG'`. -/
noncomputable def dreStep : Matrix (Fin n) (Fin n) ℝ :=
  S.A * (S.measM Sg * Sg) * S.Aᵀ + S.G * S.Qcov * S.Gᵀ

/-- The prediction gain `L = AΣC'S⁻¹` (`eq:Lk`). -/
noncomputable def kfGain : Matrix (Fin n) (Fin p) ℝ :=
  S.A * Sg * S.Cᵀ * (S.innovS Sg)⁻¹

/-- The filter-error transition `F = A − LC = A·M`. -/
noncomputable def errF : Matrix (Fin n) (Fin n) ℝ :=
  S.A - S.kfGain Sg * S.C

variable {Sg}

section PSD

/-- The innovation covariance is positive definite. -/
private lemma innovS_posDef (hSg : Sg.PosSemidef) : (S.innovS Sg).PosDef := by
  unfold innovS
  have hCSigCt : (S.C * Sg * S.Cᵀ).PosSemidef :=
    real_mul_mul_transpose_posSemidef S.C hSg
  exact Matrix.PosDef.posSemidef_add hCSigCt S.Rcov_posDef

private lemma innovS_mul_inv (hSg : Sg.PosSemidef) :
    S.innovS Sg * (S.innovS Sg)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (S.innovS_posDef hSg).isUnit)

lemma innovS_inv_mul (hSg : Sg.PosSemidef) :
    (S.innovS Sg)⁻¹ * S.innovS Sg = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (S.innovS_posDef hSg).isUnit)

/-- The measurement update is symmetric: `MΣ = (MΣ)ᵀ`. -/
lemma measM_mul_isHermitian (hSg : Sg.PosSemidef) :
    (S.measM Sg * Sg).IsHermitian := by
  have hinnovS_symm : (S.innovS Sg)ᵀ = S.innovS Sg :=
    (S.innovS_posDef hSg).1.transpose_eq_self
  have hinnovS_inv_symm : ((S.innovS Sg)⁻¹)ᵀ = (S.innovS Sg)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hinnovS_symm]
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  have hSgt : Sgᵀ = Sg := hSg.1.transpose_eq_self
  unfold measM
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.transpose_sub, hSgt]
  congr 1
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hSgt,
    hinnovS_inv_symm]
  simp only [Matrix.mul_assoc]

/-- The measurement update stays PSD:
`MΣ = Σ − ΣCᵀS⁻¹CΣ ⪰ 0` (by the completed-square decomposition, no
Schur complements needed). -/
lemma measM_mul_posSemidef (hSg : Sg.PosSemidef) :
    (S.measM Sg * Sg).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (S.measM_mul_isHermitian hSg) fun x => ?_
  rw [star_trivial]
  have hSgt : Sgᵀ = Sg := hSg.1.transpose_eq_self
  -- innovation direction `r` and shifted innovation `y = S⁻¹ r`
  set r : Fin p → ℝ := S.C *ᵥ (Sg *ᵥ x) with hr
  set y : Fin p → ℝ := (S.innovS Sg)⁻¹ *ᵥ r with hy
  -- stage: express `x·(MΣ·x)` as the sum of two nonnegative quadratic forms
  have hdecomp : x ⬝ᵥ ((S.measM Sg * Sg) *ᵥ x)
      = quadForm Sg (x - S.Cᵀ *ᵥ y) + quadForm S.Rcov y := by
    -- direct expansion of `M·Σ = Σ − ΣCᵀS⁻¹CΣ`
    have hxMSigx : x ⬝ᵥ ((S.measM Sg * Sg) *ᵥ x)
        = quadForm Sg x - r ⬝ᵥ y := by
      unfold measM quadForm
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec,
        dotProduct_sub]
      congr 1
      rw [hy, hr]
      simp only [← Matrix.mulVec_mulVec]
      rw [dotProduct_mulVec_eq, hSgt, dotProduct_mulVec_eq,
        Matrix.transpose_transpose]
    -- shift-by-`Cᵀy` expansion of `quadForm Σ`
    have hshift_quad_Sg : quadForm Sg (x - S.Cᵀ *ᵥ y)
        = quadForm Sg x - 2 * (r ⬝ᵥ y)
          + quadForm (S.C * Sg * S.Cᵀ) y := by
      have hshift : x - S.Cᵀ *ᵥ y = x + (-1 : ℝ) • (S.Cᵀ *ᵥ y) := by
        module
      rw [hshift, quadForm_add_of_isHermitian hSg.1, quadForm_smul]
      have hcross : x ⬝ᵥ (Sg *ᵥ ((-1 : ℝ) • (S.Cᵀ *ᵥ y)))
          = -(r ⬝ᵥ y) := by
        rw [Matrix.mulVec_smul, dotProduct_smul, hr]
        have hxSigCty : x ⬝ᵥ (Sg *ᵥ (S.Cᵀ *ᵥ y))
            = (S.C *ᵥ (Sg *ᵥ x)) ⬝ᵥ y := by
          rw [dotProduct_mulVec_eq, hSgt, dotProduct_mulVec_eq,
            Matrix.transpose_transpose]
        rw [hxSigCty]
        simp
      rw [hcross]
      have hquad_CtY : quadForm Sg (S.Cᵀ *ᵥ y)
          = quadForm (S.C * Sg * S.Cᵀ) y := by
        rw [quadForm_mulVec, Matrix.transpose_transpose]
      rw [hquad_CtY]
      ring
    -- `(CΣCᵀ + R)` evaluated at `y` equals the pairing `r·y`
    have hquad_innov : quadForm (S.C * Sg * S.Cᵀ) y + quadForm S.Rcov y
        = r ⬝ᵥ y := by
      have hquad_S_split : quadForm (S.C * Sg * S.Cᵀ) y + quadForm S.Rcov y
          = quadForm (S.innovS Sg) y := by
        unfold quadForm innovS
        rw [Matrix.add_mulVec, dotProduct_add]
      rw [hquad_S_split]
      unfold quadForm
      have hSy_eq_r : S.innovS Sg *ᵥ y = r := by
        rw [hy, Matrix.mulVec_mulVec, S.innovS_mul_inv hSg,
          Matrix.one_mulVec]
      rw [hSy_eq_r, dotProduct_comm]
    linarith [hxMSigx, hshift_quad_Sg, hquad_innov]
  rw [hdecomp]
  exact add_nonneg (hSg.quadForm_nonneg _)
    (S.Rcov_posDef.posSemidef.quadForm_nonneg _)

/-- The covariance step preserves positive semidefiniteness. -/
lemma dreStep_posSemidef (hSg : Sg.PosSemidef) :
    (S.dreStep Sg).PosSemidef := by
  unfold dreStep
  have hA_MSig_At : (S.A * (S.measM Sg * Sg) * S.Aᵀ).PosSemidef :=
    real_mul_mul_transpose_posSemidef S.A (S.measM_mul_posSemidef hSg)
  have hGQGt : (S.G * S.Qcov * S.Gᵀ).PosSemidef :=
    real_mul_mul_transpose_posSemidef S.G S.Qcov_posDef.posSemidef
  exact hA_MSig_At.add hGQGt

/-- `MΣ` is the image parameterization of `Σ`, vector form. -/
lemma measM_mul_key_vec (hSg : Sg.PosSemidef) (u : Fin n → ℝ) :
    (S.measM Sg * Sg) *ᵥ ((1 + S.Cᵀ * S.Ri * (S.C * Sg)) *ᵥ u)
      = Sg *ᵥ u := by
  -- The matrix identity `M·Σ·(I + CᵀR⁻¹CΣ) = Σ` (image parameterization).
  have measM_mul_key :
      S.measM Sg * Sg * (1 + S.Cᵀ * S.Ri * (S.C * Sg)) = Sg := by
    -- key bracket: `R⁻¹ − S⁻¹ − S⁻¹·CΣCᵀ·R⁻¹ = 0`
    have hbracket_zero : S.Ri - (S.innovS Sg)⁻¹
        - (S.innovS Sg)⁻¹ * (S.C * Sg * S.Cᵀ) * S.Ri = 0 := by
      have hSRi : (1 : Matrix (Fin p) (Fin p) ℝ)
          + S.C * Sg * S.Cᵀ * S.Ri = S.innovS Sg * S.Ri := by
        unfold innovS
        rw [Matrix.add_mul, S.Rcov_mul_Ri]
        abel
      calc S.Ri - (S.innovS Sg)⁻¹
            - (S.innovS Sg)⁻¹ * (S.C * Sg * S.Cᵀ) * S.Ri
          = S.Ri - (S.innovS Sg)⁻¹
              * (1 + S.C * Sg * S.Cᵀ * S.Ri) := by
            rw [Matrix.mul_add, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
            abel
        _ = S.Ri - (S.innovS Sg)⁻¹ * (S.innovS Sg * S.Ri) := by
            rw [hSRi]
        _ = 0 := by
            rw [← Matrix.mul_assoc, S.innovS_inv_mul hSg, Matrix.one_mul,
              sub_self]
    -- expand `M·Σ·(...) − Σ` as a product with the bracket factor
    have hexpand : S.measM Sg * Sg * (1 + S.Cᵀ * S.Ri * (S.C * Sg)) - Sg
        = Sg * S.Cᵀ * (S.Ri - (S.innovS Sg)⁻¹
            - (S.innovS Sg)⁻¹ * (S.C * Sg * S.Cᵀ) * S.Ri)
          * (S.C * Sg) := by
      unfold measM
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
         Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
      abel
    rw [hbracket_zero, Matrix.mul_zero, Matrix.zero_mul] at hexpand
    exact sub_eq_zero.mp hexpand
  rw [Matrix.mulVec_mulVec, measM_mul_key]

/-- **The support-aware measurement square** (`eq:meas-square`,
image-parameterized): with `ξ = e + Σz` and
`u = z + CᵀS⁻¹Ce`, prior-plus-output energy at `ξ` splits into the
innovation cost at the center and the post-measurement energy of `u`. -/
theorem meas_square (hSg : Sg.PosSemidef) (z e : Fin n → ℝ) :
    quadForm Sg z + quadForm S.Ri (S.C *ᵥ e + S.C *ᵥ (Sg *ᵥ z))
      = quadForm (S.innovS Sg)⁻¹ (S.C *ᵥ e)
        + (quadForm Sg
            (z + S.Cᵀ *ᵥ ((S.innovS Sg)⁻¹ *ᵥ (S.C *ᵥ e)))
          + quadForm S.Ri (S.C *ᵥ (Sg *ᵥ
              (z + S.Cᵀ *ᵥ ((S.innovS Sg)⁻¹ *ᵥ (S.C *ᵥ e)))))) := by
  have C_mul_Sig_mul_Ct : S.C * Sg * S.Cᵀ = S.innovS Sg - S.Rcov := by
    unfold innovS
    abel
  have hSgt : Sgᵀ = Sg := hSg.1.transpose_eq_self
  set c : Fin p → ℝ := S.C *ᵥ e
  set sv : Fin p → ℝ := (S.innovS Sg)⁻¹ *ᵥ c with hsv
  set g : Fin n → ℝ := S.Cᵀ *ᵥ sv with hg
  set P : Fin p → ℝ := S.C *ᵥ (Sg *ᵥ z) with hP
  -- `CΣg = c − R·s`
  have hCSg_eq : S.C *ᵥ (Sg *ᵥ g) = c - S.Rcov *ᵥ sv := by
    rw [hg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      C_mul_Sig_mul_Ct, Matrix.sub_mulVec, hsv,
      Matrix.mulVec_mulVec, S.innovS_mul_inv hSg, Matrix.one_mulVec]
  -- `g'Σg = s⬝c − s'Rs`
  have hquad_Sg_g : quadForm Sg g = sv ⬝ᵥ c - quadForm S.Rcov sv := by
    unfold quadForm
    have hg_Sig_g_via_sv : g ⬝ᵥ (Sg *ᵥ g) = sv ⬝ᵥ (S.C *ᵥ (Sg *ᵥ g)) := by
      rw [hg]
      rw [mulVec_dotProduct_eq, Matrix.transpose_transpose]
    rw [hg_Sig_g_via_sv, hCSg_eq, dotProduct_sub]
  -- innovation cost
  have hinnov_cost : quadForm (S.innovS Sg)⁻¹ c = c ⬝ᵥ sv := rfl
  -- cross term `z·Σg = P·s`
  have hcross_zSg_g : z ⬝ᵥ (Sg *ᵥ g) = P ⬝ᵥ sv := by
    rw [hg, dotProduct_mulVec_eq, hSgt, dotProduct_mulVec_eq,
      Matrix.transpose_transpose, hP]
  -- stage: expand the updated prior energy `quadForm Σ (z + g)`
  have hu : Sg *ᵥ (z + g) = Sg *ᵥ z + Sg *ᵥ g := Matrix.mulVec_add _ _ _
  have hexp_prior : quadForm Sg (z + g)
      = quadForm Sg z + 2 * (P ⬝ᵥ sv) + (sv ⬝ᵥ c - quadForm S.Rcov sv) := by
    rw [quadForm_add_of_isHermitian hSg.1, hcross_zSg_g, hquad_Sg_g]
  -- stage: expand the updated measurement energy `quadForm R⁻¹ (C·Σ·(z + g))`
  have hCu : S.C *ᵥ (Sg *ᵥ (z + g)) = P + (c - S.Rcov *ᵥ sv) := by
    rw [hu, Matrix.mulVec_add, hCSg_eq, hP]
  have hexp_meas : quadForm S.Ri (S.C *ᵥ (Sg *ᵥ (z + g)))
      = quadForm S.Ri (P + c) - 2 * ((P + c) ⬝ᵥ sv)
        + quadForm S.Rcov sv := by
    rw [hCu]
    have hshift : P + (c - S.Rcov *ᵥ sv)
        = (P + c) + (-1 : ℝ) • (S.Rcov *ᵥ sv) := by module
    rw [hshift, quadForm_add_of_isHermitian S.hRi.1, quadForm_smul]
    have hcross : (P + c) ⬝ᵥ (S.Ri *ᵥ ((-1 : ℝ) • (S.Rcov *ᵥ sv)))
        = -((P + c) ⬝ᵥ sv) := by
      rw [Matrix.mulVec_smul, dotProduct_smul]
      have hRi_Rcov_sv : S.Ri *ᵥ (S.Rcov *ᵥ sv) = sv := by
        rw [Matrix.mulVec_mulVec, S.Ri_mul_Rcov, Matrix.one_mulVec]
      rw [hRi_Rcov_sv]
      simp
    have hquad_Ri_Rcov_sv : quadForm S.Ri (S.Rcov *ᵥ sv) = quadForm S.Rcov sv := by
      rw [quadForm_mulVec]
      congr 1
      rw [show S.Rcovᵀ = S.Rcov from S.Rcov_posDef.1.transpose_eq_self,
        Matrix.mul_assoc, S.Ri_mul_Rcov, Matrix.mul_one]
    rw [hcross, hquad_Ri_Rcov_sv]
    ring
  -- stage: assemble the split
  have hLHS_comm : quadForm S.Ri (c + P) = quadForm S.Ri (P + c) := by
    rw [add_comm]
  rw [hinnov_cost, hexp_prior, hexp_meas, hLHS_comm]
  have hfinal : (P + c) ⬝ᵥ sv = P ⬝ᵥ sv + c ⬝ᵥ sv := add_dotProduct _ _ _
  have hcs : c ⬝ᵥ sv = sv ⬝ᵥ c := dotProduct_comm _ _
  rw [hP] at hfinal ⊢
  linarith [hfinal, hcs]

end PSD

/-! ### The covariance iterates and the filter-error transition -/

/-- The DRE iterates from `Σ₀` (`eq:dre`). -/
noncomputable def dre : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => S.Sig0
  | k + 1 => S.dreStep (dre k)

lemma dre_succ (k : ℕ) : S.dre (k + 1) = S.dreStep (S.dre k) := rfl

/-- The covariance iterates are well defined (`Σ(k) ⪰ 0`). -/
lemma dre_posSemidef : ∀ k, (S.dre k).PosSemidef
  | 0 => S.hSig0
  | k + 1 => S.dreStep_posSemidef (dre_posSemidef k)

/-- The filter-error transition products `M(k)` (`eq:Mk`):
`M(k) = (A − L(k−1)C)···(A − L(0)C)`. -/
@[blueprint "def:Mk"
  (title := "The filter error transition $M(k)$")
  (latexEnv := "definition")
  (statement := /-- The filter error transition $M(k) = (A - L(k-1)C)\cdots(A - L(0)C)$ of the
    time-varying Kalman filter, so that the filter error is $\ehat(k) = M(k)\ehat(0)$. -/)]
noncomputable def kfErrTrans : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | k + 1 => S.errF (S.dre k) * kfErrTrans k

@[simp]
lemma kfErrTrans_zero : S.kfErrTrans 0 = 1 := rfl

lemma kfErrTrans_succ (k : ℕ) :
    S.kfErrTrans (k + 1) = S.errF (S.dre k) * S.kfErrTrans k := rfl

end GeneralSystem

end Estimation
