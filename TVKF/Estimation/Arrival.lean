import TVKF.Estimation.KalmanFilter
import TVKF.Estimation.QFunction
import Architect

/-!
# The arrival-cost recursion and `lem:semiPT`

The support-constrained arrival cost of the full-information problem
(`lem:arrival` of the gas-lyap draft): at every horizon the terminally
constrained problem is feasible exactly on an affine set centered at
the Kalman-filter error iterate with the DRE covariance, and its value
is the accumulated innovation cost plus the covariance-weighted
displacement — all image-parameterized, with no pseudoinverses. The
corollaries are `lem:semiPT` in nominal-error form
(`e*(T|T) = M(T)a`), the innovations decomposition of the value, and
`prop:tvkf` restated for the Kalman filter.
-/

namespace Estimation

open Matrix LinearSystems

namespace GeneralSystem

variable {n m p : ℕ} (S : GeneralSystem n m p)

/-! ### The arrival objects -/

/-- Costs of feasible decisions steering the error to `ξ` at `T`. -/
def arrSet (a : Fin n → ℝ) (T : ℕ) (ξ : Fin n → ℝ) : Set ℝ :=
  {c | ∃ e₀ ω, S.Feasible a e₀ ∧ S.glq.traj e₀ ω T = ξ
    ∧ c = S.gCost a e₀ ω T}

/-- The arrival center: the Kalman-filter error iterate. -/
noncomputable def arrC (a : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => a
  | T + 1 => S.errF (S.dre T) *ᵥ arrC a T

/-- The accumulated innovation cost (with the paper's `½`). -/
noncomputable def arrV (a : Fin n → ℝ) : ℕ → ℝ
  | 0 => 0
  | T + 1 => arrV a T
      + (1 / 2) * quadForm (S.innovS (S.dre T))⁻¹ (S.C *ᵥ S.arrC a T)

@[simp] lemma arrC_zero (a : Fin n → ℝ) : S.arrC a 0 = a := rfl

private lemma arrC_succ (a : Fin n → ℝ) (T : ℕ) :
    S.arrC a (T + 1) = S.errF (S.dre T) *ᵥ S.arrC a T := rfl

@[simp] lemma arrV_zero (a : Fin n → ℝ) : S.arrV a 0 = 0 := rfl

private lemma arrV_succ (a : Fin n → ℝ) (T : ℕ) :
    S.arrV a (T + 1) = S.arrV a T
      + (1 / 2) * quadForm (S.innovS (S.dre T))⁻¹ (S.C *ᵥ S.arrC a T) := rfl

/-! ### The one-step pushforward -/

section OneStep

variable {Sg : Matrix (Fin n) (Fin n) ℝ}

/-- The successor covariance splits the quadratic blockwise. -/
private lemma quadForm_dreStep (w : Fin n → ℝ) :
    quadForm (S.dreStep Sg) w
      = quadForm (S.measM Sg * Sg) (S.Aᵀ *ᵥ w)
        + quadForm S.Qcov (S.Gᵀ *ᵥ w) := by
  -- push each block-quadratic through its transport to the outer `w`
  have hmeas_conj : quadForm (S.measM Sg * Sg) (S.Aᵀ *ᵥ w)
      = quadForm (S.A * (S.measM Sg * Sg) * S.Aᵀ) w := by
    rw [quadForm_mulVec, Matrix.transpose_transpose]
  have hproc_conj : quadForm S.Qcov (S.Gᵀ *ᵥ w)
      = quadForm (S.G * S.Qcov * S.Gᵀ) w := by
    rw [quadForm_mulVec, Matrix.transpose_transpose]
  rw [hmeas_conj, hproc_conj]
  unfold dreStep quadForm
  rw [Matrix.add_mulVec, dotProduct_add]

/-- `Qi`-energy of a `Qcov`-image. -/
private lemma quadForm_Qi_Qcov (x : Fin m → ℝ) :
    quadForm S.Qi (S.Qcov *ᵥ x) = quadForm S.Qcov x := by
  rw [quadForm_mulVec]
  congr 1
  rw [show S.Qcovᵀ = S.Qcov from S.Qcov_posDef.1.transpose_eq_self,
    Matrix.mul_assoc, S.Qi_mul_Qcov, Matrix.mul_one]

/-- **Pushforward lower bound** (completion of squares with the
explicit multiplier): any decomposition of a successor displacement
costs at least its `Σ⁺`-energy. -/
private lemma pushforward_lower (hSg : Sg.PosSemidef) (v : Fin n → ℝ)
    (ω : Fin m → ℝ) (w : Fin n → ℝ)
    (hcon : S.A *ᵥ ((S.measM Sg * Sg) *ᵥ v) - S.G *ᵥ ω
      = S.dreStep Sg *ᵥ w) :
    quadForm (S.dreStep Sg) w
      ≤ quadForm (S.measM Sg * Sg) v + quadForm S.Qi ω := by
  have hMH := S.measM_mul_isHermitian hSg
  -- stage: expand the completed measurement square (v - Aᵀw)ᵀ MΣ (v - Aᵀw)
  have hmeas_completed : quadForm (S.measM Sg * Sg) (v - S.Aᵀ *ᵥ w)
      = quadForm (S.measM Sg * Sg) v
        - 2 * (v ⬝ᵥ ((S.measM Sg * Sg) *ᵥ (S.Aᵀ *ᵥ w)))
        + quadForm (S.measM Sg * Sg) (S.Aᵀ *ᵥ w) := by
    have hsub_as_smul : v - S.Aᵀ *ᵥ w = v + (-1 : ℝ) • (S.Aᵀ *ᵥ w) := by module
    rw [hsub_as_smul, quadForm_add_of_isHermitian hMH, quadForm_smul]
    have hcross_sign : v ⬝ᵥ ((S.measM Sg * Sg) *ᵥ ((-1 : ℝ) • (S.Aᵀ *ᵥ w)))
        = -(v ⬝ᵥ ((S.measM Sg * Sg) *ᵥ (S.Aᵀ *ᵥ w))) := by
      rw [Matrix.mulVec_smul, dotProduct_smul]
      simp
    rw [hcross_sign]
    ring
  -- stage: expand the completed process square (ω + Qcov·Gᵀw)ᵀ Qi (...)
  have hproc_completed : quadForm S.Qi (ω + S.Qcov *ᵥ (S.Gᵀ *ᵥ w))
      = quadForm S.Qi ω + 2 * (ω ⬝ᵥ (S.Gᵀ *ᵥ w))
        + quadForm S.Qcov (S.Gᵀ *ᵥ w) := by
    rw [quadForm_add_of_isHermitian S.hQi.1]
    have hQi_Qcov_reduce : ω ⬝ᵥ (S.Qi *ᵥ (S.Qcov *ᵥ (S.Gᵀ *ᵥ w)))
        = ω ⬝ᵥ (S.Gᵀ *ᵥ w) := by
      rw [Matrix.mulVec_mulVec, S.Qi_mul_Qcov, Matrix.one_mulVec]
    rw [hQi_Qcov_reduce, S.quadForm_Qi_Qcov]
  -- stage: transpose the two cross terms into pairings against `w`
  have hmeas_pairing : v ⬝ᵥ ((S.measM Sg * Sg) *ᵥ (S.Aᵀ *ᵥ w))
      = w ⬝ᵥ (S.A *ᵥ ((S.measM Sg * Sg) *ᵥ v)) := by
    rw [dotProduct_mulVec_eq, hMH.transpose_eq_self,
      dotProduct_mulVec_eq, Matrix.transpose_transpose,
      dotProduct_comm]
  have hproc_pairing : ω ⬝ᵥ (S.Gᵀ *ᵥ w) = w ⬝ᵥ (S.G *ᵥ ω) := by
    rw [dotProduct_mulVec_eq, Matrix.transpose_transpose,
      dotProduct_comm]
  -- stage: the completed squares are nonnegative
  have hmeas_sq_nonneg : 0 ≤ quadForm (S.measM Sg * Sg) (v - S.Aᵀ *ᵥ w) :=
    (S.measM_mul_posSemidef hSg).quadForm_nonneg _
  have hproc_sq_nonneg : 0 ≤ quadForm S.Qi (ω + S.Qcov *ᵥ (S.Gᵀ *ᵥ w)) :=
    S.hQi.posSemidef.quadForm_nonneg _
  -- stage: pair the constraint against `w` to recover the Σ⁺-energy
  have hconstraint_pair : w ⬝ᵥ (S.A *ᵥ ((S.measM Sg * Sg) *ᵥ v))
      - w ⬝ᵥ (S.G *ᵥ ω) = quadForm (S.dreStep Sg) w := by
    rw [← dotProduct_sub, hcon]
    rfl
  have hdre_split := S.quadForm_dreStep (Sg := Sg) w
  rw [hmeas_pairing] at hmeas_completed
  rw [hproc_pairing] at hproc_completed
  linarith

/-- **Pushforward image**: successor displacements land in the range of
the successor covariance. -/
private lemma pushforward_mem_range (hSg : Sg.PosSemidef) (v : Fin n → ℝ)
    (ω : Fin m → ℝ) :
    ∃ w, S.A *ᵥ ((S.measM Sg * Sg) *ᵥ v) - S.G *ᵥ ω
      = S.dreStep Sg *ᵥ w := by
  -- reduce range-membership of a psd matrix to orthogonality with its kernel
  have hker_char := mem_range_iff_forall_ker (S.dreStep_posSemidef hSg)
    (S.A *ᵥ ((S.measM Sg * Sg) *ᵥ v) - S.G *ᵥ ω)
  rw [hker_char]
  intro q hq
  -- stage: a kernel vector of `Σ⁺` has zero Σ⁺-energy, so both blocks vanish
  have hquad_zero : quadForm (S.dreStep Sg) q = 0 := by
    unfold quadForm
    rw [hq, dotProduct_zero]
  rw [S.quadForm_dreStep] at hquad_zero
  have hmeas_nonneg : (0:ℝ) ≤ quadForm (S.measM Sg * Sg) (S.Aᵀ *ᵥ q) :=
    (S.measM_mul_posSemidef hSg).quadForm_nonneg _
  have hproc_nonneg : (0:ℝ) ≤ quadForm S.Qcov (S.Gᵀ *ᵥ q) :=
    S.Qcov_posDef.posSemidef.quadForm_nonneg _
  have hmeas_zero : quadForm (S.measM Sg * Sg) (S.Aᵀ *ᵥ q) = 0 := by
    linarith
  have hproc_zero : quadForm S.Qcov (S.Gᵀ *ᵥ q) = 0 := by
    linarith
  -- stage: recover the vanishing of `MΣ·Aᵀq` and `Gᵀq`
  have hMSg_At_q_zero := (S.measM_mul_posSemidef
    hSg).mulVec_eq_zero_of_quadForm_eq_zero hmeas_zero
  have hGt_q_zero : S.Gᵀ *ᵥ q = 0 := by
    by_contra hne
    exact absurd hproc_zero (ne_of_gt (S.Qcov_posDef.quadForm_pos hne))
  -- stage: transpose the pairings; both terms of the displacement collapse
  rw [dotProduct_sub]
  have hq_dot_meas : q ⬝ᵥ (S.A *ᵥ ((S.measM Sg * Sg) *ᵥ v)) = 0 := by
    rw [dotProduct_mulVec_eq]
    rw [dotProduct_mulVec_eq,
      (S.measM_mul_isHermitian hSg).transpose_eq_self, hMSg_At_q_zero,
      zero_dotProduct]
  have hq_dot_G : q ⬝ᵥ (S.G *ᵥ ω) = 0 := by
    rw [dotProduct_mulVec_eq, hGt_q_zero, zero_dotProduct]
  rw [hq_dot_meas, hq_dot_G, sub_zero]

end OneStep

/-! ### One-step helpers -/

section StepHelpers

variable {Sg : Matrix (Fin n) (Fin n) ℝ}

/-- The update coordinate of a supported point. -/
private noncomputable def updCoord (Sg : Matrix (Fin n) (Fin n) ℝ)
    (z e : Fin n → ℝ) : Fin n → ℝ :=
  (1 + S.Cᵀ * S.Ri * (S.C * Sg))
    *ᵥ (z + S.Cᵀ *ᵥ ((S.innovS Sg)⁻¹ *ᵥ (S.C *ᵥ e)))

/-- One-step energy: prior-plus-output cost in update coordinates. -/
private lemma one_step_energy (hSg : Sg.PosSemidef) (z e : Fin n → ℝ) :
    quadForm Sg z + quadForm S.Ri (S.C *ᵥ (e + Sg *ᵥ z))
      = quadForm (S.innovS Sg)⁻¹ (S.C *ᵥ e)
        + quadForm (S.measM Sg * Sg) (S.updCoord Sg z e) := by
  -- expand the resolvent-conjugated quadratic in `MΣ` as `Σ`-energy plus output cost
  have quadForm_measM_resolvent : ∀ (hSg : Sg.PosSemidef) (u : Fin n → ℝ),
      quadForm (S.measM Sg * Sg) ((1 + S.Cᵀ * S.Ri * (S.C * Sg)) *ᵥ u)
        = quadForm Sg u + quadForm S.Ri (S.C *ᵥ (Sg *ᵥ u)) := by
    intro hSg u
    unfold quadForm
    rw [S.measM_mul_key_vec hSg]
    have hbilinear_split : ((1 + S.Cᵀ * S.Ri * (S.C * Sg)) *ᵥ u) ⬝ᵥ (Sg *ᵥ u)
        = u ⬝ᵥ (Sg *ᵥ u)
          + (S.Cᵀ * S.Ri * (S.C * Sg)) *ᵥ u ⬝ᵥ (Sg *ᵥ u) := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, add_dotProduct]
    rw [hbilinear_split]
    congr 1
    have hsplit : (S.Cᵀ * S.Ri * (S.C * Sg)) *ᵥ u
        = S.Cᵀ *ᵥ (S.Ri *ᵥ (S.C *ᵥ (Sg *ᵥ u))) := by
      simp only [← Matrix.mulVec_mulVec]
    rw [hsplit, mulVec_dotProduct_eq, Matrix.transpose_transpose,
      dotProduct_comm]
  have houtput_split : S.C *ᵥ (e + Sg *ᵥ z) = S.C *ᵥ e + S.C *ᵥ (Sg *ᵥ z) := by
    rw [Matrix.mulVec_add]
  rw [houtput_split, S.meas_square hSg z e]
  congr 1
  unfold updCoord
  rw [quadForm_measM_resolvent hSg]

/-- The displacement identity: a supported point moves under the
dynamics to the recentered image plus an `MΣ`-image displacement. -/
private lemma displacement (hSg : Sg.PosSemidef) (z e : Fin n → ℝ) :
    S.A *ᵥ (e + Sg *ᵥ z) - S.errF Sg *ᵥ e
      = S.A *ᵥ ((S.measM Sg * Sg) *ᵥ S.updCoord Sg z e) := by
  have measM_recenter : ∀ (e : Fin n → ℝ),
      e - S.measM Sg *ᵥ e = Sg *ᵥ (S.Cᵀ *ᵥ ((S.innovS Sg)⁻¹ *ᵥ (S.C *ᵥ e))) := by
    intro e
    unfold measM
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    simp only [← Matrix.mulVec_mulVec]
    module
  have errF_eq_A_mul_measM : S.errF Sg = S.A * S.measM Sg := by
    unfold errF measM kfGain
    rw [Matrix.mul_sub, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have hupd_key : (S.measM Sg * Sg) *ᵥ S.updCoord Sg z e
      = Sg *ᵥ (z + S.Cᵀ *ᵥ ((S.innovS Sg)⁻¹ *ᵥ (S.C *ᵥ e))) := by
    unfold updCoord
    exact S.measM_mul_key_vec hSg _
  rw [hupd_key, errF_eq_A_mul_measM, ← Matrix.mulVec_mulVec]
  rw [show Sg *ᵥ (z + S.Cᵀ *ᵥ ((S.innovS Sg)⁻¹ *ᵥ (S.C *ᵥ e)))
      = Sg *ᵥ z + (e - S.measM Sg *ᵥ e) from by
    rw [measM_recenter, Matrix.mulVec_add]]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub]
  module

/-- Witness algebra: the update coordinate of the arrival witness is
`Aᵀw`. -/
private lemma updCoord_witness (hSg : Sg.PosSemidef) (e w : Fin n → ℝ) :
    S.updCoord Sg
      ((S.measM Sg)ᵀ *ᵥ (S.Aᵀ *ᵥ w)
        - S.Cᵀ *ᵥ ((S.innovS Sg)⁻¹ *ᵥ (S.C *ᵥ e))) e
      = S.Aᵀ *ᵥ w := by
  have measM_mul_gain :
      S.measM Sg * Sg * (S.Cᵀ * S.Ri) = Sg * S.Cᵀ * (S.innovS Sg)⁻¹ := by
    have hbr : S.Ri - (S.innovS Sg)⁻¹ * (S.C * Sg * S.Cᵀ) * S.Ri
        = (S.innovS Sg)⁻¹ := by
      have hCSgCt_Ri : S.C * Sg * S.Cᵀ * S.Ri = S.innovS Sg * S.Ri - 1 := by
        unfold innovS
        rw [Matrix.add_mul, S.Rcov_mul_Ri]
        abel
      rw [Matrix.mul_assoc ((S.innovS Sg)⁻¹) _ S.Ri]
      rw [show S.C * Sg * S.Cᵀ * S.Ri = S.innovS Sg * S.Ri - 1 from hCSgCt_Ri]
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, S.innovS_inv_mul hSg,
        Matrix.one_mul, Matrix.mul_one]
      abel
    have hexpand : S.measM Sg * Sg * (S.Cᵀ * S.Ri)
        = Sg * S.Cᵀ * (S.Ri - (S.innovS Sg)⁻¹ * (S.C * Sg * S.Cᵀ) * S.Ri) := by
      unfold measM
      simp only [Matrix.mul_sub, Matrix.sub_mul,
        Matrix.one_mul, Matrix.mul_assoc]
    rw [hexpand, hbr]
  have measM_mul_resolvent :
      S.measM Sg * (1 + Sg * (S.Cᵀ * S.Ri * S.C)) = 1 := by
    have hgain := measM_mul_gain
    have hMSg_reassoc : S.measM Sg * (Sg * (S.Cᵀ * S.Ri * S.C))
        = Sg * S.Cᵀ * (S.innovS Sg)⁻¹ * S.C := by
      calc S.measM Sg * (Sg * (S.Cᵀ * S.Ri * S.C))
          = S.measM Sg * Sg * (S.Cᵀ * S.Ri) * S.C := by
            simp only [Matrix.mul_assoc]
        _ = Sg * S.Cᵀ * (S.innovS Sg)⁻¹ * S.C := by rw [hgain]
    rw [Matrix.mul_add, Matrix.mul_one, hMSg_reassoc]
    unfold measM
    abel
  have resolvent_mul_measM_transpose :
      (1 + S.Cᵀ * S.Ri * S.C * Sg) * (S.measM Sg)ᵀ = 1 := by
    have htrans := congrArg Matrix.transpose measM_mul_resolvent
    rw [Matrix.transpose_mul, Matrix.transpose_one] at htrans
    have hresolvent_tr : (1 + Sg * (S.Cᵀ * S.Ri * S.C))ᵀ
        = 1 + S.Cᵀ * S.Ri * S.C * Sg := by
      rw [Matrix.transpose_add, Matrix.transpose_one]
      congr 1
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
        hSg.1.transpose_eq_self,
        S.hRi.1.transpose_eq_self]
      simp only [Matrix.mul_assoc]
    rw [hresolvent_tr] at htrans
    exact htrans
  unfold updCoord
  -- stage: the added output correction cancels the subtracted one
  rw [show (S.measM Sg)ᵀ *ᵥ (S.Aᵀ *ᵥ w)
      - S.Cᵀ *ᵥ ((S.innovS Sg)⁻¹ *ᵥ (S.C *ᵥ e))
      + S.Cᵀ *ᵥ ((S.innovS Sg)⁻¹ *ᵥ (S.C *ᵥ e))
      = (S.measM Sg)ᵀ *ᵥ (S.Aᵀ *ᵥ w) from by module]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  -- stage: the resolvent factor inverts `(measM Sg)ᵀ`
  have hresolvent_inv : (1 + S.Cᵀ * S.Ri * (S.C * Sg)) * (S.measM Sg)ᵀ = 1 := by
    have hraw := resolvent_mul_measM_transpose
    rwa [show S.Cᵀ * S.Ri * S.C * Sg = S.Cᵀ * S.Ri * (S.C * Sg) from
      Matrix.mul_assoc _ _ _] at hraw
  rw [hresolvent_inv, Matrix.one_mul]

/-- The stage-cost split of the horizon-extended objective. -/
private lemma gCost_succ_split (a e₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ)
    (T : ℕ) :
    S.gCost a e₀ ω (T + 1)
      = S.gCost a e₀ ω T
        + (1 / 2) * (quadForm S.Qi (ω T)
          + quadForm S.Ri (S.C *ᵥ S.glq.traj e₀ ω T)) := by
  unfold gCost LQSystem.cost
  rw [Finset.sum_range_succ]
  -- the LQ stage-cost weights identify with the estimation weights (Qs≙Ri, Ru≙Qi)
  have hQs_eq_Ri : quadForm S.glq.Qs (S.glq.traj e₀ ω T)
      = quadForm S.Ri (S.C *ᵥ S.glq.traj e₀ ω T) := S.quadForm_glq_Qs _
  have hRu_eq_Qi : quadForm S.glq.Ru (ω T) = quadForm S.Qi (ω T) := rfl
  rw [hQs_eq_Ri, hRu_eq_Qi]
  ring

/-- The trajectory step in error form. -/
private lemma traj_succ_glq (e₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ) (T : ℕ) :
    S.glq.traj e₀ ω (T + 1)
      = S.A *ᵥ S.glq.traj e₀ ω T - S.G *ᵥ ω T := by
  rw [LQSystem.traj_succ, glq_A_eq, glq_B_eq, Matrix.neg_mulVec]
  module

end StepHelpers

/-! ### The arrival recursion (`lem:arrival`) -/

/-- **`lem:arrival`**: at every horizon, the terminally constrained
full-information problem is feasible exactly on the affine set
`arrC + im(dre T)`, and on it the least cost is the accumulated
innovation cost plus the covariance-weighted displacement — the
support-constrained arrival recursion whose center update is the
Kalman filter. -/
@[blueprint "lem:arrival"
  (title := "Arrival-cost recursion")
  (latexEnv := "lemma")
  (statement := /-- At every horizon the terminally constrained full-information problem is feasible
    exactly on the affine set centred at the Kalman-filter error iterate with the DRE covariance,
    and the least cost is the accumulated innovation cost plus the covariance-weighted
    displacement. -/)]
theorem arrival (a : Fin n → ℝ) : ∀ T : ℕ,
    (∀ z, IsLeast (S.arrSet a T (S.arrC a T + S.dre T *ᵥ z))
      (S.arrV a T + (1 / 2) * quadForm (S.dre T) z))
    ∧ (∀ ξ, (S.arrSet a T ξ).Nonempty
        → ∃ z, ξ = S.arrC a T + S.dre T *ᵥ z) := by
  have dreStep_mulVec : ∀ {Sg : Matrix (Fin n) (Fin n) ℝ} (w : Fin n → ℝ),
      S.dreStep Sg *ᵥ w
        = S.A *ᵥ ((S.measM Sg * Sg) *ᵥ (S.Aᵀ *ᵥ w)) + S.G *ᵥ (S.Qcov *ᵥ (S.Gᵀ *ᵥ w)) := by
    intro Sg w
    unfold dreStep
    rw [Matrix.add_mulVec]
    simp only [← Matrix.mulVec_mulVec]
  intro T
  induction T with
  | zero =>
    constructor
    · intro z
      constructor
      · -- witness: the prior-image `a + Sig0·z` at zero horizon, no noise
        refine ⟨a + S.Sig0 *ᵥ z, fun _ => 0,
          (S.feasible_iff_range a _).mpr ⟨z, by module⟩, rfl, ?_⟩
        unfold gCost priorPen
        rw [show a + S.Sig0 *ᵥ z - a = S.Sig0 *ᵥ z from by module,
          quadForm_symmPinv_image S.hSig0]
        have hcost_zero : S.glq.cost (a + S.Sig0 *ᵥ z) (fun _ => 0) 0 = 0 :=
          S.glq.cost_zero _ _
        rw [hcost_zero]
        change S.arrV a 0 + (1 / 2) * quadForm (S.dre 0) z = _
        rw [arrV_zero]
        change 0 + (1 / 2) * quadForm S.Sig0 z
          = (1 / 2) * quadForm S.Sig0 z + (1 / 2) * 0
        ring
      · -- lower bound at horizon zero: every feasible witness realizes exactly Sig0-energy
        rintro c ⟨e₀, ω, hfeas, htraj, rfl⟩
        have he₀ : e₀ = S.arrC a 0 + S.dre 0 *ᵥ z := htraj
        unfold gCost priorPen
        have hcost_zero : S.glq.cost e₀ ω 0 = 0 := S.glq.cost_zero _ _
        rw [hcost_zero]
        have hprior_disp : e₀ - a = S.Sig0 *ᵥ z := by
          rw [he₀]
          change a + S.Sig0 *ᵥ z - a = S.Sig0 *ᵥ z
          module
        rw [hprior_disp, quadForm_symmPinv_image S.hSig0]
        change S.arrV a 0 + (1 / 2) * quadForm (S.dre 0) z ≤ _
        rw [arrV_zero]
        change 0 + (1 / 2) * quadForm S.Sig0 z
          ≤ (1 / 2) * quadForm S.Sig0 z + (1 / 2) * 0
        ring_nf
        exact le_refl _
    · rintro ξ ⟨c, e₀, ω, hfeas, htraj, hc⟩
      obtain ⟨z, hz⟩ := (S.feasible_iff_range a _).mp hfeas
      refine ⟨z, ?_⟩
      rw [← htraj]
      change e₀ = a + S.Sig0 *ᵥ z
      rw [← hz]
      module
  | succ T ih =>
    obtain ⟨ihLeast, ihSupp⟩ := ih
    have hps := S.dre_posSemidef T
    constructor
    · intro w
      constructor
      · -- membership: extend the horizon-`T` witness
        set zstar : Fin n → ℝ :=
          (S.measM (S.dre T))ᵀ *ᵥ (S.Aᵀ *ᵥ w)
            - S.Cᵀ *ᵥ ((S.innovS (S.dre T))⁻¹
              *ᵥ (S.C *ᵥ S.arrC a T))
        obtain ⟨e₀s, ωs, hfs, htrajs, hcosts⟩ := (ihLeast zstar).1
        set ωT : Fin m → ℝ := -(S.Qcov *ᵥ (S.Gᵀ *ᵥ w)) with hωT
        set ωext : ℕ → Fin m → ℝ :=
          fun j => if j < T then ωs j else ωT with hωext
        have hagree : ∀ j < T, ωext j = ωs j := by
          intro j hj
          rw [hωext]
          simp [hj]
        have htrajT : S.glq.traj e₀s ωext T
            = S.arrC a T + S.dre T *ᵥ zstar := by
          rw [S.glq.traj_congr e₀s hagree, htrajs]
        have hωextT : ωext T = ωT := by
          rw [hωext]
          simp
        refine ⟨e₀s, ωext, hfs, ?_, ?_⟩
        · -- stage: the extended trajectory reaches arrC(T+1) + Σ⁺·w
          rw [S.traj_succ_glq, htrajT, hωextT, hωT]
          have hdisp := S.displacement hps zstar (S.arrC a T)
          rw [S.updCoord_witness hps] at hdisp
          have hA_of_arrC_plus : S.A *ᵥ (S.arrC a T + S.dre T *ᵥ zstar)
              = S.errF (S.dre T) *ᵥ S.arrC a T
                + S.A *ᵥ ((S.measM (S.dre T) * S.dre T)
                  *ᵥ (S.Aᵀ *ᵥ w)) := by
            rw [← hdisp]
            module
          rw [hA_of_arrC_plus, ← arrC_succ,
            S.dre_succ T,
            dreStep_mulVec, Matrix.mulVec_neg]
          module
        · -- the extended cost equals the arrival value
          rw [S.gCost_succ_split]
          have hcc : S.gCost a e₀s ωext T = S.gCost a e₀s ωs T := by
            unfold gCost
            rw [S.glq.cost_congr e₀s hagree]
          rw [hcc, ← hcosts, hωextT, htrajT]
          have hen := S.one_step_energy hps zstar (S.arrC a T)
          rw [S.updCoord_witness hps] at hen
          have hneg : quadForm S.Qi ωT
              = quadForm S.Qcov (S.Gᵀ *ᵥ w) := by
            rw [hωT, show -(S.Qcov *ᵥ (S.Gᵀ *ᵥ w))
                = (-1 : ℝ) • (S.Qcov *ᵥ (S.Gᵀ *ᵥ w)) from by module,
              quadForm_smul, S.quadForm_Qi_Qcov]
            norm_num
          rw [hneg, S.arrV_succ,
            S.dre_succ T,
            S.quadForm_dreStep]
          linarith [hen]
      · -- lower bound through the pushforward
        rintro cval ⟨e₀, ω, hfeas, htraj, rfl⟩
        have hmemT : S.gCost a e₀ ω T
            ∈ S.arrSet a T (S.glq.traj e₀ ω T) :=
          ⟨e₀, ω, hfeas, rfl, rfl⟩
        obtain ⟨zT, hzT⟩ := ihSupp _ ⟨_, hmemT⟩
        have hlow := (ihLeast zT).2 (by rw [← hzT]; exact hmemT)
        have hdisp := S.displacement hps zT (S.arrC a T)
        have hstep := S.traj_succ_glq e₀ ω T
        rw [htraj, hzT] at hstep
        -- hstep : arrC(T+1) + Σ⁺w = A(ct + ΣzT) − Gω(T)
        rw [S.arrC_succ,
          S.dre_succ T] at hstep
        -- stage: rearrange the trajectory step into the pushforward-lower shape
        have hcon : S.A *ᵥ ((S.measM (S.dre T) * S.dre T)
              *ᵥ S.updCoord (S.dre T) zT (S.arrC a T))
            - S.G *ᵥ ω T = S.dreStep (S.dre T) *ᵥ w := by
          rw [← hdisp]
          have hstep_add := sub_eq_iff_eq_add.mp hstep.symm
          rw [hstep_add]
          module
        have hpush := S.pushforward_lower hps _ (ω T) w hcon
        have hen := S.one_step_energy hps zT (S.arrC a T)
        rw [S.gCost_succ_split, hzT]
        rw [S.arrV_succ,
          S.dre_succ T]
        linarith [hen, hpush, hlow]
    · -- support at `T+1`
      rintro ξp ⟨cval, e₀, ω, hfeas, htraj, -⟩
      have hmemT : S.gCost a e₀ ω T
          ∈ S.arrSet a T (S.glq.traj e₀ ω T) :=
        ⟨e₀, ω, hfeas, rfl, rfl⟩
      obtain ⟨zT, hzT⟩ := ihSupp _ ⟨_, hmemT⟩
      obtain ⟨w, hw⟩ := S.pushforward_mem_range hps
        (S.updCoord (S.dre T) zT (S.arrC a T)) (ω T)
      refine ⟨w, ?_⟩
      have hdisp := S.displacement hps zT (S.arrC a T)
      rw [← htraj, S.traj_succ_glq, hzT, S.arrC_succ,
        S.dre_succ T, ← hw,
        ← hdisp]
      module

/-! ### Corollaries: `lem:semiPT` and the innovations decomposition -/

/-- **The innovations decomposition**: the optimal value is the
accumulated innovation cost of the Kalman filter. -/
theorem value_eq_arrV (a : Fin n → ℝ) (T : ℕ) :
    S.value a T = S.arrV a T := by
  refine le_antisymm ?_ ?_
  · -- the arrival center (z = 0) is attainable at cost `arrV`
    have harr_center := (S.arrival a T).1 0
    rw [Matrix.mulVec_zero, add_zero, quadForm_zero, mul_zero, add_zero]
      at harr_center
    obtain ⟨e₀, ω, hfeas, htraj, hcost⟩ := harr_center.1
    calc S.value a T ≤ S.gCost a e₀ ω T := S.value_le_gCost hfeas ω T
      _ = S.arrV a T := hcost.symm
  · -- the optimum lands on the support: value ≥ arrV + ½·quadForm(dre) ≥ arrV
    have hmem : S.gCost a (S.optInit a T)
        (S.optNoise a T) T
        ∈ S.arrSet a T (S.glq.traj (S.optInit a T)
          (S.optNoise a T) T) :=
      ⟨_, _, S.optInit_feasible a T, rfl, rfl⟩
    obtain ⟨z, hz⟩ := (S.arrival a T).2 _ ⟨_, hmem⟩
    have hopt_lower : S.arrV a T + (1 / 2) * quadForm (S.dre T) z
        ≤ S.gCost a (S.optInit a T) (S.optNoise a T) T :=
      ((S.arrival a T).1 z).2 (by rw [← hz]; exact hmem)
    have hquad_nonneg := (S.dre_posSemidef T).quadForm_nonneg z
    have hopt_value := S.gCost_optNoise a T
    linarith [hopt_lower, hopt_value.ge, hopt_value.le]

/-- The arrival center is the Kalman-filter error iterate. -/
theorem arrC_eq_kfErrTrans (a : Fin n → ℝ) : ∀ T : ℕ,
    S.arrC a T = S.kfErrTrans T *ᵥ a
  | 0 => by
    rw [arrC_zero, kfErrTrans_zero, Matrix.one_mulVec]
  | T + 1 => by
    rw [arrC_succ, kfErrTrans_succ, arrC_eq_kfErrTrans a T,
      Matrix.mulVec_mulVec]

/-- **`lem:semiPT`, nominal-error form** (`eq:fie-center`): the
horizon-`T` optimal terminal error of the full-information problem is
the time-varying Kalman filter error `M(T)a`. -/
@[blueprint "lem:semiPT"
  (title := "Semidefinite initial variance")
  (latexEnv := "lemma")
  (statement := /-- The time-varying Kalman filter with semidefinite initial variance $\Sigma_0 \geq
    0$ has a one-to-one correspondence with $\bbP_T$: the $\bbP_T$ optimal terminal error is the
    filter error, $\ehat(T) = M(T)\,(x(0) - \ox_0)$ (\cref{def:Mk}). -/)]
theorem semiPT_error (a : Fin n → ℝ) (T : ℕ) :
    S.optTerm a T = S.kfErrTrans T *ᵥ a := by
  have optTerm_eq_arrC : S.optTerm a T = S.arrC a T := by
    -- stage: the optimizer lives on the arrival support, at some offset `z`
    have hmem : S.gCost a (S.optInit a T)
        (S.optNoise a T) T
        ∈ S.arrSet a T (S.glq.traj (S.optInit a T)
          (S.optNoise a T) T) :=
      ⟨_, _, S.optInit_feasible a T, rfl, rfl⟩
    obtain ⟨z, hz⟩ := (S.arrival a T).2 _ ⟨_, hmem⟩
    have hopt_lower : S.arrV a T + (1 / 2) * quadForm (S.dre T) z
        ≤ S.gCost a (S.optInit a T) (S.optNoise a T) T :=
      ((S.arrival a T).1 z).2 (by rw [← hz]; exact hmem)
    have hopt_value := S.gCost_optNoise a T
    have hvalue_eq_arrV := S.value_eq_arrV a T
    -- stage: the displacement quad form is squeezed to zero, so `dre·z = 0`
    have hquad_le_zero : quadForm (S.dre T) z ≤ 0 := by linarith
    have hquad_zero : quadForm (S.dre T) z = 0 :=
      le_antisymm hquad_le_zero ((S.dre_posSemidef T).quadForm_nonneg z)
    have hdreZ_zero := (S.dre_posSemidef T).mulVec_eq_zero_of_quadForm_eq_zero hquad_zero
    rw [S.optTerm_eq_traj, hz, hdreZ_zero, add_zero]
  rw [optTerm_eq_arrC, S.arrC_eq_kfErrTrans]

/-! ### `prop:tvkf` for the Kalman filter -/

/-- GAS of the time-varying Kalman filter (`def:GAS` for the recursive
filter error `ê(k) = M(k)ê(0)`, σ-form). -/
@[blueprint "def:GAS:kf"
  (title := "GAS of the Kalman filter")
  (latexEnv := "definition")
  (statement := /-- GAS of the time-varying Kalman filter: \cref{def:GAS:sigma} on the recursive
    filter error $\ehat(k) = M(k)\ehat(0)$ (\cref{def:Mk}). -/)]
def IsGASkf : Prop :=
  ∃ σ : ℕ → ℝ, Filter.Tendsto σ Filter.atTop (nhds 0) ∧
    ∀ (T : ℕ) (a : Fin n → ℝ), norm₂ (S.kfErrTrans T *ᵥ a) ≤ σ T * norm₂ a

/-! ### The paper's KL proof, natively on `M(k)`

`prop:modQgas`, KL version, as written: `ê(k) = M(k)ê(0)`; pointwise
convergence for every `ê(0)` and the standard-basis columns give
`M(k) → 0`; a convergent sequence is uniformly bounded (`M̄`, the paper's
`K(ε)` digression); `α(k) := sup_{j≥k}‖M(j)‖` is an `L`-function; and
`β(r,k) = r·α(k)` is the `KL` bound. Nothing here passes through the
optimizer — it runs on the very matrix the paper's `M(k)` denotes. -/

/-- **Columns to the matrix**: if `M(k)a → 0` for every `a`, then
`‖M(k)‖₂ → 0` — choose `a` to be the unit vectors (the column trick,
through `‖M‖₂² ≤ Σ_j‖Me_j‖₂²`). -/
private theorem tendsto_norm_kfErrTrans
    (h : ∀ a : Fin n → ℝ,
      Filter.Tendsto (fun k => norm₂ (S.kfErrTrans k *ᵥ a)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k => opNorm₂ (S.kfErrTrans k)) Filter.atTop (nhds 0) := by
  classical
  have hcols : Filter.Tendsto
      (fun k => ∑ j : Fin n, norm₂ (S.kfErrTrans k *ᵥ Pi.single j 1) ^ 2)
      Filter.atTop (nhds 0) := by
    have hcol_sum := tendsto_finset_sum (Finset.univ : Finset (Fin n))
      (fun j _ => (h (Pi.single j 1)).pow 2)
    simpa using hcol_sum
  have hsq : Filter.Tendsto
      (fun k => Real.sqrt (∑ j : Fin n, norm₂ (S.kfErrTrans k *ᵥ Pi.single j 1) ^ 2))
      Filter.atTop (nhds 0) := by
    have hcol_sqrt := (Real.continuous_sqrt.tendsto 0).comp hcols
    simpa [Real.sqrt_zero] using hcol_sqrt
  refine squeeze_zero (fun k => opNorm₂_nonneg _) (fun k => ?_) hsq
  calc opNorm₂ (S.kfErrTrans k)
      = Real.sqrt (opNorm₂ (S.kfErrTrans k) ^ 2) :=
        (Real.sqrt_sq (opNorm₂_nonneg _)).symm
    _ ≤ Real.sqrt (∑ j : Fin n, norm₂ (S.kfErrTrans k *ᵥ Pi.single j 1) ^ 2) :=
        Real.sqrt_le_sqrt (opNorm₂_sq_le_sum_col _)

/-- **The paper's `M̄`**: a convergent sequence is uniformly
bounded — past `K(ε)` the norm is below `1`, and the finitely many
earlier terms are bounded by their sum. -/
private theorem exists_kfErrTrans_norm_bound
    (h : Filter.Tendsto (fun k => opNorm₂ (S.kfErrTrans k)) Filter.atTop (nhds 0)) :
    ∃ Mbar : ℝ, ∀ k, opNorm₂ (S.kfErrTrans k) ≤ Mbar := by
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp h) 1 one_pos
  refine ⟨(∑ j ∈ Finset.range K, opNorm₂ (S.kfErrTrans j)) + 1, fun k => ?_⟩
  have hsum0 : (0 : ℝ) ≤ ∑ j ∈ Finset.range K, opNorm₂ (S.kfErrTrans j) :=
    Finset.sum_nonneg fun j _ => opNorm₂_nonneg _
  rcases lt_or_ge k K with hk | hk
  · have hbelow_within_K : opNorm₂ (S.kfErrTrans k)
        ≤ ∑ j ∈ Finset.range K, opNorm₂ (S.kfErrTrans j) :=
      Finset.single_le_sum (fun j _ => opNorm₂_nonneg _)
        (Finset.mem_range.mpr hk)
    linarith
  · have hbelow_after_K := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (opNorm₂_nonneg _)] at hbelow_after_K
    linarith

/-- **The paper's `α(k) := sup_{j ≥ k} ‖M(j)‖`** — the `L`-function of
the KL proof (junk `0` if the norms are unbounded, which convergence
excludes). -/
noncomputable def kfRate (k : ℕ) : ℝ :=
  ⨆ j : ℕ, opNorm₂ (S.kfErrTrans (k + j))

/-- `α` is an `L`-function and bounds the columns: nonincreasing, null,
and `‖M(k)‖ ≤ α(k)` — granted `M(k) → 0`. -/
theorem kfRate_spec
    (h : Filter.Tendsto (fun k => opNorm₂ (S.kfErrTrans k)) Filter.atTop (nhds 0)) :
    Antitone S.kfRate ∧ Filter.Tendsto S.kfRate Filter.atTop (nhds 0) ∧
      ∀ k, opNorm₂ (S.kfErrTrans k) ≤ S.kfRate k := by
  obtain ⟨Mbar, hM⟩ := S.exists_kfErrTrans_norm_bound h
  have hbdd : ∀ k, BddAbove (Set.range fun j => opNorm₂ (S.kfErrTrans (k + j))) := by
    intro k
    refine ⟨Mbar, ?_⟩
    rintro x ⟨j, rfl⟩
    exact hM (k + j)
  have hle : ∀ k, opNorm₂ (S.kfErrTrans k) ≤ S.kfRate k := by
    intro k
    have hopNorm_le_sup := le_ciSup (hbdd k) 0
    simpa [kfRate] using hopNorm_le_sup
  have hnn : ∀ k, 0 ≤ S.kfRate k := fun k => (opNorm₂_nonneg _).trans (hle k)
  refine ⟨?_, ?_, hle⟩
  · refine antitone_nat_of_succ_le fun k => ?_
    refine ciSup_le fun j => ?_
    have hreindex : k + 1 + j = k + (1 + j) := by omega
    rw [hreindex]
    exact le_ciSup (hbdd k) (1 + j)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h) (ε / 2) (by linarith)
    refine ⟨N, fun k hk => ?_⟩
    have htail_sup_le : S.kfRate k ≤ ε / 2 := by
      refine ciSup_le fun j => ?_
      have htail_bound := hN (k + j) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (opNorm₂_nonneg _)] at htail_bound
      exact htail_bound.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn k)]
    linarith

/-- **`prop:modQgas`** (`def:modQ` literal, general `K∞` functions;
`def:GAS` conclusion) — **the paper's KL proof, on `M(k)`**: the
convergence core (`tendsto_optTerm_of_modQ`) gives `x̂(j|j) → x(j)`,
read on the filter error `ê(k) = M(k)ê(0)` through `lem:semiPT`; the
standard-basis columns give `M(k) → 0`; the uniform bound `M̄` and
`α(k) = sup_{j≥k}‖M(j)‖₂` give `‖ê(k)‖₂ ≤ α(k)‖ê(0)‖₂ = β(‖ê(0)‖₂, k)`
— every norm the paper's Euclidean one.
The horizon limits `Q(j|∞)` (`hconv`) are the proposition's hypothesis;
under its standing hypotheses C1 ∧ C2 the rollout limits `x̂(j|k) → x̂(j|∞)`
(`it:zlim`) and the diagonal transfer `x̂(T|T) − x̂(T|∞) → 0` (`it:xTT`)
are `prop:infhor`, invoked inside the proof as the paper's proof does;
`eq:QunsInitUB` is part of the `def:modQ` package and is used only by the
classical argument (`classicalGAS_of_modQ`). -/
@[blueprint "prop:modQgas"
  (title := "Modified $Q$-function and GAS")
  (latexEnv := "proposition")
  (statement := /-- Suppose C1 and C2 hold. If the optimal linear time-varying state estimator
    admits a modified $Q$-function (\cref{def:modQ}) for which the horizon limits $Q(j \mid \infty)
    \eqbyd \lim_{k \tends \infty} Q(j \mid k)$ exist for all $j \geq 0$, then it is GAS
    (\cref{def:GAS}). -/)]
theorem isGAS_of_modQ_kinf (hC1 : S.C1) (hC2 : S.C2)
    (Q : (Fin n → ℝ) → ℕ → ℕ → ℝ)
    (μ₀ μ₁ μ₃ : KinfFun) (hQ : S.IsModQ Q μ₀ μ₁ μ₃)
    (hconv : ∀ a j, ∃ L, Filter.Tendsto (fun k => Q a j k) Filter.atTop (nhds L)) :
    S.IsGAS := by
  -- stage: the estimator's rollout limits and diagonal transfer are `prop:infhor`
  -- (it:zlim, it:xTT) under C1 ∧ C2
  have htraj := fun a j => S.tendsto_traj hC2 a j
  have hxTT := fun a => S.tendsto_optTerm_sub_limTraj hC1 hC2 a
  -- stage: pointwise convergence of the filter error, from the convergence core
  -- (paper's `x̂(j|j) → x(j)`) read through `lem:semiPT`
  have hpt : ∀ a : Fin n → ℝ,
      Filter.Tendsto (fun k => norm₂ (S.kfErrTrans k *ᵥ a)) Filter.atTop (nhds 0) := by
    intro a
    have hoptTerm_norm := S.tendsto_optTerm_of_modQ Q μ₁ μ₃ hQ.2.1 hQ.2.2 hconv htraj hxTT a
    have hoptTerm_zero : Filter.Tendsto (fun k => S.optTerm a k) Filter.atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hoptTerm_norm
    have hoptTerm_norm₂ := tendsto_norm₂_zero_iff.mpr hoptTerm_zero
    simpa only [S.semiPT_error] using hoptTerm_norm₂
  -- stage: the column trick promotes pointwise convergence to `‖M(k)‖ → 0`,
  -- then `α(k) = sup_{j≥k}‖M(j)‖₂` is the KL rate
  have hM := S.tendsto_norm_kfErrTrans hpt
  obtain ⟨_, hα_tendsto, hα_bound⟩ := S.kfRate_spec hM
  rw [S.isGAS_iff_sigma]
  refine ⟨S.kfRate, hα_tendsto, fun T a => ?_⟩
  rw [S.semiPT_error]
  calc norm₂ (S.kfErrTrans T *ᵥ a) ≤ opNorm₂ (S.kfErrTrans T) * norm₂ a :=
        norm₂_mulVec_le _ _
    _ ≤ S.kfRate T * norm₂ a :=
        mul_le_mul_of_nonneg_right (hα_bound T) (norm₂_nonneg _)

/-- **`prop:tvkf`, optimizer form, by the paper's Q-function route**:
the optimal estimator is GAS iff C1 ∧ C2 — sufficiency through
`prop:tvkfQuns` + `prop:modQgas` (the KL proof on `M(k)`), necessity
through the direct arguments. -/
theorem prop_tvkf_optimizer : S.IsGAS ↔ S.C1 ∧ S.C2 := by
  constructor
  · intro h
    have hC1 := S.C1_of_isGAS h
    exact ⟨hC1, S.C2_of_isGAS hC1 h⟩
  · rintro ⟨hC1, hC2⟩
    -- prop:tvkfQuns supplies the paper's Q-function with quadratic μ's …
    obtain ⟨P, ρ, c₀, cl, cd, hc₀, hcl, hcd, hQ⟩ := S.modQfun_isModQ hC1 hC2
    -- … whose horizon limits Q(j|∞) exist by it:zlim (the sentence in the
    -- paper's proof of prop:tvkf) …
    have hconv := S.modQfun_conv hC2 P ρ
    -- … and prop:modQgas under C1 ∧ C2 gives GAS
    let μ₀ := ClassKFun.quadratic c₀ hc₀
    let μ₁ := ClassKFun.quadratic cl hcl
    let μ₃ := ClassKFun.quadratic cd hcd
    exact S.isGAS_of_modQ_kinf hC1 hC2 (S.modQfun P ρ) μ₀ μ₁ μ₃ hQ hconv

/-- **`prop:tvkf`**, the paper's literal headline: the time-varying
Kalman filter is asymptotically stable iff C1 ∧ C2. -/
@[blueprint "prop:tvkf"
  (title := "Time-varying estimator stability")
  (latexEnv := "proposition")
  (statement := /-- The time-varying linear optimal estimator is asymptotically stable if and only
    if C1 (\cref{def:C1}) and C2 (\cref{def:C2}) hold. In Lean: GAS of the recursive filter error
    $\ehat(k) = M(k)\ehat(0)$ in the $\sigma$-form (\cref{def:GAS:kf}) holds if and only if C1 and
    C2 do. -/)]
theorem prop_tvkf : S.IsGASkf ↔ S.C1 ∧ S.C2 := by
  have isGASkf_iff_isGAS : S.IsGASkf ↔ S.IsGAS := by
    rw [S.isGAS_iff_sigma]
    unfold IsGASkf IsGASsigma
    constructor
    · rintro ⟨σ, h0, hb⟩
      exact ⟨σ, h0, fun T a => by rw [S.semiPT_error]; exact hb T a⟩
    · rintro ⟨σ, h0, hb⟩
      exact ⟨σ, h0, fun T a => by rw [← S.semiPT_error]; exact hb T a⟩
  rw [isGASkf_iff_isGAS]
  exact S.prop_tvkf_optimizer

/-- `prop:tvkf` in the KL formulation of `def:GAS`, on the filter
error: `‖M(k)a‖₂ ≤ α(k)‖a‖₂` with `α` an `L`-function — the same
`M(k)`-route KL bound as `prop_tvkf_optimizer`, read on the filter
error through `lem:semiPT`. -/
@[blueprint "prop:tvkf:kl"
  (title := "Time-varying estimator stability, KL form")
  (latexEnv := "proposition")
  (statement := /-- The same equivalence in the KL formulation of \cref{def:GAS}: there is a
    nonincreasing $\alpha(k) \tends 0$ with $\norm{\ehat(k)} \leq \alpha(k)\norm{\ehat(0)}$ for all
    $k$ and all $\ehat(0)$, if and only if C1 and C2 hold. -/)]
theorem prop_tvkf_kl :
    (∃ α : ℕ → ℝ, Antitone α ∧ Filter.Tendsto α Filter.atTop (nhds 0) ∧
      ∀ (k : ℕ) (a : Fin n → ℝ), norm₂ (S.kfErrTrans k *ᵥ a) ≤ α k * norm₂ a)
      ↔ S.C1 ∧ S.C2 := by
  constructor
  · rintro ⟨α, _hanti, h0, hb⟩
    exact S.prop_tvkf.mp ⟨α, h0, hb⟩
  · intro h
    obtain ⟨α, hanti, h0, hb⟩ := S.isGAS_iff_kl.mp (S.prop_tvkf_optimizer.mpr h)
    exact ⟨α, hanti, h0, fun k a => by rw [← S.semiPT_error]; exact hb k a⟩

end GeneralSystem

end Estimation
