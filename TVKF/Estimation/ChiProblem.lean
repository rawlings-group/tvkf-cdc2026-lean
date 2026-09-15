import TVKF.Estimation.InfhorGeneral
import Architect

/-!
# The `ℙ_T` problem in original coordinates and `prop:infhor`

The paper's estimation problem `ℙ_T` (`lem:semiPT` form): decisions
`(χ(0), ω)`, dynamics `χ⁺ = Aχ + Gω`, nominal data `y(k) = CA^k x(0)`,
residuals `ν = y − Cχ`, cost `ℓ_x(χ(0) − x̄₀) + Σ ℓ(ω, ν)`, support
constraint `χ(0) − x̄₀ ∈ range Σ₀` (equivalently `U₂'(χ(0) − x̄₀) = 0`,
by `LinearSystems.mem_range_iff_forall_ker`). Everything transports to
the error-coordinate `GeneralSystem` problem through the affine
bijection `e = A^k x(0) − χ`, and `prop:infhor` is assembled here in
the paper's variables with the paper's hypothesis split.
-/

namespace Estimation

open Matrix LinearSystems Filter

namespace GeneralSystem

variable {n m p : ℕ} (S : GeneralSystem n m p)

/-! ### The `ℙ_T` objects -/

/-- The estimate trajectory `χ`. -/
noncomputable def chiTraj (χ₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ) :
    ℕ → Fin n → ℝ
  | 0 => χ₀
  | k + 1 => S.A *ᵥ chiTraj χ₀ ω k + S.G *ᵥ ω k

/-- Nominal measurements `y(k) = CA^k x(0)` (`eq:nommeas`). -/
noncomputable def nominalY (x₀ : Fin n → ℝ) (k : ℕ) : Fin p → ℝ :=
  S.C *ᵥ (S.A ^ k *ᵥ x₀)

/-- The measurement residual `ν(k) = y(k) − Cχ(k)`. -/
noncomputable def chiResid (x₀ χ₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ)
    (k : ℕ) : Fin p → ℝ :=
  S.nominalY x₀ k - S.C *ᵥ S.chiTraj χ₀ ω k

/-- The `ℙ_T` objective — the paper's `V_T(χ(0), ω_T) = ℓ_x(χ(0) − x̄₀)
+ Σ ℓ(ω(k), ν(k))` with `ℓ_x(e) = ½‖e‖²_{Σ₀†}` and
`ℓ(w, v) = ½(‖w‖²_{Q⁻¹} + ‖v‖²_{R⁻¹})`. -/
noncomputable def chiCost (x₀ xbar χ₀ : Fin n → ℝ)
    (ω : ℕ → Fin m → ℝ) (T : ℕ) : ℝ :=
  (1 / 2) * quadForm (symmPinv S.hSig0.1) (χ₀ - xbar)
    + ∑ k ∈ Finset.range T,
        (1 / 2) * (quadForm S.Qi (ω k) + quadForm S.Ri (S.chiResid x₀ χ₀ ω k))

/-- The `ℙ_T` support constraint, in range form. -/
def ChiFeasible (xbar χ₀ : Fin n → ℝ) : Prop :=
  ∃ z, χ₀ - xbar = S.Sig0 *ᵥ z

/-- The support constraint in the paper's `U₂'`-form: orthogonality to
the kernel of the prior. -/
lemma chiFeasible_iff_ker (xbar χ₀ : Fin n → ℝ) :
    S.ChiFeasible xbar χ₀
      ↔ ∀ u, S.Sig0 *ᵥ u = 0 → u ⬝ᵥ (χ₀ - xbar) = 0 := by
  unfold ChiFeasible
  constructor
  · rintro ⟨z, hz⟩
    rw [hz]
    exact fun u hu =>
      ((mem_range_iff_forall_ker S.hSig0 (S.Sig0 *ᵥ z)).mp
        ⟨z, rfl⟩) u hu
  · intro h
    exact (mem_range_iff_forall_ker S.hSig0 (χ₀ - xbar)).mpr h

/-! ### The affine bijection to error coordinates -/

/-- The error along a `χ`-trajectory is the error-system trajectory of
the mismatched initial error, with the same noise. -/
private lemma error_traj (x₀ χ₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ) : ∀ k,
    S.A ^ k *ᵥ x₀ - S.chiTraj χ₀ ω k
      = S.glq.traj (x₀ - χ₀) ω k
  | 0 => by
    simp [chiTraj, LQSystem.traj_zero]
  | k + 1 => by
    -- Update rule for χ and the A^{k+1} split, exposed as separate substitutions.
    have hchi_succ : S.chiTraj χ₀ ω (k + 1)
        = S.A *ᵥ S.chiTraj χ₀ ω k + S.G *ᵥ ω k := rfl
    have hA_pow_succ : S.A ^ (k + 1) *ᵥ x₀ = S.A *ᵥ (S.A ^ k *ᵥ x₀) := by
      rw [Matrix.mulVec_mulVec, ← pow_succ']
    rw [LQSystem.traj_succ, ← error_traj x₀ χ₀ ω k]
    show S.A ^ (k + 1) *ᵥ x₀ - S.chiTraj χ₀ ω (k + 1) = _
    rw [hchi_succ, glq_A_eq, glq_B_eq, hA_pow_succ,
      Matrix.mulVec_sub, Matrix.neg_mulVec]
    module

/-- Residuals are outputs of the error trajectory. -/
private lemma chiResid_eq (x₀ χ₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ) (k : ℕ) :
    S.chiResid x₀ χ₀ ω k = S.C *ᵥ S.glq.traj (x₀ - χ₀) ω k := by
  unfold chiResid nominalY
  rw [← S.error_traj x₀ χ₀ ω k, Matrix.mulVec_sub]

/-- The `ℙ_T` cost is the error-coordinate cost. -/
theorem chiCost_eq_gCost (x₀ xbar χ₀ : Fin n → ℝ)
    (ω : ℕ → Fin m → ℝ) (T : ℕ) :
    S.chiCost x₀ xbar χ₀ ω T
      = S.gCost (x₀ - xbar) (x₀ - χ₀) ω T := by
  unfold chiCost gCost priorPen
  -- Rewrite the prior penalty in error coordinates: χ(0) − x̄₀ = −(e(0) − ē₀).
  have hprior_error : χ₀ - xbar = -((x₀ - χ₀) - (x₀ - xbar)) := by module
  rw [hprior_error, quadForm_neg]
  congr 1
  unfold LQSystem.cost
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  -- Residuals are error-trajectory outputs, and the noise weights coincide.
  rw [S.chiResid_eq, S.quadForm_glq_Qs]
  -- the R-weight on error-system inputs is `S.Qi` by construction
  rw [show S.glq.Ru = S.Qi from rfl]
  ring

/-- Feasibility corresponds. -/
private lemma chiFeasible_iff (x₀ xbar χ₀ : Fin n → ℝ) :
    S.ChiFeasible xbar χ₀ ↔ S.Feasible (x₀ - xbar) (x₀ - χ₀) := by
  rw [S.feasible_iff_range]
  unfold ChiFeasible
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨-z, ?_⟩
    rw [Matrix.mulVec_neg, ← hz]
    module
  · rintro ⟨z, hz⟩
    refine ⟨-z, ?_⟩
    rw [Matrix.mulVec_neg, ← hz]
    module

/-! ### The `ℙ_T` optimizer -/

/-- The optimal `ℙ_T` initial estimate `x̂(0|T)`. -/
noncomputable def chiOpt (x₀ xbar : Fin n → ℝ) (T : ℕ) : Fin n → ℝ :=
  x₀ - S.optInit (x₀ - xbar) T

/-- The optimal `ℙ_T` noise `ŵ(·|T)`. -/
noncomputable def chiOptCtrl (x₀ xbar : Fin n → ℝ) (T k : ℕ) :
    Fin m → ℝ :=
  S.optNoise (x₀ - xbar) T k

/-- The optimal `ℙ_T` estimate trajectory `x̂(k|T)`. -/
noncomputable def chiOptTraj (x₀ xbar : Fin n → ℝ) (T k : ℕ) :
    Fin n → ℝ :=
  S.A ^ k *ᵥ x₀
    - S.glq.traj (S.optInit (x₀ - xbar) T) (S.chiOptCtrl x₀ xbar T) k

/-- The optimizer attains the value. -/
theorem chiCost_chiOpt (x₀ xbar : Fin n → ℝ) (T : ℕ) :
    S.chiCost x₀ xbar (S.chiOpt x₀ xbar T) (S.chiOptCtrl x₀ xbar T) T
      = S.value (x₀ - xbar) T := by
  rw [chiCost_eq_gCost]
  -- Recover the error-coordinate initial error: x(0) − x̂(0|T) = ê(0|T).
  have hchiOpt_error : x₀ - S.chiOpt x₀ xbar T = S.optInit (x₀ - xbar) T := by
    unfold chiOpt; module
  rw [hchiOpt_error]
  exact S.gCost_optNoise (x₀ - xbar) T

/-- Joint optimality: no feasible `ℙ_T` decision does better. -/
theorem value_le_chiCost {x₀ xbar χ₀ : Fin n → ℝ}
    (hfeas : S.ChiFeasible xbar χ₀) (ω : ℕ → Fin m → ℝ) (T : ℕ) :
    S.value (x₀ - xbar) T ≤ S.chiCost x₀ xbar χ₀ ω T := by
  rw [chiCost_eq_gCost]
  exact S.value_le_gCost ((S.chiFeasible_iff x₀ xbar χ₀).mp hfeas) ω T

/-- **`lem:exist` in `ℙ_T` form**: minimizers are unique in both
components. -/
@[blueprint "lem:exist:unique"
  (title := /-- Uniqueness of the solution to $\bbP_T$ -/)
  (latexEnv := "lemma")
  (statement := /-- The minimizer of $\bbP_T$ is unique: any feasible pair attaining $V_T^0$ agrees
    with the optimizer in both components. -/)]
theorem chiOpt_unique {x₀ xbar χ₀ : Fin n → ℝ} {ω : ℕ → Fin m → ℝ}
    {T : ℕ} (hfeas : S.ChiFeasible xbar χ₀)
    (hmin : S.chiCost x₀ xbar χ₀ ω T = S.value (x₀ - xbar) T) :
    χ₀ = S.chiOpt x₀ xbar T ∧ ∀ k < T, ω k = S.chiOptCtrl x₀ xbar T k := by
  -- Push the assumed minimality into error coordinates and apply the paper's
  -- error-system uniqueness (`lem:exist:unique`).
  rw [chiCost_eq_gCost] at hmin
  obtain ⟨hinit_eq, hnoise_eq⟩ :=
    S.optimal_pair_unique' ((S.chiFeasible_iff x₀ xbar χ₀).mp hfeas) hmin
  refine ⟨?_, hnoise_eq⟩
  -- Translate the initial-error equality back into a χ(0) equality.
  unfold chiOpt
  rw [← hinit_eq]
  module

/-! ### `prop:infhor` in the paper's variables -/

/-- The limiting initial estimate `x̂(0|∞)`. -/
noncomputable def chiOptLim (x₀ xbar : Fin n → ℝ) : Fin n → ℝ :=
  x₀ - S.optInitLim (x₀ - xbar)

/-- The χ-limit initial error unfolds to the error-side limit. -/
private lemma chiOptLim_sub (x₀ xbar : Fin n → ℝ) :
    x₀ - S.chiOptLim x₀ xbar = S.optInitLim (x₀ - xbar) := by
  unfold chiOptLim; module

/-- The limiting noise sequence `ŵ(·|∞)`. -/
noncomputable def chiOptCtrlLim (x₀ xbar : Fin n → ℝ) (k : ℕ) :
    Fin m → ℝ :=
  S.optCtrlLim (x₀ - xbar) k

/-- The limit estimate trajectory `x̂(k|∞)`: the rollout of
`(x̂(0|∞), ŵ_∞)`. -/
noncomputable def chiOptTrajLim (x₀ xbar : Fin n → ℝ) (k : ℕ) :
    Fin n → ℝ :=
  S.A ^ k *ᵥ x₀
    - S.glq.traj (S.optInitLim (x₀ - xbar)) (S.optCtrlLim (x₀ - xbar)) k

/-- `x̂(·|∞)` is indeed the `χ`-rollout of the limit pair. -/
lemma chiOptTrajLim_eq_chiTraj (x₀ xbar : Fin n → ℝ) (k : ℕ) :
    S.chiOptTrajLim x₀ xbar k
      = S.chiTraj (S.chiOptLim x₀ xbar) (S.chiOptCtrlLim x₀ xbar) k := by
  unfold chiOptTrajLim chiOptCtrlLim
  -- The χ-trajectory error equals the error-system trajectory of the mismatch.
  have herror_traj := S.error_traj x₀ (S.chiOptLim x₀ xbar)
    (S.optCtrlLim (x₀ - xbar)) k
  rw [S.chiOptLim_sub] at herror_traj
  rw [← herror_traj]
  module

/-- The `ℙ_T` infinite-horizon cost `V_∞` (`paper.tex:1122`):
`½‖χ(0) − x̄₀‖²_{Σ₀†} + ½Σ(‖ω(j)‖²_{Q⁻¹} + ‖ν(j)‖²_{R⁻¹})`. -/
noncomputable def chiInfCost (x₀ xbar χ₀ : Fin n → ℝ)
    (ω : ℕ → Fin m → ℝ) : ℝ :=
  (1 / 2) * quadForm (symmPinv S.hSig0.1) (χ₀ - xbar)
    + ∑' k, (1 / 2) * (quadForm S.Qi (ω k) + quadForm S.Ri (S.chiResid x₀ χ₀ ω k))

/-- The infinite-horizon `ℙ_∞` cost is the error-coordinate `gInfCost`.
Mirrors `chiCost_eq_gCost` (finite horizon) with `tsum_congr` in place of
`Finset.sum_congr` and `gStage` in place of `LQSystem.cost`; the two proofs
are structurally parallel because both costs differ only in their summation
type. -/
theorem chiInfCost_eq_gInfCost (x₀ xbar χ₀ : Fin n → ℝ)
    (ω : ℕ → Fin m → ℝ) :
    S.chiInfCost x₀ xbar χ₀ ω = S.gInfCost (x₀ - xbar) (x₀ - χ₀) ω := by
  unfold chiInfCost gInfCost priorPen
  -- Rewrite the prior penalty in error coordinates.
  have hprior_error : χ₀ - xbar = -((x₀ - χ₀) - (x₀ - xbar)) := by module
  rw [hprior_error, quadForm_neg]
  congr 1
  refine tsum_congr fun k => ?_
  unfold gStage
  rw [S.chiResid_eq, S.quadForm_glq_Qs]
  -- the R-weight on error-system inputs is `S.Qi` by construction
  rw [show S.glq.Ru = S.Qi from rfl]
  ring

/-- **`prop:infhor`, `it:zlim`** (C2 alone): the optimal initial
estimates and noises converge. -/
@[blueprint "it:zlim"
  (title := "Infinite horizon estimation: the limits exist")
  (latexEnv := "proposition")
  (statement := /-- Consider $\bbP_T$ with $\Sigma_0 \geq 0$ and assume C2. The limits $\xhat(0 \mid
    \infty) = \lim_{T \tends \infty} \xhat(0 \mid T)$ and, for every fixed $j \geq 0$, $\what(j \mid
    \infty) = \lim_{T \tends \infty} \what(j \mid T)$ exist. -/)]
theorem prop_infhor_zlim (hC2 : S.C2) (x₀ xbar : Fin n → ℝ) :
    Tendsto (fun T => S.chiOpt x₀ xbar T) atTop
        (nhds (S.chiOptLim x₀ xbar))
      ∧ ∀ k, Tendsto (fun T => S.chiOptCtrl x₀ xbar T k) atTop
        (nhds (S.chiOptCtrlLim x₀ xbar k)) := by
  refine ⟨?_, fun k => S.tendsto_optCtrl hC2 (x₀ - xbar) k⟩
  -- χ̂(0|T) = x(0) − ê(0|T); subtract the initial-error limit from the constant x(0).
  exact (tendsto_const_nhds (x := x₀) (f := atTop (α := ℕ))).sub
    (S.tendsto_optInit hC2 (x₀ - xbar))

/-- **`prop:infhor`, `it:xTT`** (C1 ∧ C2): the terminal estimate tracks
the limit trajectory. -/
@[blueprint "it:xTT"
  (title := "Infinite horizon estimation: the diagonal transfer")
  (latexEnv := "proposition")
  (statement := /-- Under C1 and C2, $\xhat(T \mid T) - \xhat(T \mid \infty) \tends 0$ as $T \tends
    \infty$, where $\xhat(\cdot \mid \infty)$ is the trajectory generated by $(\xhat(0 \mid \infty),
    \whatseq_\infty)$. -/)]
theorem prop_infhor_xTT (hC1 : S.C1) (hC2 : S.C2)
    (x₀ xbar : Fin n → ℝ) :
    Tendsto (fun T => S.chiOptTraj x₀ xbar T T
        - S.chiOptTrajLim x₀ xbar T) atTop (nhds 0) := by
  -- The paper's diagonal transfer for the error system: ê(T|T) − ê_∞(T) → 0.
  have herror_diag := S.tendsto_optTerm_sub_limTraj hC1 hC2 (x₀ - xbar)
  -- Rewrite the χ-diagonal difference as the negated error-diagonal difference.
  have hdiag_error : (fun T => S.chiOptTraj x₀ xbar T T
      - S.chiOptTrajLim x₀ xbar T)
      = fun T => -(S.optTerm (x₀ - xbar) T
        - S.glq.traj (S.optInitLim (x₀ - xbar))
            (S.optCtrlLim (x₀ - xbar)) T) := by
    funext T
    unfold chiOptTraj chiOptTrajLim chiOptCtrl
    rw [S.optTerm_eq_traj]
    module
  rw [hdiag_error]
  simpa using herror_diag.neg

/-- **`prop:infhor`, `it:Vlim`** (C2 alone): the infinite-horizon cost
of the limit pair is the limiting optimal value. -/
@[blueprint "it:Vlim"
  (title := "Infinite horizon estimation: the limit cost")
  (latexEnv := "proposition")
  (statement := /-- Under C2, $V_\infty(\xhat(0 \mid \infty), \whatseq_\infty) = V_\infty^0$. -/)]
theorem prop_infhor_Vlim (hC2 : S.C2) (x₀ xbar : Fin n → ℝ) :
    S.chiInfCost x₀ xbar (S.chiOptLim x₀ xbar)
        (S.chiOptCtrlLim x₀ xbar)
      = S.valueLim (x₀ - xbar) := by
  -- Transport V_∞ from χ-coordinates to gInfCost, identify χ-limit with
  -- the error-side limit initial state, and apply the error-side identity.
  rw [S.chiInfCost_eq_gInfCost, S.chiOptLim_sub]
  exact S.gInfCost_optLim hC2 (x₀ - xbar)

end GeneralSystem

end Estimation
