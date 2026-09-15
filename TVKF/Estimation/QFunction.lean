import TVKF.Estimation.ChiProblem
import TVKF.LinearSystems.IOSS
import Architect

/-!
# The modified Q-function route (`prop:tvkfQuns`, `prop:modQgas`)

The paper's Lyapunov-like argument for GAS of the optimal estimator:
flip the partial optimal costs against the limiting value
(`Z(j|k) = V∞⁰ − V⁰(j|k)`), add the IOSS-Lyapunov energy of the running
error, and read off the three modified-Q-function properties with
quadratic bounds (`prop:tvkfQuns`). A modified Q-function forces the
error along the limit trajectory to die; `it:xTT` transfers this to the
terminal error, and linearity of the optimizer in the prior mismatch
upgrades pointwise attraction to the uniform `σ_T`-form of GAS
(`prop:modQgas`).
-/

namespace Estimation

open Matrix LinearSystems Filter

open scoped Matrix.Norms.Operator

namespace GeneralSystem

variable {n m p : ℕ} (S : GeneralSystem n m p)

/-! ### Partial costs and the flipped cost `Z` (`prop:tvkfQuns` data) -/

/-- The optimal error trajectory of the horizon-`k` problem,
`x(j) − x̂(j|k)` in the paper's variables. -/
noncomputable def eTraj (a : Fin n → ℝ) (k j : ℕ) : Fin n → ℝ :=
  S.glq.traj (S.optInit a k) (S.optNoise a k) j

/-- The partial optimal cost `V⁰(j|k)`. -/
noncomputable def partialCost (a : Fin n → ℝ) (j k : ℕ) : ℝ :=
  S.priorPen a (S.optInit a k)
    + ∑ i ∈ Finset.range j,
        S.gStage (S.optInit a k) (S.optNoise a k) i

private lemma partialCost_succ (a : Fin n → ℝ) (j k : ℕ) :
    S.partialCost a (j + 1) k
      = S.partialCost a j k
        + S.gStage (S.optInit a k) (S.optNoise a k) j := by
  unfold partialCost
  rw [Finset.sum_range_succ]
  ring

private lemma partialCost_le_valueLim (hC2 : S.C2) (a : Fin n → ℝ) {j k : ℕ}
    (hjk : j ≤ k) : S.partialCost a j k ≤ S.valueLim a := by
  -- Truncating the sum at `j ≤ k` shortens a nonnegative running cost.
  have hpartial_le_value : S.partialCost a j k ≤ S.value a k := by
    have hvalue_eq_gCost := S.gCost_optNoise a k
    unfold gCost at hvalue_eq_gCost
    rw [cost_eq_sum_gStage] at hvalue_eq_gCost
    unfold partialCost
    have hsum_truncate : ∑ i ∈ Finset.range j,
        S.gStage (S.optInit a k) (S.optNoise a k) i
        ≤ ∑ i ∈ Finset.range k,
          S.gStage (S.optInit a k) (S.optNoise a k) i :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.mpr hjk)
        fun i _ _ => S.gStage_nonneg _ _ _
    linarith
  exact hpartial_le_value.trans (S.value_le_valueLim hC2 a k)

/-- The limiting value inherits the C2 quadratic bound. -/
private lemma valueLim_le_bound (hC2 : S.C2) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ a : Fin n → ℝ, S.valueLim a ≤ c * norm₂ a ^ 2 := by
  obtain ⟨c, hc, hb⟩ := S.exists_value_bound_C2 hC2
  exact ⟨c, hc, fun a => ciSup_le fun T => hb a T⟩

/-! ### `def:modQ`: the modified Q-function -/

/-- **`def:modQ`**: `Q` is a modified Q-function with comparison functions
`μ₀ μ₁ μ₃ ∈ K∞` if `eq:QunsInitUB` (`Q(0|k) ≤ μ₀(‖x(0) − x̄₀‖)`),
`eq:QunsLBUB` (`μ₁(‖x(j) − x̂(j|k)‖) ≤ Q(j|k)` for `0 ≤ j ≤ k`) and
`eq:QunsDecrease` (`Q(j+1|k) ≤ Q(j|k) − μ₃(‖x(j) − x̂(j|k)‖)` for
`0 ≤ j ≤ k−1`) hold for all `x(0)`, `x̄₀` (`a = x(0) − x̄₀`) and `k`. -/
@[blueprint "def:modQ"
  (title := "Modified $Q$-function")
  (latexEnv := "definition")
  (statement := /-- A function $Q(j \mid k)$ is a \emph{modified $Q$-function} for the estimator if
    there are $\mc{K}_\infty$-functions $\mu_0, \mu_1, \mu_3$ (\cref{def:Kinf}) such that, for all
    $x(0)$, $\ox_0$ and $k \geq 0$, \[Q(0 \mid k) \leq \mu_0(\norm{x(0) - \ox_0}), \qquad
    \mu_1(\norm{x(j) - \xhat(j \mid k)}) \leq Q(j \mid k), \qquad Q(j+1 \mid k) \leq Q(j \mid k) -
    \mu_3(\norm{x(j) - \xhat(j \mid k)}), \] with $0 \leq j \leq k$ in the second and $0 \leq j \leq
    k-1$ in the third. -/)]
def IsModQ (Q : (Fin n → ℝ) → ℕ → ℕ → ℝ) (μ₀ μ₁ μ₃ : KinfFun) : Prop :=
  (∀ a k, Q a 0 k ≤ μ₀ (norm₂ a)) ∧
  (∀ a k j, j ≤ k → μ₁ (norm₂ (S.eTraj a k j)) ≤ Q a j k) ∧
  (∀ a k j, j + 1 ≤ k → Q a (j + 1) k ≤ Q a j k - μ₃ (norm₂ (S.eTraj a k j)))

/-! ### The paper's Q-function (`prop:tvkfQuns`, the construction) -/

/-- **The paper's Q-function, named**: `Q(j|k) = Z(j|k) + V_io(x̂(j|k) − x(j))`
with `Z(j|k) = V⁰_∞ − V⁰(j|k)` and the IOSS-Lyapunov energy `V_io = ½x̃'Px̃`
rescaled by `ρ` (the proof of `prop:tvkfQuns`), for a given matrix `P` and
scale `ρ`. `modQfun_isModQ` chooses `P` (the IOSS matrix of C1) and `ρ`
(the paper's two rescalings) and proves the three `def:modQ` bounds;
`modQfun_conv` proves, for every `P` and `ρ`, that the horizon limits
`Q(j|∞)` exist — the sentence the paper's proof of `prop:tvkf` carries. -/
noncomputable def modQfun (P : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ)
    (a : Fin n → ℝ) (j k : ℕ) : ℝ :=
  S.valueLim a - S.partialCost a j k + ρ * ((1 / 2) * quadForm P (S.eTraj a k j))

/-- **The horizon limits `Q(j|∞)` exist for the paper's Q-function** — the
proof of `prop:tvkf`: "`Q(j|k)` is a continuous function of
`x̂(0|k), ŵ(0|k), …, ŵ(j−1|k)`, which converge as `k → ∞` by
`prop:infhor` it:zlim (C2)". This is hypothesis H1 of `prop:modQgas`,
discharged for the constructed `Q`; an abstract modified Q-function need
not satisfy it. -/
theorem modQfun_conv (hC2 : S.C2) (P : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) :
    ∀ a j, ∃ L, Tendsto (fun k => S.modQfun P ρ a j k) atTop (nhds L) := by
  intro a j
  have hquad : Continuous (fun v : Fin n → ℝ => quadForm P v) := by
    unfold quadForm
    exact continuous_id.dotProduct
      (P.mulVecLin.continuous_of_finiteDimensional.comp continuous_id)
  have htrajP : Tendsto (fun k => quadForm P (S.eTraj a k j)) atTop
      (nhds (quadForm P
        (S.glq.traj (S.optInitLim a) (S.optCtrlLim a) j))) :=
    (hquad.tendsto _).comp (S.tendsto_traj hC2 a j)
  have hpartial : Tendsto (fun k => S.partialCost a j k) atTop
      (nhds (S.priorPen a (S.optInitLim a)
        + ∑ i ∈ Finset.range j,
            S.gStage (S.optInitLim a) (S.optCtrlLim a) i)) := by
    unfold partialCost
    exact (S.tendsto_priorPen hC2 a).add
      (tendsto_finset_sum _ fun i _ => S.tendsto_gStage hC2 a i)
  refine ⟨S.valueLim a - (S.priorPen a (S.optInitLim a)
    + ∑ i ∈ Finset.range j,
        S.gStage (S.optInitLim a) (S.optCtrlLim a) i)
    + ρ * ((1 / 2) * quadForm P
        (S.glq.traj (S.optInitLim a) (S.optCtrlLim a) j)), ?_⟩
  simp only [modQfun]
  exact ((tendsto_const_nhds.sub hpartial).add
    ((htrajP.const_mul (1 / 2)).const_mul ρ))

/-- The trivial `n = 0` case of `modQfun_bounds`: the state space is a
point, so `P = 0`, `ρ = 1` (that is, `Q(j|k) = Z(j|k)`) is a modified
Q-function with unit constants. Split out so the substantive nonempty
case reads without the `Subsingleton.elim` bookkeeping. -/
private lemma modQfun_bounds_isEmpty [IsEmpty (Fin n)] (hC2 : S.C2) :
    ∃ (P : Matrix (Fin n) (Fin n) ℝ) (ρ c₀ cl cd : ℝ),
      0 < c₀ ∧ 0 < cl ∧ 0 < cd ∧
      (∀ a k, S.modQfun P ρ a 0 k ≤ c₀ * norm₂ a ^ 2) ∧
      (∀ a k j, j ≤ k → cl * norm₂ (S.eTraj a k j) ^ 2 ≤ S.modQfun P ρ a j k) ∧
      (∀ a k j, S.modQfun P ρ a (j + 1) k
        ≤ S.modQfun P ρ a j k - cd * norm₂ (S.eTraj a k j) ^ 2) := by
  have heTraj_zero : ∀ a k j, S.eTraj a k j = (0 : Fin n → ℝ) :=
    fun _ _ _ => Subsingleton.elim _ _
  refine ⟨0, 1, 1, 1, 1, one_pos, one_pos, one_pos, ?_, ?_, ?_⟩
  · intro a k
    have ha : a = 0 := Subsingleton.elim _ _
    subst ha
    obtain ⟨cv, _, hbv⟩ := S.valueLim_le_bound hC2
    have hvalue_zero : S.valueLim 0 ≤ 0 := by
      have hbv0 := hbv 0
      rw [norm₂_zero] at hbv0
      simpa using hbv0
    have hpartial_zero : S.partialCost 0 0 k = S.priorPen 0 (S.optInit 0 k) := by
      unfold partialCost
      simp
    have hpen := S.priorPen_nonneg 0 (S.optInit 0 k)
    unfold modQfun
    rw [hpartial_zero, quadForm_zero_matrix, norm₂_zero]
    linarith
  · intro a k j hjk
    have hpartial_le := S.partialCost_le_valueLim hC2 a hjk
    unfold modQfun
    rw [heTraj_zero a k j, norm₂_zero, quadForm_zero_matrix]
    linarith
  · intro a k j
    have hpartial_step := S.partialCost_succ a j k
    have hstage_nonneg := S.gStage_nonneg (S.optInit a k) (S.optNoise a k) j
    unfold modQfun
    simp only [quadForm_zero_matrix]
    rw [heTraj_zero a k j, norm₂_zero]
    linarith

set_option maxHeartbeats 1600000 in
-- the eigenvalue constants and the long Q-function chains make defeq checks pricier
/-- **The construction behind `prop:tvkfQuns`**: for the IOSS matrix `P`
of C1 and the paper's rescaling `ρ = ρ₂ρ₁`, `modQfun P ρ` satisfies the
three `def:modQ` bounds with `μ₀(r) = c₀r²`, `μ₁(r) = c_l r²`,
`μ₃(r) = c_d r²` and the paper's constants `c₀ = c_v + λ̄(ρP)`,
`c_l = ρa₁`, `c_d = ρa₃` (the decrease bound for every `j`). The
registered statement is `modQfun_isModQ`. -/
private theorem modQfun_bounds (hC1 : S.C1) (hC2 : S.C2) :
    ∃ (P : Matrix (Fin n) (Fin n) ℝ) (ρ c₀ cl cd : ℝ),
      0 < c₀ ∧ 0 < cl ∧ 0 < cd ∧
      (∀ a k, S.modQfun P ρ a 0 k ≤ c₀ * norm₂ a ^ 2) ∧
      (∀ a k j, j ≤ k → cl * norm₂ (S.eTraj a k j) ^ 2 ≤ S.modQfun P ρ a j k) ∧
      (∀ a k j, S.modQfun P ρ a (j + 1) k
        ≤ S.modQfun P ρ a j k - cd * norm₂ (S.eTraj a k j) ^ 2) := by
  classical
  -- the paper's `c₀ = c_v + λ̄(P)` is positive "since `P ≻ 0`", which needs
  -- `n ≥ 1`; dispatch the trivial `n = 0` case separately
  rcases isEmpty_or_nonempty (Fin n) with hemp | hne
  · haveI := hemp
    exact S.modQfun_bounds_isEmpty hC2
  obtain ⟨P, a₁, a₂, a₃, c₁, c₂, hPD, ha₁, ha₂, ha₃, hc₁, hc₂,
    hbounds, hdiss⟩ := exists_ioss_lyapunov_euclid S.A S.C (-S.G) hC1
  -- **the paper's constants**: `λ̲(Q⁻¹)`, `λ̲(R⁻¹)`, `λ̄(Σ₀)`, `λ̄(P)`
  set αQ : ℝ := eigMinPos S.hQi
  have hαQ : 0 < αQ := eigMinPos_pos S.hQi
  have hbQ : ∀ w, αQ * (w ⬝ᵥ w) ≤ quadForm S.Qi w :=
    fun w => eigMinPos_mul_dotProduct_le_quadForm S.hQi w
  set αR : ℝ := eigMinPos S.hRi
  have hαR : 0 < αR := eigMinPos_pos S.hRi
  have hbR : ∀ w, αR * (w ⬝ᵥ w) ≤ quadForm S.Ri w :=
    fun w => eigMinPos_mul_dotProduct_le_quadForm S.hRi w
  set cr : ℝ := eigMax S.hSig0.1
  have hcr : 0 ≤ cr := eigMax_nonneg' S.hSig0
  have hbr : ∀ z, (S.Sig0 *ᵥ z) ⬝ᵥ (S.Sig0 *ᵥ z) ≤ cr * quadForm S.Sig0 z :=
    fun z => dotProduct_mulVec_le_eigMax_mul_quadForm S.hSig0 z
  set lP : ℝ := eigMax hPD.1
  have hlP : 0 ≤ lP := eigMax_nonneg' hPD.posSemidef
  -- `λ̄(P) > 0` since `P ≻ 0` (and `n ≥ 1`)
  have hlPpos : 0 < lP := by
    obtain ⟨i⟩ := hne
    exact lt_of_lt_of_le (hPD.eigenvalues_pos i) (eigenvalue_le_eigMax hPD.1 i)
  have hbP : ∀ x, quadForm P x ≤ lP * (x ⬝ᵥ x) :=
    fun x => quadForm_le_eigMax_dotProduct hPD.1 x
  obtain ⟨cv, hcv, hbv⟩ := S.valueLim_le_bound hC2
  -- **the paper's two rescalings of `V_io`**, as written: first by `ρ₁` so
  -- that `c₁ ≤ ½λ̲(Q⁻¹)`, `c₂ ≤ ½λ̲(R⁻¹)`; then, "if necessary", by `ρ₂`
  -- so that the prior term is absorbed.  The paper states the second
  -- condition as `λ̄(P)λ̄(Σ₀) ≤ 1` because its display drops the `½` of
  -- `V⁰(0|k) = ½‖·‖²_{Σ₀†}`; with the `½` kept the argument needs
  -- `2λ̄(ρ₂ρ₁P)λ̄(Σ₀) ≤ 1`, which is the condition used here (with
  -- `λ̄(ρ₁P) = ρ₁λ̄(P)`).
  set ρ₁ : ℝ := min (αQ / (2 * c₁)) (αR / (2 * c₂)) with hρ₁
  have hρ₁0 : 0 < ρ₁ := by
    rw [hρ₁]
    have hQ_frac_pos : (0:ℝ) < αQ / (2 * c₁) := by positivity
    have hR_frac_pos : (0:ℝ) < αR / (2 * c₂) := by positivity
    exact lt_min hQ_frac_pos hR_frac_pos
  have hρ₁Q : ρ₁ * c₁ ≤ αQ / 2 := by
    have hρ₁_le : ρ₁ ≤ αQ / (2 * c₁) := min_le_left _ _
    calc ρ₁ * c₁ ≤ αQ / (2 * c₁) * c₁ :=
          mul_le_mul_of_nonneg_right hρ₁_le hc₁.le
      _ = αQ / 2 := by field_simp
  have hρ₁R : ρ₁ * c₂ ≤ αR / 2 := by
    have hρ₁_le : ρ₁ ≤ αR / (2 * c₂) := min_le_right _ _
    calc ρ₁ * c₂ ≤ αR / (2 * c₂) * c₂ :=
          mul_le_mul_of_nonneg_right hρ₁_le hc₂.le
      _ = αR / 2 := by field_simp
  -- the second rescaling, "if necessary"
  set ρ₂ : ℝ := if 2 * (ρ₁ * lP) * cr ≤ 1 then 1 else 1 / (2 * (ρ₁ * lP) * cr) with hρ₂
  have hρ₂0 : 0 < ρ₂ := by
    rw [hρ₂]
    split_ifs with h
    · exact one_pos
    · push Not at h
      exact one_div_pos.mpr (lt_trans one_pos h)
  have hρ₂1 : ρ₂ ≤ 1 := by
    rw [hρ₂]
    split_ifs with h
    · exact le_rfl
    · push Not at h
      exact (div_le_one (lt_trans one_pos h)).mpr h.le
  have hρ₂P : ρ₂ * (2 * (ρ₁ * lP) * cr) ≤ 1 := by
    rw [hρ₂]
    split_ifs with h
    · rw [one_mul]; exact h
    · push Not at h
      rw [div_mul_cancel₀ _ (lt_trans one_pos h).ne']
  set ρ : ℝ := ρ₂ * ρ₁ with hρ
  have hρ0 : 0 < ρ := mul_pos hρ₂0 hρ₁0
  have hρQ : ρ * c₁ ≤ αQ / 2 := by
    rw [hρ, mul_assoc]
    calc ρ₂ * (ρ₁ * c₁) ≤ 1 * (ρ₁ * c₁) :=
          mul_le_mul_of_nonneg_right hρ₂1 (mul_nonneg hρ₁0.le hc₁.le)
      _ = ρ₁ * c₁ := one_mul _
      _ ≤ αQ / 2 := hρ₁Q
  have hρR : ρ * c₂ ≤ αR / 2 := by
    rw [hρ, mul_assoc]
    calc ρ₂ * (ρ₁ * c₂) ≤ 1 * (ρ₁ * c₂) :=
          mul_le_mul_of_nonneg_right hρ₂1 (mul_nonneg hρ₁0.le hc₂.le)
      _ = ρ₁ * c₂ := one_mul _
      _ ≤ αR / 2 := hρ₁R
  have hρP : ρ * (2 * lP * cr) ≤ 1 := by
    rw [hρ]
    calc ρ₂ * ρ₁ * (2 * lP * cr) = ρ₂ * (2 * (ρ₁ * lP) * cr) := by ring
      _ ≤ 1 := hρ₂P
  -- the constants are now opaque to `isDefEq` (their definitions are
  -- recorded in the `set` equations)
  clear_value αQ αR cr lP ρ₁ ρ₂ ρ
  have hρlP : (0:ℝ) ≤ ρ * lP := mul_nonneg hρ0.le hlP
  have hc₀pos : 0 < cv + ρ * lP := by
    have := mul_pos hρ0 hlPpos
    linarith
  -- `Q(j|k) = Z(j|k) + V_io(x̂(j|k) − x(j))` with `V_io = ½x'Px` rescaled by `ρ`
  -- (`modQfun P ρ`); the paper's `c₀ = c_v + λ̄(P)` with `P` the rescaled
  -- matrix, `c_l = a₁`, `c_d = a₃` (rescaled)
  refine ⟨P, ρ, cv + ρ * lP, ρ * a₁, ρ * a₃,
    hc₀pos, mul_pos hρ0 ha₁, mul_pos hρ0 ha₃, ?_, ?_, ?_⟩
  · -- `eq:QunsInitUB`: the paper's chain — eq:quadbound on `V_io`,
    -- `‖x‖² ≤ 2‖x−a‖² + 2‖a‖²`, eq:rangebound on the feasible deviation,
    -- and the rescaling `2ρλ̄(P)λ̄(Σ₀) ≤ 1` absorbing the prior term; the
    -- paper's `c₀ = c_v + λ̄(P)` (with `P` the rescaled matrix)
    intro a k
    unfold modQfun
    -- stage: identify `eTraj a k 0` with the optimal initial deviation
    have heTraj0 : S.eTraj a k 0 = S.optInit a k := rfl
    rw [heTraj0, norm₂_sq]
    -- stage: bound `V_io` and split `‖x̂₀‖² ≤ 2‖x̂₀ − a‖² + 2‖a‖²`
    have hV_io_bound : quadForm P (S.optInit a k) ≤ lP * (S.optInit a k ⬝ᵥ S.optInit a k) :=
      hbP _
    have hsplit_init : S.optInit a k ⬝ᵥ S.optInit a k
        ≤ 2 * ((S.optInit a k - a) ⬝ᵥ (S.optInit a k - a)) + 2 * (a ⬝ᵥ a) := by
      have hdot_add := dot_add_le_two_mul (S.optInit a k - a) a
      rw [sub_add_cancel] at hdot_add
      exact hdot_add
    -- stage: eq:rangebound on the feasible prior deviation
    have hrange_bound : (S.optInit a k - a) ⬝ᵥ (S.optInit a k - a)
        ≤ cr * (2 * S.priorPen a (S.optInit a k)) := by
      obtain ⟨z, hz⟩ := (S.feasible_iff_range a _).mp (S.optInit_feasible a k)
      unfold priorPen
      rw [hz, quadForm_symmPinv_image S.hSig0]
      linarith [hbr z]
    have hpartial0 : S.partialCost a 0 k = S.priorPen a (S.optInit a k) := by
      unfold partialCost
      simp
    have hZ_bound : S.valueLim a ≤ cv * (a ⬝ᵥ a) := by
      have hbv_a := hbv a
      rw [norm₂_sq] at hbv_a
      exact hbv_a
    have hpen := S.priorPen_nonneg a (S.optInit a k)
    have haa := dot_self_nonneg a
    have hda := dot_self_nonneg (S.optInit a k - a)
    -- stage: assemble the eq:quadbound + split + rangebound chain
    have hquad_bound : (1 / 2) * quadForm P (S.optInit a k)
        ≤ lP * (cr * (2 * S.priorPen a (S.optInit a k))) + lP * (a ⬝ᵥ a) := by
      have hsplit_scaled := mul_le_mul_of_nonneg_left hsplit_init hlP
      have hrange_scaled := mul_le_mul_of_nonneg_left hrange_bound hlP
      nlinarith
    -- stage: absorb the prior term by the second rescaling `2ρλ̄(P)λ̄(Σ₀) ≤ 1`
    have habsorb_prior : ρ * (lP * (cr * (2 * S.priorPen a (S.optInit a k))))
        ≤ S.priorPen a (S.optInit a k) := by
      calc ρ * (lP * (cr * (2 * S.priorPen a (S.optInit a k))))
          = (ρ * (2 * lP * cr)) * S.priorPen a (S.optInit a k) := by ring
        _ ≤ 1 * S.priorPen a (S.optInit a k) :=
            mul_le_mul_of_nonneg_right hρP hpen
        _ = S.priorPen a (S.optInit a k) := one_mul _
    have hquad_scaled := mul_le_mul_of_nonneg_left hquad_bound hρ0.le
    rw [hpartial0]
    nlinarith
  · -- lower bound in `eq:QunsLBUB`: `ρa₁|e|₂² ≤ ρ·V_io(e)`, and `V∞⁰ ≥ V⁰(j|k)`
    intro a k j hjk
    unfold modQfun
    rw [norm₂_sq]
    have hpartial_le_lim := S.partialCost_le_valueLim hC2 a hjk
    have hV_io_lb := (hbounds (S.eTraj a k j)).1
    have hV_io_lb_scaled := mul_le_mul_of_nonneg_left hV_io_lb hρ0.le
    linarith
  · -- `eq:QunsDecrease`: `eq:iioss-dec` along the optimal error trajectory,
    -- the noise energies absorbed into the stage cost through `λ̲(Q⁻¹)`,
    -- `λ̲(R⁻¹)` (eq:quadbound, exact in the Euclidean norm)
    intro a k j
    unfold modQfun
    rw [norm₂_sq]
    -- stage: unfold one step of the error dynamics `e⁺ = A e + (-G) w`
    have herror_step : S.eTraj a k (j + 1)
        = S.A *ᵥ S.eTraj a k j
          + (-S.G) *ᵥ S.optNoise a k j := by
      unfold eTraj
      rw [LQSystem.traj_succ]
      rfl
    -- stage: IOSS dissipation on that step
    have hdiss_step := hdiss (S.eTraj a k j) (S.optNoise a k j)
    rw [← herror_step] at hdiss_step
    have hpartial_step := S.partialCost_succ a j k
    -- stage: expose the stage cost as ½(‖Ce‖²_R⁻¹ + ‖w‖²_Q⁻¹)
    have hstage_eq : S.gStage (S.optInit a k)
        (S.optNoise a k) j
        = (1 / 2) * (quadForm S.Ri (S.C *ᵥ S.eTraj a k j)
          + quadForm S.Qi (S.optNoise a k j)) := by
      -- `S.glq.Ru` is `S.Qi` by construction of `glq`, so rewrite is defeq
      unfold gStage eTraj
      rw [S.quadForm_glq_Qs, show S.glq.Ru = S.Qi from rfl]
    have hQlb := hbQ (S.optNoise a k j)
    have hRlb := hbR (S.C *ᵥ S.eTraj a k j)
    have hω_nn := dot_self_nonneg (S.optNoise a k j)
    have hν_nn := dot_self_nonneg (S.C *ᵥ S.eTraj a k j)
    -- stage: the two rescaling inequalities absorb `ρc₁‖w‖²` and `ρc₂‖Ce‖²`
    have habsorb_Q : ρ * (c₁ * (S.optNoise a k j ⬝ᵥ S.optNoise a k j))
        ≤ αQ / 2 * (S.optNoise a k j ⬝ᵥ S.optNoise a k j) := by
      have := mul_le_mul_of_nonneg_right hρQ hω_nn
      nlinarith
    have habsorb_R : ρ * (c₂ * ((S.C *ᵥ S.eTraj a k j) ⬝ᵥ (S.C *ᵥ S.eTraj a k j)))
        ≤ αR / 2 * ((S.C *ᵥ S.eTraj a k j) ⬝ᵥ (S.C *ᵥ S.eTraj a k j)) := by
      have := mul_le_mul_of_nonneg_right hρR hν_nn
      nlinarith
    have hdiss_scaled := mul_le_mul_of_nonneg_left hdiss_step hρ0.le
    linarith

/-- **`prop:tvkfQuns`** (general coordinates): under C1 ∧ C2 the optimal
estimator admits a modified Q-function (`def:modQ`, `IsModQ`) with
quadratic `K∞`-functions. The Lean exhibits the paper's Q-function
`modQfun P ρ` for the IOSS matrix `P` of C1 and the paper's rescaling
`ρ = ρ₂ρ₁`, with `μ₀(r) = c₀r²`, `μ₁(r) = c_l r²`, `μ₃(r) = c_d r²`
(`modQfun_bounds`). The existential corollary is the private
`exists_modQ_tvkfQuns` (paper-statement fidelity; the proof path uses
this witness-exposing form directly). -/
@[blueprint "prop:tvkfQuns"
  (title := "Modified $Q$-function exists under C1 and C2")
  (latexEnv := "proposition")
  (statement := /-- The time-varying Kalman filter admits a modified $Q$-function (\cref{def:modQ})
    if C1 and C2 hold. Moreover, the $\mc{K}_\infty$-functions $\mu_0, \mu_1, \mu_3$ may be taken as
    quadratic functions. The Lean exhibits the paper's $Q(j \mid k) = V_\infty^0 - V^0(j \mid k) +
    V_\io(\xhat(j \mid k) - x(j))$, for the IOSS matrix $P$ of \cref{eq:iioss-bounds} and the
    paper's rescaling $\rho$. -/)]
theorem modQfun_isModQ (hC1 : S.C1) (hC2 : S.C2) :
    ∃ (P : Matrix (Fin n) (Fin n) ℝ) (ρ c₀ cl cd : ℝ) (hc₀ : 0 < c₀) (hcl : 0 < cl)
      (hcd : 0 < cd), S.IsModQ (S.modQfun P ρ) (ClassKFun.quadratic c₀ hc₀)
        (ClassKFun.quadratic cl hcl) (ClassKFun.quadratic cd hcd) := by
  obtain ⟨P, ρ, c₀, cl, cd, hc₀, hcl, hcd, hinit, hlb, hdec⟩ :=
    S.modQfun_bounds hC1 hC2
  exact ⟨P, ρ, c₀, cl, cd, hc₀, hcl, hcd, hinit, hlb, fun a k j _ => hdec a k j⟩

/-- **`prop:tvkfQuns`, the paper's literal shape**: under C1 ∧ C2 the
estimator admits a modified Q-function with quadratic `K∞`-functions —
the existential form of `modQfun_isModQ`, which exhibits the Q. Retained
for paper-statement fidelity; the proof path uses `modQfun_isModQ`
directly. -/
private theorem exists_modQ_tvkfQuns (hC1 : S.C1) (hC2 : S.C2) :
    ∃ (Q : (Fin n → ℝ) → ℕ → ℕ → ℝ) (c₀ cl cd : ℝ) (hc₀ : 0 < c₀) (hcl : 0 < cl)
      (hcd : 0 < cd), S.IsModQ Q (ClassKFun.quadratic c₀ hc₀)
        (ClassKFun.quadratic cl hcl) (ClassKFun.quadratic cd hcd) := by
  obtain ⟨P, ρ, c₀, cl, cd, hc₀, hcl, hcd, hQ⟩ := S.modQfun_isModQ hC1 hC2
  exact ⟨S.modQfun P ρ, c₀, cl, cd, hc₀, hcl, hcd, hQ⟩

/-! ### `prop:modQgas`: a modified Q-function forces GAS

Stated with the paper's general `K∞` comparison functions `μ₀ μ₁ μ₃`
(`def:modQ`), and proved by both of the paper's arguments: the
*classical* one (uniform global stability by repeated decrease, then
convergence) and the *KL* one (convergence plus the linearity upgrade
`isGAS_of_pointwise`, the paper's column trick). The two share the
convergence core `tendsto_optTerm_of_modQ`. The quadratic-μ version that
`prop:tvkfQuns` supplies is the instance `isGAS_of_modQ_kinf`
(in `Arrival.lean`).

**Note on the classical route.** `IsClassicalGAS`, `ugs_of_modQ`, and
`classicalGAS_of_modQ` formalize the paper's alternative classical proof
of `prop:modQgas` for completeness; the main formal proof path goes
through the KL route (`tendsto_optTerm_of_modQ` → `isGAS_of_modQ_kinf`
in `Arrival.lean`). They are kept public for paper-statement fidelity. -/

/-- **The paper's display, uniform global stability from a modified
Q-function**: `‖x(j) − x̂(j|k)‖ ≤ μ₁⁻¹∘μ₀(‖x(0) − x̄₀‖)` for `j ≤ k`.
Chains `eq:QunsLBUB`, monotonicity of `Q(·|k)` down the horizon by
telescoping `eq:QunsDecrease`, and `eq:QunsInitUB`, then applies `μ₁⁻¹`. -/
lemma ugs_of_modQ (Q : (Fin n → ℝ) → ℕ → ℕ → ℝ) (μ₀ μ₁ μ₃ : KinfFun)
    (hinit : ∀ a k, Q a 0 k ≤ μ₀ (norm₂ a))
    (hlb : ∀ a k j, j ≤ k → μ₁ (norm₂ (S.eTraj a k j)) ≤ Q a j k)
    (hdec : ∀ a k j, j + 1 ≤ k →
      Q a (j + 1) k ≤ Q a j k - μ₃ (norm₂ (S.eTraj a k j)))
    (a : Fin n → ℝ) (k j : ℕ) (hjk : j ≤ k) :
    norm₂ (S.eTraj a k j) ≤ μ₁.inv (μ₀ (norm₂ a)) := by
  -- stage: telescope `eq:QunsDecrease` from `j` down to `0`; each decrement is `≥ 0`
  have hmodQ_antitone : ∀ j ≤ k, Q a j k ≤ Q a 0 k := by
    intro j
    induction j with
    | zero => intro _; exact le_rfl
    | succ j ih =>
      intro hj_succ
      have hstep := hdec a k j hj_succ
      have hμ₃_nn : 0 ≤ μ₃ (norm₂ (S.eTraj a k j)) :=
        μ₃.toClassKFun.nonneg (norm₂_nonneg _)
      have hprev := ih (by omega)
      linarith
  -- stage: chain `μ₁‖e(j|k)‖ ≤ Q(j|k) ≤ Q(0|k) ≤ μ₀‖a‖`, then apply `μ₁⁻¹`
  have hμ₁_le_μ₀ : μ₁ (norm₂ (S.eTraj a k j)) ≤ μ₀ (norm₂ a) :=
    (hlb a k j hjk).trans ((hmodQ_antitone j hjk).trans (hinit a k))
  exact μ₁.le_inv_of_apply_le (norm₂_nonneg _) hμ₁_le_μ₀
set_option maxHeartbeats 400000 in
-- the abstract `htraj`/`hxTT` hypotheses make limit-passing defeq checks pricier
/-- **The convergence core of `prop:modQgas`**, shared by the paper's
classical and KL proofs: under the horizon limits `Q(j|∞)` and the
rollout limits, the limit Q-function is nonincreasing and bounded below,
its decrements vanish, `μ₃(‖x(j)−x̂(j|∞)‖) → 0` forces
`x̂(j|∞) → x(j)` ("apply `μ₃⁻¹`", inverse-free), and the diagonal
transfer `it:xTT` carries this to `x̂(j|j) → x(j)`. -/
theorem tendsto_optTerm_of_modQ (Q : (Fin n → ℝ) → ℕ → ℕ → ℝ)
    (μ₁ μ₃ : KinfFun)
    (hlb : ∀ a k j, j ≤ k → μ₁ (norm₂ (S.eTraj a k j)) ≤ Q a j k)
    (hdec : ∀ a k j, j + 1 ≤ k →
      Q a (j + 1) k ≤ Q a j k - μ₃ (norm₂ (S.eTraj a k j)))
    (hconv : ∀ a j, ∃ L, Tendsto (fun k => Q a j k) atTop (nhds L))
    (htraj : ∀ a j, Tendsto (fun k => S.eTraj a k j) atTop
      (nhds (S.glq.traj (S.optInitLim a) (S.optCtrlLim a) j)))
    (hxTT : ∀ a, Tendsto (fun T => S.optTerm a T
        - S.glq.traj (S.optInitLim a) (S.optCtrlLim a) T) atTop
      (nhds 0))
    (a : Fin n → ℝ) :
    Tendsto (fun T => ‖S.optTerm a T‖) atTop (nhds 0) := by
  classical
  choose Qlim hQlim using hconv
  set eL : ℕ → Fin n → ℝ :=
    fun j => S.glq.traj (S.optInitLim a) (S.optCtrlLim a) j
  -- `μ ∘ ‖·‖` passes to the rollout limit (continuity of `μ` on `[0,∞)`)
  have hμlim : ∀ (μ : KinfFun) (j : ℕ),
      Tendsto (fun k => μ (norm₂ (S.eTraj a k j))) atTop (nhds (μ (norm₂ (eL j)))) := by
    intro μ j
    have hnorm_tendsto : Tendsto (fun k => norm₂ (S.eTraj a k j)) atTop
        (nhdsWithin (norm₂ (eL j)) (Set.Ici 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact (continuous_norm₂.tendsto _).comp (htraj a j)
      · exact Eventually.of_forall fun k => Set.mem_Ici.mpr (norm₂_nonneg _)
    have hμ_cont : ContinuousWithinAt μ.toFun (Set.Ici 0) (norm₂ (eL j)) :=
      μ.continuousOn' _ (Set.mem_Ici.mpr (norm₂_nonneg _))
    exact hμ_cont.tendsto.comp hnorm_tendsto
  -- limit lower bound: `μ₁(‖x(j)−x̂(j|∞)‖) ≤ Q(j|∞)`
  have hlbL : ∀ j, μ₁ (norm₂ (eL j)) ≤ Qlim a j := by
    intro j
    refine le_of_tendsto_of_tendsto (hμlim μ₁ j) (hQlim a j) ?_
    filter_upwards [eventually_ge_atTop j] with k hk
    exact hlb a k j hk
  -- limit decrease: `Q(j+1|∞) ≤ Q(j|∞) − μ₃(‖x(j)−x̂(j|∞)‖)`
  have hdecL : ∀ j, Qlim a (j + 1) ≤ Qlim a j - μ₃ (norm₂ (eL j)) := by
    intro j
    refine le_of_tendsto_of_tendsto (hQlim a (j + 1))
      ((hQlim a j).sub (hμlim μ₃ j)) ?_
    filter_upwards [eventually_ge_atTop (j + 1)] with k hk
    exact hdec a k j hk
  -- `Q(·|∞)` is nonincreasing and bounded below by zero, hence convergent
  have hanti : Antitone (Qlim a) := by
    refine antitone_nat_of_succ_le fun j => ?_
    have hdecL_j := hdecL j
    have hμ₃_nn : 0 ≤ μ₃ (norm₂ (eL j)) := μ₃.toClassKFun.nonneg (norm₂_nonneg _)
    linarith
  have hbdd : ∀ j, 0 ≤ Qlim a j := fun j =>
    (μ₁.toClassKFun.nonneg (norm₂_nonneg _)).trans (hlbL j)
  have hQconv : Tendsto (Qlim a) atTop (nhds (⨅ j, Qlim a j)) :=
    tendsto_atTop_ciInf hanti ⟨0, fun x ⟨j, hj⟩ => hj ▸ hbdd j⟩
  -- stage: the decrements `Q(j|∞) − Q(j+1|∞)` vanish
  have hdiff : Tendsto (fun j => Qlim a j - Qlim a (j + 1)) atTop
      (nhds 0) := by
    have hshift := hQconv.sub (hQconv.comp (tendsto_add_atTop_nat 1))
    simpa using hshift
  -- stage: apply `μ₃⁻¹`: `‖x(j)−x̂(j|∞)‖ ≤ μ₃⁻¹(Q(j|∞) − Q(j+1|∞))`, and
  -- the right side goes to `μ₃⁻¹(0) = 0` by continuity of `μ₃⁻¹`
  have hdiff_nn : ∀ j, 0 ≤ Qlim a j - Qlim a (j + 1) := fun j => by
    have hdecL_j := hdecL j
    have hμ₃_nn : 0 ≤ μ₃ (norm₂ (eL j)) := μ₃.toClassKFun.nonneg (norm₂_nonneg _)
    linarith
  have hbound_by_inv : ∀ j, norm₂ (eL j) ≤ μ₃.inv (Qlim a j - Qlim a (j + 1)) := fun j =>
    μ₃.le_inv_of_apply_le (norm₂_nonneg _) (by have := hdecL j; linarith)
  have hinv_tendsto : Tendsto (fun j => μ₃.inv (Qlim a j - Qlim a (j + 1))) atTop (nhds 0) := by
    have hdiff_within : Tendsto (fun j => Qlim a j - Qlim a (j + 1)) atTop
        (nhdsWithin 0 (Set.Ici 0)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hdiff, Eventually.of_forall fun j => Set.mem_Ici.mpr (hdiff_nn j)⟩
    have hcomp := (μ₃.inv_continuousOn 0 (Set.mem_Ici.mpr le_rfl)).tendsto.comp hdiff_within
    rwa [μ₃.inv_zero] at hcomp
  have heL_norm₂_tendsto : Tendsto (fun j => norm₂ (eL j)) atTop (nhds 0) :=
    squeeze_zero (fun j => norm₂_nonneg _) hbound_by_inv hinv_tendsto
  have heL_norm_tendsto : Tendsto (fun j => ‖eL j‖) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_norm₂_zero_iff.mp heL_norm₂_tendsto)
  -- stage: transfer to the diagonal by `it:xTT`, via `‖x̂(T)‖ ≤ ‖x̂(T) − eL T‖ + ‖eL T‖`
  have htriangle : ∀ T, ‖S.optTerm a T‖ ≤ ‖S.optTerm a T - eL T‖ + ‖eL T‖ := by
    intro T
    calc ‖S.optTerm a T‖ = ‖S.optTerm a T - eL T + eL T‖ := by
          congr 1
          module
      _ ≤ ‖S.optTerm a T - eL T‖ + ‖eL T‖ := norm_add_le _ _
  have hsum_to_zero : Tendsto (fun T => ‖S.optTerm a T - eL T‖ + ‖eL T‖)
      atTop (nhds 0) := by
    have hxTT_norm := (tendsto_zero_iff_norm_tendsto_zero.mp (hxTT a)).add heL_norm_tendsto
    simpa using hxTT_norm
  exact squeeze_zero (fun T => norm_nonneg _) htriangle hsum_to_zero

/-- **`def:classicalGAS`**: (1) for every `ε > 0` there is `δ > 0` with
`‖x(k) − x̂(k)‖ ≤ ε` for all `k` whenever `‖x(0) − x̄₀‖ ≤ δ`; (2)
`‖x(k) − x̂(k)‖ → 0` for all `x(0), x̄₀`. -/
@[blueprint "def:classicalGAS"
  (title := "GAS estimation (classical)")
  (latexEnv := "definition")
  (statement := /-- An estimator is GAS (classical) if (1) for every $\eps > 0$ there exists $\delta
    > 0$ such that $\norm{x(k) - \xhat(k)} \leq \eps$ for all $k \geq 0$ whenever $\norm{x(0) -
    \ox_0} \leq \delta$, and (2) $\norm{x(k) - \xhat(k)} \tends 0$ as $k \tends \infty$ for all
    $x(0), \ox_0$. -/)]
def IsClassicalGAS : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (a : Fin n → ℝ) (k : ℕ), norm₂ a ≤ δ → norm₂ (S.optTerm a k) ≤ ε) ∧
  ∀ a : Fin n → ℝ, Tendsto (fun k => norm₂ (S.optTerm a k)) atTop (nhds 0)

/-- **`prop:modQgas`, the paper's classical proof**: uniform global
stability (`ugs_of_modQ`, hence the `ε–δ` clause with the paper's
`δ := μ₀⁻¹(μ₁(ε))`) plus the convergence core. -/
theorem classicalGAS_of_modQ (Q : (Fin n → ℝ) → ℕ → ℕ → ℝ)
    (μ₀ μ₁ μ₃ : KinfFun) (hQ : S.IsModQ Q μ₀ μ₁ μ₃)
    (hconv : ∀ a j, ∃ L, Tendsto (fun k => Q a j k) atTop (nhds L))
    (htraj : ∀ a j, Tendsto (fun k => S.eTraj a k j) atTop
      (nhds (S.glq.traj (S.optInitLim a) (S.optCtrlLim a) j)))
    (hxTT : ∀ a, Tendsto (fun T => S.optTerm a T
        - S.glq.traj (S.optInitLim a) (S.optCtrlLim a) T) atTop
      (nhds 0)) :
    S.IsClassicalGAS := by
  refine ⟨fun ε hε => ?_, fun a => tendsto_norm₂_zero_iff.mpr
    (tendsto_zero_iff_norm_tendsto_zero.mpr
      (S.tendsto_optTerm_of_modQ Q μ₁ μ₃ hQ.2.1 hQ.2.2 hconv htraj hxTT a))⟩
  -- the paper's `δ := μ₀⁻¹(μ₁(ε))`
  have hμ₁ε : 0 ≤ μ₁ ε := μ₁.toClassKFun.nonneg hε.le
  refine ⟨μ₀.inv (μ₁ ε), ?_, fun a k ha => ?_⟩
  · -- `μ₀⁻¹(μ₁ ε) > 0` since `μ₁ ε > 0` and `μ₀(0) = 0`
    rcases eq_or_lt_of_le (μ₀.inv_nonneg hμ₁ε) with hinv_zero | hinv_pos
    · exfalso
      have hμ₀_at_inv := μ₀.apply_inv hμ₁ε
      rw [← hinv_zero, show μ₀ 0 = 0 from μ₀.map_zero'] at hμ₀_at_inv
      exact (μ₁.toClassKFun.pos hε).ne hμ₀_at_inv
    · exact hinv_pos
  · -- from `ugs_of_modQ`: `‖x̂(k)‖ ≤ μ₁⁻¹(μ₀ ‖a‖) ≤ μ₁⁻¹(μ₀(μ₀⁻¹(μ₁ ε))) = ε`
    have hbound_by_μ₁inv : norm₂ (S.optTerm a k) ≤ μ₁.inv (μ₀ (norm₂ a)) :=
      S.ugs_of_modQ Q μ₀ μ₁ μ₃ hQ.1 hQ.2.1 hQ.2.2 a k k le_rfl
    have hμ₀_mono : μ₀ (norm₂ a) ≤ μ₀ (μ₀.inv (μ₁ ε)) :=
      μ₀.toClassKFun.mono (norm₂_nonneg _) ha
    rw [μ₀.apply_inv hμ₁ε] at hμ₀_mono
    have hμ₁inv_mono := μ₁.inv_mono (μ₀.toClassKFun.nonneg (norm₂_nonneg _)) hμ₀_mono
    rw [μ₁.inv_apply hε.le] at hμ₁inv_mono
    exact hbound_by_μ₁inv.trans hμ₁inv_mono

/-! ### The `KL`-form of GAS (`def:GAS`) -/

/-- The paper's `def:GAS`, in the product `KL`-form `β(r,k) = α(k)·r`
that linearity affords: an `L`-function rate. -/
@[blueprint "def:GAS:kl"
  (title := "GAS, KL form with a linear rate")
  (latexEnv := "definition")
  (statement := /-- The KL form of \cref{def:GAS} with a linear rate: $\beta(r, k) = \alpha(k)\, r$
    with $\alpha$ nonincreasing and $\alpha(k) \tends 0$. -/)]
def IsGASkl : Prop :=
  ∃ α : ℕ → ℝ, Antitone α ∧ Tendsto α atTop (nhds 0) ∧
    ∀ (k : ℕ) (a : Fin n → ℝ), norm₂ (S.optTerm a k) ≤ α k * norm₂ a

/-- The `σ`-form and the monotone-`KL` form of GAS agree (monotonize
the rate by tail suprema). -/
theorem isGAS_iff_kl : S.IsGAS ↔ S.IsGASkl := by
  rw [S.isGAS_iff_sigma]
  constructor
  · rintro ⟨σ, hσ0, hσb⟩
    -- monotonize: majorize σ by an antitone positive rate via tail suprema
    obtain ⟨α, _hpos, hanti, hα0, hle⟩ := exists_antitone_rate hσ0
    refine ⟨α, hanti, hα0, fun k a => ?_⟩
    -- bound: `‖x̂(k)‖ ≤ σ(k)·‖a‖ ≤ α(k)·‖a‖`
    have hσ_bound := hσb k a
    have hα_dominates : σ k * norm₂ a ≤ α k * norm₂ a :=
      mul_le_mul_of_nonneg_right (hle k) (norm₂_nonneg a)
    linarith
  · rintro ⟨α, _hanti, hα0, hαb⟩
    exact ⟨α, hα0, fun T a => hαb T a⟩

end GeneralSystem

end Estimation
