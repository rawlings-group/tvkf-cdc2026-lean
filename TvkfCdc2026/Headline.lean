import RawLeans.Estimation.ArrivalCost
import RawLeans.Estimation.EstimateCoordinates
import RawLeans.Estimation.Necessity
import RawLeans.LinearSystems.Spectral.CayleyHamilton
import TvkfCdc2026.QFunction

/-!
# `prop:tvkf` (Rawlings, Quah, Müller 2026)

The time-varying Kalman filter is asymptotically stable iff C1 ∧ C2.

Sufficiency is the paper's Q-function route: `prop:tvkfQuns` constructs
the modified Q-function and `prop:modQgas` turns it into GAS, by the
paper's KL proof on the filter error `M(k)`. Necessity is the library's
`C1_of_isGAS` and the pinned-kernel argument
`priorKerDisjointUUC_of_isGAS_of_gramian_growth`, supplied with the paper's `eq:gramian`
(RawLeans' `LinearSystems.gramian_growth`, the paper's Cayley–Hamilton route).
-/

namespace Estimation

open Matrix LinearSystems

namespace GeneralSystem

variable {n m p : ℕ} (S : GeneralSystem n m p)

/-! ### The paper's KL proof, natively on `M(k)`

`prop:modQgas`, KL version, as written: `ê(k) = M(k)ê(0)`; pointwise
convergence for every `ê(0)` and the standard-basis columns give
`M(k) → 0`; a convergent sequence is uniformly bounded (`M̄`, the paper's
`K(ε)` digression); `α(k) := sup_{j≥k}‖M(j)‖` is an `L`-function; and
`β(r,k) = r·α(k)` is the `KL` bound. Nothing here passes through the
optimizer — it runs on the very matrix the paper's `M(k)` denotes. -/

/-- **The paper's `M̄`**: a convergent sequence is uniformly
bounded — past `K(ε)` the norm is below `1`, and the finitely many
earlier terms are bounded by their sum. -/
theorem exists_kfErrTrans_norm_bound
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
theorem isGAS_of_modQ_kinf (hC1 : S.IsDetectable) (hC2 : S.PriorKerDisjointUUC)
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
    simpa only [S.optTerm_eq_kfErrTrans_mulVec] using hoptTerm_norm₂
  -- stage: the column trick promotes pointwise convergence to `‖M(k)‖ → 0`,
  -- then `α(k) = sup_{j≥k}‖M(j)‖₂` is the KL rate
  have hM := tendsto_opNorm₂_of_forall_tendsto_mulVec hpt
  obtain ⟨_, hα_tendsto, hα_bound⟩ := S.kfRate_spec hM
  rw [S.isGAS_iff_isGASsigma]
  refine ⟨S.kfRate, hα_tendsto, fun T a => ?_⟩
  rw [S.optTerm_eq_kfErrTrans_mulVec]
  calc norm₂ (S.kfErrTrans T *ᵥ a) ≤ opNorm₂ (S.kfErrTrans T) * norm₂ a :=
        norm₂_mulVec_le _ _
    _ ≤ S.kfRate T * norm₂ a :=
        mul_le_mul_of_nonneg_right (hα_bound T) (norm₂_nonneg _)

/-- **`prop:tvkf`, optimizer form, by the paper's Q-function route**:
the optimal estimator is GAS iff C1 ∧ C2 — sufficiency through
`prop:tvkfQuns` + `prop:modQgas` (the KL proof on `M(k)`), necessity
through the direct arguments. -/
theorem prop_tvkf_optimizer : S.IsGAS ↔ S.IsDetectable ∧ S.PriorKerDisjointUUC := by
  constructor
  · -- necessity: C1 from an unobservable eigenvector; C2 by the pinned-kernel
    -- argument, with `eq:gramian` proved the paper's way (Cayley–Hamilton)
    intro h
    have hC1 := S.isDetectable_of_isGAS h
    exact ⟨hC1, S.priorKerDisjointUUC_of_isGAS_of_gramian_growth gramian_growth hC1 h⟩
  · rintro ⟨hC1, hC2⟩
    -- prop:tvkfQuns supplies the paper's Q-function with quadratic μ's …
    obtain ⟨P, ρ, c₀, cl, cd, hc₀, hcl, hcd, hQ⟩ := S.modQfun_isModQ hC1 hC2
    -- … whose horizon limits Q(j|∞) exist by it:zlim (the sentence in the
    -- paper's proof of prop:tvkf) …
    have hconv := S.modQfun_conv hC2 P ρ
    -- … and prop:modQgas under C1 ∧ C2 gives GAS
    let μ₀ := KinfFun.quadratic c₀ hc₀
    let μ₁ := KinfFun.quadratic cl hcl
    let μ₃ := KinfFun.quadratic cd hcd
    exact S.isGAS_of_modQ_kinf hC1 hC2 (S.modQfun P ρ) μ₀ μ₁ μ₃ hQ hconv

/-! ### `prop:tvkf` on the estimator of `ℙ_T`

The paper poses stability (`def:GAS`) on the time-varying optimal estimate
`x̂(T|T)`, the terminal state of the solution of `ℙ_T` (`lem:semiPT`), in the
paper's decision variables `χ(0)`, `ω`. `IsGASPT` is that definition;
`isGASPT_iff_isGAS` identifies it with `IsGAS`, the same bound read on the
optimizer in error coordinates, through `χ = x − e`: every solution of `ℙ_T`
is the optimizer (`chiOpt_unique`, on `chiCost_eq_cost`), and the optimizer
solves `ℙ_T` (`lem:exist`). -/

/-- `(χ(0), ω)` solves `ℙ_T` for the initial state `x(0)` and the prior
`x̄₀`: it satisfies the constraint and no feasible pair has a smaller
cost `V_T`. -/
def SolvesPT (x₀ xbar : Fin n → ℝ) (T : ℕ) (χ₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ) :
    Prop :=
  S.ChiFeasible xbar χ₀ ∧
    ∀ (χ₀' : Fin n → ℝ) (ω' : ℕ → Fin m → ℝ), S.ChiFeasible xbar χ₀' →
      S.chiCost x₀ xbar χ₀ ω T ≤ S.chiCost x₀ xbar χ₀' ω' T

/-- **`def:GAS` for the estimator of `ℙ_T`**: `ℙ_T` has a solution for all
`x(0)`, `x̄₀`, `T`, and a class-`KL` function `β` bounds
`‖x(T) − x̂(T|T)‖₂ ≤ β(‖x(0) − x̄₀‖₂, T)` for every solution, with
`x(T) = A^T x(0)`. -/
def IsGASPT : Prop :=
  (∀ (x₀ xbar : Fin n → ℝ) (T : ℕ), ∃ χ₀ ω, S.SolvesPT x₀ xbar T χ₀ ω) ∧
    ∃ β : KLFun, ∀ (x₀ xbar : Fin n → ℝ) (T : ℕ) (χ₀ : Fin n → ℝ)
      (ω : ℕ → Fin m → ℝ), S.SolvesPT x₀ xbar T χ₀ ω →
        norm₂ (S.A ^ T *ᵥ x₀ - S.chiTraj χ₀ ω T) ≤ β (norm₂ (x₀ - xbar)) T

/-- The optimizer satisfies the constraint of `ℙ_T`. -/
lemma chiFeasible_chiOpt (x₀ xbar : Fin n → ℝ) (T : ℕ) :
    S.ChiFeasible xbar (S.chiOpt x₀ xbar T) := by
  obtain ⟨z, hz⟩ := (S.feasible_iff_range _ _).mp (S.optInit_feasible (x₀ - xbar) T)
  refine ⟨-z, ?_⟩
  rw [mulVec_neg, ← hz, chiOpt]
  abel

/-- **`lem:exist` in the paper's variables**: the optimizer
`(x̂(0|T), ŵ(·|T))` solves `ℙ_T`. -/
theorem solvesPT_chiOpt (x₀ xbar : Fin n → ℝ) (T : ℕ) :
    S.SolvesPT x₀ xbar T (S.chiOpt x₀ xbar T) (S.chiOptCtrl x₀ xbar T) := by
  refine ⟨S.chiFeasible_chiOpt x₀ xbar T, fun χ₀' ω' hfeas' => ?_⟩
  rw [S.chiCost_chiOpt]
  exact S.value_le_chiCost hfeas' ω' T

/-- **Every solution of `ℙ_T` ends at the optimizer**: the estimation error
`x(T) − χ(T)` of a solution is the optimal terminal error of the error
coordinates, `optTerm (x(0) − x̄₀) T`. -/
theorem sub_chiTraj_eq_optTerm {x₀ xbar χ₀ : Fin n → ℝ} {ω : ℕ → Fin m → ℝ} {T : ℕ}
    (h : S.SolvesPT x₀ xbar T χ₀ ω) :
    S.A ^ T *ᵥ x₀ - S.chiTraj χ₀ ω T = S.optTerm (x₀ - xbar) T := by
  -- a solution attains the value, so it is the optimizer (uniqueness)
  have hmin : S.chiCost x₀ xbar χ₀ ω T = S.value (x₀ - xbar) T := by
    refine le_antisymm ?_ (S.value_le_chiCost h.1 ω T)
    rw [← S.chiCost_chiOpt]
    exact h.2 _ _ (S.chiFeasible_chiOpt x₀ xbar T)
  obtain ⟨hinit, hnoise⟩ := S.chiOpt_unique h.1 hmin
  -- and its error trajectory is the optimal one: `x(0) − x̂(0|T) = ê(0|T)`
  have hinit_error : x₀ - χ₀ = S.optInit (x₀ - xbar) T := by
    rw [hinit, chiOpt]
    abel
  rw [S.sub_chiTraj_eq_traj, hinit_error, optTerm]
  exact S.errLQ.traj_congr _ hnoise

/-- `def:GAS` posed on `ℙ_T` is `IsGAS`, the bound on the optimizer. -/
theorem isGASPT_iff_isGAS : S.IsGASPT ↔ S.IsGAS := by
  constructor
  · -- read the bound at `x(0) = a`, `x̄₀ = 0`, on the optimizer
    rintro ⟨_, β, hβ⟩
    refine ⟨β, fun T a => ?_⟩
    have hbound := hβ a 0 T _ _ (S.solvesPT_chiOpt a 0 T)
    rwa [S.sub_chiTraj_eq_optTerm (S.solvesPT_chiOpt a 0 T), sub_zero] at hbound
  · rintro ⟨β, hβ⟩
    refine ⟨fun x₀ xbar T => ⟨_, _, S.solvesPT_chiOpt x₀ xbar T⟩,
      β, fun x₀ xbar T χ₀ ω h => ?_⟩
    rw [S.sub_chiTraj_eq_optTerm h]
    exact hβ T (x₀ - xbar)

/-- **`prop:tvkf`** (`def:GAS` on the estimator of `ℙ_T`): the time-varying
linear optimal estimator is asymptotically stable if and only if C1 and C2
hold. -/
theorem prop_tvkf_PT : S.IsGASPT ↔ S.IsDetectable ∧ S.PriorKerDisjointUUC :=
  S.isGASPT_iff_isGAS.trans S.prop_tvkf_optimizer

/-- **`prop:tvkf`**, the paper's literal headline: the time-varying
Kalman filter is asymptotically stable iff C1 ∧ C2. -/
theorem prop_tvkf : S.IsGASkf ↔ S.IsDetectable ∧ S.PriorKerDisjointUUC := by
  rw [S.isGASkf_iff_isGAS]
  exact S.prop_tvkf_optimizer

/-- `prop:tvkf` in the KL formulation of `def:GAS`, on the filter
error: `‖M(k)a‖₂ ≤ α(k)‖a‖₂` with `α` an `L`-function — the same
`M(k)`-route KL bound as `prop_tvkf_optimizer`, read on the filter
error through `lem:semiPT`. -/
theorem prop_tvkf_kl :
    (∃ α : ℕ → ℝ, Antitone α ∧ Filter.Tendsto α Filter.atTop (nhds 0) ∧
      ∀ (k : ℕ) (a : Fin n → ℝ), norm₂ (S.kfErrTrans k *ᵥ a) ≤ α k * norm₂ a)
      ↔ S.IsDetectable ∧ S.PriorKerDisjointUUC := by
  constructor
  · rintro ⟨α, _hanti, h0, hb⟩
    exact S.prop_tvkf.mp ⟨α, h0, hb⟩
  · intro h
    obtain ⟨α, hanti, h0, hb⟩ := S.isGAS_iff_isGASkl.mp (S.prop_tvkf_optimizer.mpr h)
    exact ⟨α, hanti, h0, fun k a => by rw [← S.optTerm_eq_kfErrTrans_mulVec]; exact hb k a⟩

end GeneralSystem

end Estimation
