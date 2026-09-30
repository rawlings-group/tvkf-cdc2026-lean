import Mathlib

/-!
# The estimation problem `ℙ_T`, its stability, and the conditions C1, C2

The definitions needed to state the main result of

  J. B. Rawlings, T. Quah, M. A. Müller, *On asymptotic stability of the
  time-varying Kalman filter for unstabilizable linear systems: an
  optimization perspective* (submitted to the 2026 IEEE CDC):

the linear system data; the optimization problem `ℙ_T` of the paper's
Lemma on semidefinite initial variance, whose solution is the time-varying
optimal estimate `x̂(T|T)` (the pseudo-inverse `Σ₀† = U₁ Σ̃₀⁻¹ U₁'` and the
constraint `U₂'(χ(0) − x̄₀) = 0` from the eigendecomposition of `Σ₀`); global
asymptotic stability of that estimator in the `KL` form of the paper's
definition; and the two conditions — C1, detectability of `(A, C)`, and C2,
the kernel of `Σ₀` meets the unstable, uncontrollable subspace of `(A, G)`
only at the origin.

Everything here is stated over Mathlib alone. Matrices are real,
`n × n` state, `m` noise inputs, `p` outputs; `Aᵀ` is the transpose,
`M *ᵥ v` the matrix–vector product, `x ⬝ᵥ y` the dot product. The names
are those of the formalization (`Estimation.GeneralSystem` in the
LeanForControl library), so the statement reads as it does there.
-/

namespace KalmanStability

open Matrix Filter

/-- The Euclidean norm `‖x‖₂ = √(x ⬝ᵥ x)` of a real vector. -/
noncomputable def norm₂ {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := Real.sqrt (x ⬝ᵥ x)

/-- Entrywise complexification of a real matrix. -/
def complexify {ι κ : Type*} (A : Matrix ι κ ℝ) : Matrix ι κ ℂ := A.map Complex.ofReal

/-- Entrywise complexification of a real vector. -/
def complexifyVec {ι : Type*} (v : ι → ℝ) : ι → ℂ := fun i => (v i : ℂ)

/-- **Detectability** of a pair `(A, C)`: for every eigenvalue `μ` of `A`
with `|μ| ≥ 1`, the only eigenvector `v` with `C v = 0` is `v = 0` — every
unstable mode is observable. -/
def IsDetectable {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℂ) (C : Matrix κ ι ℂ) : Prop :=
  ∀ (μ : ℂ) (v : ι → ℂ), 1 ≤ ‖μ‖ → A *ᵥ v = μ • v → C *ᵥ v = 0 → v = 0

/-- The stable factor of the characteristic polynomial of a complex matrix:
the product of `X − μ` over the roots `μ`, with multiplicity, that lie in
the open unit disc. -/
noncomputable def charpolyStable {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : Polynomial ℂ :=
  ((M.charpoly.roots.filter (fun μ => ‖μ‖ < 1)).map
    (fun μ => Polynomial.X - Polynomial.C μ)).prod

/-- The **stable subspace** of a real matrix `A`: the real vectors annihilated
by the stable factor of the characteristic polynomial — the real generalized
eigenvectors for the eigenvalues in the open unit disc, i.e. the initial
states whose free response `Aᵏ v` decays. -/
noncomputable def stableSubspace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Submodule ℝ (Fin d → ℝ) where
  carrier := {v | Polynomial.aeval (complexify A) (charpolyStable (complexify A)) *ᵥ
    complexifyVec v = 0}
  add_mem' := by
    intro u v hu hv
    have h : complexifyVec (u + v) = complexifyVec u + complexifyVec v := by
      funext i; simp [complexifyVec]
    simp only [Set.mem_ofPred_eq] at hu hv ⊢
    rw [h, mulVec_add, hu, hv, add_zero]
  zero_mem' := by
    have h : complexifyVec (0 : Fin d → ℝ) = 0 := by funext i; simp [complexifyVec]
    simp only [Set.mem_ofPred_eq]
    rw [h, mulVec_zero]
  smul_mem' := by
    intro c v hv
    have h : complexifyVec (c • v) = (c : ℂ) • complexifyVec v := by
      funext i; simp [complexifyVec]
    simp only [Set.mem_ofPred_eq] at hv ⊢
    rw [h, mulVec_smul, hv, smul_zero]

section Subspaces

variable {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (G : Matrix (Fin d) (Fin k) ℝ)

/-- The reachability map of `(A, G)`: `(u₀, …, u_{d−1}) ↦ ∑ⱼ Aʲ G uⱼ`, the
state reached from the origin in `d` steps. -/
noncomputable def reachMap : (Fin d → Fin k → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun us := ∑ j : Fin d, (A ^ (j : ℕ) * G) *ᵥ us j
  map_add' us vs := by
    simp only [Pi.add_apply, Matrix.mulVec_add, Finset.sum_add_distrib]
  map_smul' c us := by
    simp only [Pi.smul_apply, Matrix.mulVec_smul, RingHom.id_apply, Finset.smul_sum]

/-- The reachable (controllable) subspace of `(A, G)`: the column space of
`[G, A G, …, Aᵈ⁻¹ G]`. -/
noncomputable def reachableSubspace : Submodule ℝ (Fin d → ℝ) :=
  LinearMap.range (reachMap A G)

/-- The stabilizable subspace of `(A, G)`: the reachable subspace plus the
stable subspace of `A`. -/
noncomputable def stabilizableSubspace : Submodule ℝ (Fin d → ℝ) :=
  reachableSubspace A G ⊔ stableSubspace A

/-- The **unstable, uncontrollable subspace** of `(A, G)`: the orthogonal
complement (for the dot product) of the stabilizable subspace. -/
noncomputable def unstableUncontrollableSubspace : Submodule ℝ (Fin d → ℝ) where
  carrier := {v | ∀ u ∈ stabilizableSubspace A G, u ⬝ᵥ v = 0}
  add_mem' ha hb u hu := by rw [dotProduct_add, ha u hu, hb u hu, add_zero]
  zero_mem' _ _ := dotProduct_zero _
  smul_mem' c v hv u hu := by rw [dotProduct_smul, hv u hu, smul_zero]

end Subspaces

/-- `β(r, k)` is a **`KL`-function** (its values at `r < 0` play no role): for each `k`, `r ↦ β(r, k)` is
class `K` (continuous and strictly increasing on `[0, ∞)`, zero at zero), and
for each `r ≥ 0`, `k ↦ β(r, k)` is nonincreasing and tends to zero. -/
def IsKL (β : ℝ → ℕ → ℝ) : Prop :=
  (∀ k, β 0 k = 0 ∧ StrictMonoOn (fun r => β r k) (Set.Ici 0) ∧
      ContinuousOn (fun r => β r k) (Set.Ici 0)) ∧
    ∀ r, 0 ≤ r → Antitone (fun k => β r k) ∧ Tendsto (fun k => β r k) atTop (nhds 0)

/-- The linear system of the paper, `x⁺ = A x + G w`, `y = C x + v`, with the
initial variance `Σ₀ ≥ 0` and the noise penalties `Q⁻¹ > 0` (process noise)
and `R⁻¹ > 0` (measurement noise). -/
structure GeneralSystem (n m p : ℕ) where
  /-- State matrix. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Noise input matrix. -/
  G : Matrix (Fin n) (Fin m) ℝ
  /-- Output matrix. -/
  C : Matrix (Fin p) (Fin n) ℝ
  /-- The initial variance `Σ₀`. -/
  Sig0 : Matrix (Fin n) (Fin n) ℝ
  /-- Process-noise penalty `Q⁻¹`. -/
  Qi : Matrix (Fin m) (Fin m) ℝ
  /-- Measurement-noise penalty `R⁻¹`. -/
  Ri : Matrix (Fin p) (Fin p) ℝ
  /-- `Σ₀ ≥ 0`. -/
  hSig0 : Sig0.PosSemidef
  /-- `Q > 0`. -/
  hQi : Qi.PosDef
  /-- `R > 0`. -/
  hRi : Ri.PosDef

namespace GeneralSystem

variable {n m p : ℕ} (S : GeneralSystem n m p)

/-! ### The estimation problem `ℙ_T` -/

/-- `‖v‖²_P = v' P v`, the squared norm of `v` weighted by the matrix `P`. -/
def wsq {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ := v ⬝ᵥ (P *ᵥ v)

/-- The orthogonal matrix `U` of the eigendecomposition `Σ₀ = U diag(λ) U'`
(Mathlib's spectral theorem): its `i`-th column is a unit eigenvector of `Σ₀`
for the eigenvalue `λᵢ`, and the columns are orthonormal. -/
noncomputable def sig0U : Matrix (Fin n) (Fin n) ℝ :=
  (S.hSig0.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)

/-- The eigenvalues `λᵢ` of `Σ₀`, the `i`-th for the `i`-th column of `U`. -/
noncomputable def sig0Eig : Fin n → ℝ := S.hSig0.1.eigenvalues

/-- `U₁`: the columns of `U` for the nonzero eigenvalues of `Σ₀`. -/
noncomputable def U₁ : Matrix (Fin n) {i : Fin n // S.sig0Eig i ≠ 0} ℝ :=
  S.sig0U.submatrix id Subtype.val

/-- `U₂`: the columns of `U` for the zero eigenvalues of `Σ₀`, an orthonormal
basis of its null space. -/
noncomputable def U₂ : Matrix (Fin n) {i : Fin n // S.sig0Eig i = 0} ℝ :=
  S.sig0U.submatrix id Subtype.val

/-- `Σ̃₀`: the diagonal matrix of the nonzero eigenvalues of `Σ₀`, so that
`Σ₀ = [U₁ U₂] diag(Σ̃₀, 0) [U₁ U₂]' = U₁ Σ̃₀ U₁'`. -/
noncomputable def sig0Tilde :
    Matrix {i : Fin n // S.sig0Eig i ≠ 0} {i : Fin n // S.sig0Eig i ≠ 0} ℝ :=
  diagonal fun i => S.sig0Eig i

/-- The pseudo-inverse `Σ₀† = U₁ Σ̃₀⁻¹ U₁'`. -/
noncomputable def sig0Pinv : Matrix (Fin n) (Fin n) ℝ :=
  S.U₁ * S.sig0Tilde⁻¹ * S.U₁ᵀ

/-- The estimate trajectory `χ⁺ = A χ + G ω` from the initial estimate `χ(0)`,
driven by the process-noise estimates `ω(0), ω(1), …`. -/
noncomputable def chiTraj (χ₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ) : ℕ → Fin n → ℝ
  | 0 => χ₀
  | k + 1 => S.A *ᵥ chiTraj χ₀ ω k + S.G *ᵥ ω k

/-- The nominal measurements `y(k) = C Aᵏ x(0)` (eq:nommeas): the outputs of
the system `x⁺ = A x`, `y = C x` without disturbances, from the initial
state `x(0)`. -/
noncomputable def nominalY (x₀ : Fin n → ℝ) (k : ℕ) : Fin p → ℝ :=
  S.C *ᵥ (S.A ^ k *ᵥ x₀)

/-- The measurement-noise estimate `ν(k) = y(k) − C χ(k)`. -/
noncomputable def chiResid (x₀ χ₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ) (k : ℕ) :
    Fin p → ℝ :=
  S.nominalY x₀ k - S.C *ᵥ S.chiTraj χ₀ ω k

/-- The objective of `ℙ_T`,
`V_T = ℓ_x(χ(0) − x̄₀) + Σ_{k=0}^{T−1} ℓ(ω(k), ν(k))` with
`ℓ_x(e) = ½‖e‖²_{Σ₀†}` and `ℓ(w, v) = ½(‖w‖²_{Q⁻¹} + ‖v‖²_{R⁻¹})`, for the
initial state `x(0)` (through the measurements) and the prior estimate
`x̄₀`. Only `ω(0), …, ω(T−1)` enter. -/
noncomputable def chiCost (x₀ xbar χ₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ) (T : ℕ) : ℝ :=
  (1 / 2) * wsq S.sig0Pinv (χ₀ - xbar)
    + ∑ k ∈ Finset.range T,
        (1 / 2) * (wsq S.Qi (ω k) + wsq S.Ri (S.chiResid x₀ χ₀ ω k))

/-- The equality constraint of `ℙ_T`: `U₂'(χ(0) − x̄₀) = 0`. -/
def ChiFeasible (xbar χ₀ : Fin n → ℝ) : Prop :=
  S.U₂ᵀ *ᵥ (χ₀ - xbar) = 0

/-- `(χ(0), ω)` **solves `ℙ_T`**: it satisfies the constraint and attains
the minimum of `V_T` over every `(χ(0)', ω')` that satisfies it. Its
terminal estimate `χ(T)` is `x̂(T|T)`. -/
def SolvesPT (x₀ xbar : Fin n → ℝ) (T : ℕ) (χ₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ) :
    Prop :=
  S.ChiFeasible xbar χ₀ ∧
    ∀ (χ₀' : Fin n → ℝ) (ω' : ℕ → Fin m → ℝ), S.ChiFeasible xbar χ₀' →
      S.chiCost x₀ xbar χ₀ ω T ≤ S.chiCost x₀ xbar χ₀' ω' T

/-- **GAS estimation** (def:GAS), for the estimator `x̂(T) = x̂(T|T)` of
`ℙ_T`: `ℙ_T` has a solution for all `x(0), x̄₀ ∈ ℝⁿ` and `T ≥ 0`, and there
exists a `KL`-function `β` such that `‖x(T) − x̂(T)‖ ≤ β(‖x(0) − x̄₀‖, T)` for
all `x(0), x̄₀ ∈ ℝⁿ`, all `T ≥ 0` and every solution of `ℙ_T`, where
`x(T) = A^T x(0)` is the state that produces the nominal measurements. -/
def IsGAS : Prop :=
  (∀ (x₀ xbar : Fin n → ℝ) (T : ℕ), ∃ χ₀ ω, S.SolvesPT x₀ xbar T χ₀ ω) ∧
    ∃ β : ℝ → ℕ → ℝ, IsKL β ∧
      ∀ (x₀ xbar : Fin n → ℝ) (T : ℕ) (χ₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ),
        S.SolvesPT x₀ xbar T χ₀ ω →
          norm₂ (S.A ^ T *ᵥ x₀ - S.chiTraj χ₀ ω T) ≤ β (norm₂ (x₀ - xbar)) T

/-! ### The standing conditions -/

/-- **C1**: `(A, C)` is detectable. -/
def IsDetectable : Prop := KalmanStability.IsDetectable (complexify S.A) (complexify S.C)

/-- **C2**: the kernel of the prior `Σ₀` meets the unstable, uncontrollable
subspace of `(A, G)` only at the origin. -/
def PriorKerDisjointUUC : Prop :=
  ∀ v : Fin n → ℝ, S.Sig0 *ᵥ v = 0 → v ∈ unstableUncontrollableSubspace S.A S.G → v = 0

end GeneralSystem


/-! ### The main result -/

namespace GeneralSystem

variable {n m p : ℕ} (S : GeneralSystem n m p)

/-- **Time-varying estimator stability** (the paper's Proposition 1): the
time-varying linear optimal estimator, `x̂(T|T)` from the solution of `ℙ_T`,
is asymptotically stable (GAS, in the paper's `KL` definition) if and only
if C1 (`(A, C)` is detectable) and C2 (the intersection of the null space of
`Σ₀` and the unstable, uncontrollable subspace of `(A, G)` is zero) hold. -/
theorem prop_tvkf : S.IsGAS ↔ S.IsDetectable ∧ S.PriorKerDisjointUUC := by
  sorry

end GeneralSystem

end KalmanStability
