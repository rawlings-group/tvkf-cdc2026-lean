import Mathlib

/-!
# The time-varying Kalman filter and the conditions C1, C2

The definitions needed to state the main result of

  J. B. Rawlings, T. Quah, M. A. Müller, *On asymptotic stability of the
  time-varying Kalman filter for unstabilizable linear systems: an
  optimization perspective* (submitted to the 2026 IEEE CDC):

the linear system data, the covariance recursion of the filter (the
discrete Riccati equation), the filter-error transition `M(k)`, the two
standing conditions — C1, detectability of `(A, C)`, and C2, the kernel
of the prior meets the unstable uncontrollable subspace only at the
origin — and global asymptotic stability of the filter error.

Everything here is stated over Mathlib alone. Matrices are real,
`n × n` state, `m` noise inputs, `p` outputs; `Aᵀ` is the transpose,
`M *ᵥ v` the matrix–vector product, `x ⬝ᵥ y` the dot product.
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
noncomputable def stabPoly {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : Polynomial ℂ :=
  ((M.charpoly.roots.filter (fun μ => ‖μ‖ < 1)).map
    (fun μ => Polynomial.X - Polynomial.C μ)).prod

/-- The **stable subspace** of a real matrix `A`: the real vectors annihilated
by the stable factor of the characteristic polynomial — the real generalized
eigenvectors for the eigenvalues in the open unit disc, i.e. the initial
states whose free response `Aᵏ v` decays. -/
noncomputable def stableSub {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Submodule ℝ (Fin d → ℝ) where
  carrier := {v | Polynomial.aeval (complexify A) (stabPoly (complexify A)) *ᵥ
    complexifyVec v = 0}
  add_mem' := by
    intro u v hu hv
    have h : complexifyVec (u + v) = complexifyVec u + complexifyVec v := by
      funext i; simp [complexifyVec]
    simp only [Set.mem_setOf_eq] at hu hv ⊢
    rw [h, mulVec_add, hu, hv, add_zero]
  zero_mem' := by
    have h : complexifyVec (0 : Fin d → ℝ) = 0 := by funext i; simp [complexifyVec]
    simp only [Set.mem_setOf_eq]
    rw [h, mulVec_zero]
  smul_mem' := by
    intro c v hv
    have h : complexifyVec (c • v) = (c : ℂ) • complexifyVec v := by
      funext i; simp [complexifyVec]
    simp only [Set.mem_setOf_eq] at hv ⊢
    rw [h, mulVec_smul, hv, smul_zero]

/-- The linear system of the paper, `x⁺ = A x + G w`, `y = C x + v`, with the
prior covariance `Σ₀ ⪰ 0` and the noise penalties `Q⁻¹ ≻ 0` (process noise)
and `R⁻¹ ≻ 0` (measurement noise). -/
structure System (n m p : ℕ) where
  /-- State matrix. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Noise input matrix. -/
  G : Matrix (Fin n) (Fin m) ℝ
  /-- Output matrix. -/
  C : Matrix (Fin p) (Fin n) ℝ
  /-- Prior covariance. -/
  Sig0 : Matrix (Fin n) (Fin n) ℝ
  /-- Process-noise penalty `Q⁻¹`. -/
  Qi : Matrix (Fin m) (Fin m) ℝ
  /-- Measurement-noise penalty `R⁻¹`. -/
  Ri : Matrix (Fin p) (Fin p) ℝ
  /-- `Σ₀ ⪰ 0`. -/
  hSig0 : Sig0.PosSemidef
  /-- `Q ≻ 0`. -/
  hQi : Qi.PosDef
  /-- `R ≻ 0`. -/
  hRi : Ri.PosDef

namespace System

variable {n m p : ℕ} (S : System n m p)

/-! ### The time-varying Kalman filter -/

/-- The process covariance `Q = (Q⁻¹)⁻¹`. -/
noncomputable def Qcov : Matrix (Fin m) (Fin m) ℝ := S.Qi⁻¹

/-- The measurement covariance `R = (R⁻¹)⁻¹`. -/
noncomputable def Rcov : Matrix (Fin p) (Fin p) ℝ := S.Ri⁻¹

variable (Sg : Matrix (Fin n) (Fin n) ℝ)

/-- The innovation covariance `S = C Σ Cᵀ + R` at covariance `Σ`. -/
noncomputable def innovS : Matrix (Fin p) (Fin p) ℝ :=
  S.C * Sg * S.Cᵀ + S.Rcov

/-- The measurement-update factor `I − Σ Cᵀ S⁻¹ C`. -/
noncomputable def measM : Matrix (Fin n) (Fin n) ℝ :=
  1 - Sg * S.Cᵀ * (S.innovS Sg)⁻¹ * S.C

/-- One step of the covariance recursion (the discrete Riccati equation):
`Σ⁺ = A (I − Σ Cᵀ S⁻¹ C) Σ Aᵀ + G Q Gᵀ`. -/
noncomputable def dreStep : Matrix (Fin n) (Fin n) ℝ :=
  S.A * (S.measM Sg * Sg) * S.Aᵀ + S.G * S.Qcov * S.Gᵀ

/-- The filter gain `L = A Σ Cᵀ S⁻¹`. -/
noncomputable def kfGain : Matrix (Fin n) (Fin p) ℝ :=
  S.A * Sg * S.Cᵀ * (S.innovS Sg)⁻¹

/-- The filter-error transition `A − L C` at covariance `Σ`. -/
noncomputable def errF : Matrix (Fin n) (Fin n) ℝ :=
  S.A - S.kfGain Sg * S.C

/-- The covariance iterates `Σ(k)` of the filter, from `Σ(0) = Σ₀`. -/
noncomputable def dre : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => S.Sig0
  | k + 1 => S.dreStep (dre k)

/-- The filter-error transition `M(k) = (A − L(k−1) C) ⋯ (A − L(0) C)`, so
that the filter error satisfies `ê(k) = M(k) ê(0)`. -/
noncomputable def kfErrTrans : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | k + 1 => S.errF (S.dre k) * kfErrTrans k

/-- **Global asymptotic stability** of the time-varying Kalman filter: there
is a sequence `σ(k) → 0` with `‖M(k) a‖₂ ≤ σ(k) ‖a‖₂` for every `k` and every
initial error `a`. -/
def IsGASkf : Prop :=
  ∃ σ : ℕ → ℝ, Tendsto σ atTop (nhds 0) ∧
    ∀ (T : ℕ) (a : Fin n → ℝ), norm₂ (S.kfErrTrans T *ᵥ a) ≤ σ T * norm₂ a

/-! ### The standing conditions -/

/-- The reachability map of `(A, G)`: `(w₀, …, w_{n−1}) ↦ ∑ⱼ Aʲ G wⱼ`. -/
noncomputable def realReachMap : (Fin n → Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun := fun us => ∑ j : Fin n, (S.A ^ (j : ℕ) * S.G) *ᵥ us j
  map_add' := fun us vs => by
    simp only [Pi.add_apply, Matrix.mulVec_add]
    rw [Finset.sum_add_distrib]
  map_smul' := fun c us => by
    simp only [Pi.smul_apply, Matrix.mulVec_smul, RingHom.id_apply]
    rw [Finset.smul_sum]

/-- The reachable (controllable) subspace of `(A, G)`: the column space of
`[G, A G, …, Aⁿ⁻¹ G]`. -/
noncomputable def reachSub : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.range S.realReachMap

/-- The stabilizable subspace: reachable states plus stable states. -/
noncomputable def stabilizableSub : Submodule ℝ (Fin n → ℝ) :=
  S.reachSub ⊔ stableSub S.A

/-- The **unstable uncontrollable subspace**: the orthogonal complement (for
the dot product) of the stabilizable subspace. -/
noncomputable def uucSub : Submodule ℝ (Fin n → ℝ) where
  carrier := {v | ∀ u ∈ S.stabilizableSub, u ⬝ᵥ v = 0}
  add_mem' := fun ha hb u hu => by
    rw [dotProduct_add, ha u hu, hb u hu, add_zero]
  zero_mem' := fun u _ => by rw [dotProduct_zero]
  smul_mem' := fun c v hv u hu => by
    rw [dotProduct_smul, hv u hu, smul_zero]

/-- **C1**: `(A, C)` is detectable. -/
def C1 : Prop := IsDetectable (complexify S.A) (complexify S.C)

/-- **C2**: the kernel of the prior `Σ₀` meets the unstable uncontrollable
subspace only at the origin. -/
def C2 : Prop :=
  ∀ v : Fin n → ℝ, S.Sig0 *ᵥ v = 0 → v ∈ S.uucSub → v = 0

end System


/-! ### The main result -/

namespace System

variable {n m p : ℕ} (S : System n m p)

/-- **Time-varying estimator stability** (the paper's Proposition on the
time-varying Kalman filter): the filter is globally asymptotically stable if
and only if C1 (detectability of `(A, C)`) and C2 (the kernel of the prior
meets the unstable uncontrollable subspace only at the origin) hold. -/
theorem prop_tvkf : S.IsGASkf ↔ S.C1 ∧ S.C2 := by
  sorry

/-- The same equivalence in the KL formulation of asymptotic stability: there
is a nonincreasing `α(k) → 0` with `‖M(k) a‖₂ ≤ α(k) ‖a‖₂` for every `k` and
every initial error `a`, if and only if C1 and C2 hold. -/
theorem prop_tvkf_kl :
    (∃ α : ℕ → ℝ, Antitone α ∧ Tendsto α atTop (nhds 0) ∧
      ∀ (k : ℕ) (a : Fin n → ℝ), norm₂ (S.kfErrTrans k *ᵥ a) ≤ α k * norm₂ a)
      ↔ S.C1 ∧ S.C2 := by
  sorry

end System

end KalmanStability
