import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TVKF.Estimation.Blocks
import TVKF.LinearSystems.LQ
import TVKF.LinearSystems.SymmPinv
import TVKF.LinearSystems.Detectability
import TVKF.LinearSystems.RealSplit
import TVKF.LinearSystems.SpectralPartition
import TVKF.LinearSystems.CompFunctions
import TVKF.LinearSystems.EigenBounds
import TVKF.LinearSystems.EuclidNorm
import Architect

/-!
# The general estimation problem, founded on the paper's proof

RE-FOUNDED 2026-09-03 (route-alignment sprint, the G5 rip): the value
of the horizon-`T` problem is **defined as its minimum**, obtained the
paper's way — continuity + coercivity in the `(α₁, ω̄_T)` coordinates
of the spectral partition (Weierstrass, `lem:exist`), with uniqueness
from the strict quadratic expansion along lines. The Riccati solution
layer (`glq.ric`, `glq.optCtrl`) no longer appears anywhere in this
track's definitions or proofs; `glq` supplies only the trajectory and
cost bookkeeping (the dynamics, which the paper has too).

Feasibility is the paper's ℙ_T constraint verbatim: the prior mismatch
is orthogonal to the kernel of the prior — what `U₂'(χ(0)−x̄₀) = 0`
says — with the range form derived (`feasible_iff_range`).

Stability is `def:GAS` **literally**: a class-KL comparison function
on the optimal terminal error; the σ-form survives as the derived
characterization `IsGASsigma` (`isGAS_iff_sigma`, by linearity of the
optimizer — the paper's own remark).
-/

namespace Estimation

open Matrix LinearSystems Filter

open scoped Matrix.Norms.Operator

/-- The general estimation data: dynamics, noise input, output, prior,
and noise penalties. -/
structure GeneralSystem (n m p : ℕ) where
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

namespace GeneralSystem

variable {n m p : ℕ} (S : GeneralSystem n m p)

/-- The tail LQ problem of the general system (identical in shape to
the reduced one; the prior does not enter). -/
noncomputable def glq : LQSystem (Fin n) (Fin m) where
  A := S.A
  B := -S.G
  Qs := S.Cᵀ * S.Ri * S.C
  Ru := S.Qi
  hQs := by
    have h := S.hRi.posSemidef.mul_mul_conjTranspose_same S.Cᵀ
    rwa [show (S.Cᵀ)ᴴ = S.C from by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]]
      at h
  hRu := S.hQi

lemma glq_A_eq : S.glq.A = S.A := rfl

lemma glq_B_eq : S.glq.B = -S.G := rfl

lemma quadForm_glq_Qs (e : Fin n → ℝ) :
    quadForm S.glq.Qs e = quadForm S.Ri (S.C *ᵥ e) := by
  rw [quadForm_mulVec]
  rfl

/-- The prior penalty — the paper's `ℓ_x(e) = ½‖e‖²_{Σ₀†}`
(`paper.tex:242`). -/
noncomputable def priorPen (a e₀ : Fin n → ℝ) : ℝ :=
  (1 / 2) * quadForm (symmPinv S.hSig0.1) (e₀ - a)

/-- **Feasibility — the paper's ℙ_T constraint**: the prior deviation
is orthogonal to the kernel of the prior; this is what
`U₂'(χ(0)−x̄₀) = 0` says, stated basis-free. -/
@[blueprint "def:PT:feasible"
  (title := /-- The constraint of $\bbP_T$ -/)
  (latexEnv := "definition")
  (statement := /-- The constraint of $\bbP_T$: the prior deviation $\chi(0) - \ox_0$ is orthogonal to $\ker \Sigma_0$, which is what $U_2'(\chi(0) - \ox_0) = 0$ says. The Lean works in error coordinates $e_0 = x(0) - \chi(0)$, $a = x(0) - \ox_0$. -/)]
def Feasible (a e₀ : Fin n → ℝ) : Prop :=
  ∀ u : Fin n → ℝ, S.Sig0 *ᵥ u = 0 → u ⬝ᵥ (e₀ - a) = 0

/-- The horizon-`T` cost of a decision pair — the paper's
`V_T = ℓ_x(χ(0) − x̄₀) + Σ ℓ(ω(k), ν(k))` with `ℓ(w, v) = ½(‖w‖²_{Q⁻¹} +
‖v‖²_{R⁻¹})` (`paper.tex:206–209`); the LQ layer's `cost` carries the
stage sums without the `½`. -/
@[blueprint "def:PT:cost"
  (title := /-- The cost of $\bbP_T$ -/)
  (latexEnv := "definition")
  (statement := /-- The cost of $\bbP_T$: $V_T = \ell_x(\chi(0) - \ox_0) + \sum_{k=0}^{T-1} \ell(\omega(k), \nu(k))$ with $\ell_x(\cdot) = \tfrac12\norm{\cdot}^2_{\Sigma_0^\dagger}$ and $\ell(w, v) = \tfrac12(\norm{w}^2_{Q^{-1}} + \norm{v}^2_{R^{-1}})$, in error coordinates. -/)]
noncomputable def gCost (a e₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ)
    (T : ℕ) : ℝ :=
  S.priorPen a e₀ + (1 / 2) * S.glq.cost e₀ ω T

lemma priorPen_nonneg (a e₀ : Fin n → ℝ) : 0 ≤ S.priorPen a e₀ :=
  mul_nonneg (by norm_num) (S.hSig0.symmPinv.quadForm_nonneg _)

lemma gCost_nonneg (a e₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ) (T : ℕ) :
    0 ≤ S.gCost a e₀ ω T := by
  unfold gCost
  have h1 : (0:ℝ) ≤ S.glq.cost e₀ ω T :=
    Finset.sum_nonneg fun k _ => S.glq.stage_nonneg _ _
  linarith [S.priorPen_nonneg a e₀]

/-- The constraint in range form (the derived reading). -/
lemma feasible_iff_range (a e₀ : Fin n → ℝ) :
    S.Feasible a e₀ ↔ ∃ z, e₀ - a = S.Sig0 *ᵥ z :=
  (mem_range_iff_forall_ker S.hSig0 (e₀ - a)).symm

lemma feasible_self (a : Fin n → ℝ) : S.Feasible a a := by
  intro u _
  rw [sub_self, dotProduct_zero]

lemma feasible_sub {a e₀ e₀' : Fin n → ℝ} (h : S.Feasible a e₀)
    (h' : S.Feasible a e₀') : S.Feasible 0 (e₀ - e₀') := by
  intro u hu
  have h1 := h u hu
  have h2 := h' u hu
  have h3 : e₀ - e₀' - 0 = (e₀ - a) - (e₀' - a) := by abel
  rw [h3, dotProduct_sub, h1, h2, sub_zero]

lemma feasible_add_smul {a e₀ d : Fin n → ℝ} (h : S.Feasible a e₀)
    (hd : S.Feasible 0 d) (t : ℝ) : S.Feasible a (e₀ + t • d) := by
  intro u hu
  have h1 := h u hu
  have h2 := hd u hu
  rw [sub_zero] at h2
  have h3 : e₀ + t • d - a = (e₀ - a) + t • d := by abel
  rw [h3, dotProduct_add, h1, dotProduct_smul, h2, smul_zero, add_zero]

lemma feasible_smul {a e₀ : Fin n → ℝ} (c : ℝ) (h : S.Feasible a e₀) :
    S.Feasible (c • a) (c • e₀) := by
  intro u hu
  have h3 : c • e₀ - c • a = c • (e₀ - a) := by
    rw [smul_sub]
  rw [h3, dotProduct_smul, h u hu, smul_zero]

/-- Quadratic expansion of the prior penalty along an affine line. -/
lemma priorPen_add_smul (a e₀ d : Fin n → ℝ) (t : ℝ) :
    S.priorPen a (e₀ + t • d)
      = S.priorPen a e₀
        + t * ((e₀ - a) ⬝ᵥ (symmPinv S.hSig0.1 *ᵥ d))
        + t ^ 2 * S.priorPen 0 d := by
  unfold priorPen
  have h1 : e₀ + t • d - a = (e₀ - a) + t • d := by abel
  rw [h1, quadForm_add_of_isHermitian (symmPinv_isHermitian S.hSig0.1),
    quadForm_smul]
  have h2 : d - 0 = d := sub_zero d
  rw [h2]
  have h3 : (e₀ - a) ⬝ᵥ (symmPinv S.hSig0.1 *ᵥ (t • d))
      = t * ((e₀ - a) ⬝ᵥ (symmPinv S.hSig0.1 *ᵥ d)) := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  rw [h3]
  ring

/-! ### The variational core: the cross term and criticality -/

/-- The first-order cross term of the cost along a decision direction
`(d, δ)` — the paper's stationarity data, with no Riccati object. -/
noncomputable def crossTerm (a e₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ)
    (d : Fin n → ℝ) (δ : ℕ → Fin m → ℝ) (T : ℕ) : ℝ :=
  (1 / 2) * ((e₀ - a) ⬝ᵥ (symmPinv S.hSig0.1 *ᵥ d)
    + S.glq.costCross e₀ d ω δ T)

/-- **Quadratic expansion of the cost along a line of decisions.** -/
theorem gCost_add_smul (a e₀ d : Fin n → ℝ) (ω δ : ℕ → Fin m → ℝ)
    (T : ℕ) (t : ℝ) :
    S.gCost a (e₀ + t • d) (fun j => ω j + t • δ j) T
      = S.gCost a e₀ ω T + 2 * t * S.crossTerm a e₀ ω d δ T
        + t ^ 2 * S.gCost 0 d δ T := by
  unfold gCost crossTerm
  rw [S.priorPen_add_smul a e₀ d t, S.glq.cost_add_smul e₀ d ω δ T t]
  ring

/-- A critical decision: feasible, with vanishing cross term in every
feasible direction. -/
def IsCritical (a e₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ) (T : ℕ) : Prop :=
  S.Feasible a e₀ ∧ ∀ (d : Fin n → ℝ) (δ : ℕ → Fin m → ℝ),
    S.Feasible 0 d → S.crossTerm a e₀ ω d δ T = 0

private lemma cross_eq_zero_of_nonneg {c D : ℝ} (hD : 0 ≤ D)
    (h : ∀ t : ℝ, 0 ≤ 2 * t * c + t ^ 2 * D) : c = 0 := by
  have hD1 : (0:ℝ) < D + 1 := by linarith
  have h1 := h (-c / (D + 1))
  have h2 : 2 * (-c / (D + 1)) * c + (-c / (D + 1)) ^ 2 * D
      = c ^ 2 / (D + 1) * (D / (D + 1) - 2) := by
    field_simp
    ring
  rw [h2] at h1
  have h3 : D / (D + 1) - 2 < 0 := by
    have h4 : D / (D + 1) < 1 := by
      rw [div_lt_one hD1]
      linarith
    linarith
  have h7 : (0:ℝ) ≤ c ^ 2 / (D + 1) := by positivity
  have h8 : c ^ 2 = 0 := by
    have h5 : c ^ 2 / (D + 1) = 0 := by nlinarith
    field_simp at h5
    linarith
  exact pow_eq_zero_iff (by norm_num) |>.mp h8

/-- A critical point is a global minimum over the feasible set. -/
theorem isMin_of_isCritical {a e₀ : Fin n → ℝ} {ω : ℕ → Fin m → ℝ}
    {T : ℕ} (h : S.IsCritical a e₀ ω T) {e₀' : Fin n → ℝ}
    (hfeas' : S.Feasible a e₀') (ω' : ℕ → Fin m → ℝ) :
    S.gCost a e₀ ω T ≤ S.gCost a e₀' ω' T := by
  obtain ⟨hfeas, hcrit⟩ := h
  set d := e₀' - e₀ with hd
  set δ : ℕ → Fin m → ℝ := fun j => ω' j - ω j with hδ
  have hd0 : S.Feasible 0 d := S.feasible_sub hfeas' hfeas
  have h1 := S.gCost_add_smul a e₀ d ω δ T 1
  have h2 : e₀ + (1:ℝ) • d = e₀' := by
    rw [hd, one_smul]
    abel
  have h3 : (fun j => ω j + (1:ℝ) • δ j) = ω' := by
    funext j
    rw [hδ]
    simp
  rw [h2, h3] at h1
  have h4 := hcrit d δ hd0
  have h5 := S.gCost_nonneg 0 d δ T
  rw [h1, h4]
  nlinarith

/-- A feasible minimizer is critical (first-order conditions). -/
theorem isCritical_of_isMin {a e₀ : Fin n → ℝ} {ω : ℕ → Fin m → ℝ}
    {T : ℕ} (hfeas : S.Feasible a e₀)
    (hmin : ∀ e₀' (ω' : ℕ → Fin m → ℝ), S.Feasible a e₀' →
      S.gCost a e₀ ω T ≤ S.gCost a e₀' ω' T) :
    S.IsCritical a e₀ ω T := by
  refine ⟨hfeas, fun d δ hd => ?_⟩
  refine cross_eq_zero_of_nonneg (S.gCost_nonneg 0 d δ T) fun t => ?_
  have h1 := hmin (e₀ + t • d) (fun j => ω j + t • δ j)
    (S.feasible_add_smul hfeas hd t)
  rw [S.gCost_add_smul a e₀ d ω δ T t] at h1
  linarith

/-! ### Existence of the minimum (`lem:exist`, the paper's route):
continuity and coercivity in the `(α₁, ω̄_T)` coordinates, then
Weierstrass. -/

open SpectralPartition in
/-- Padding a horizon-`T` noise block into a sequence. -/
noncomputable def padCtrl {T : ℕ} (w : Fin T × Fin m → ℝ) :
    ℕ → Fin m → ℝ :=
  fun k => if h : k < T then (fun i => w (⟨k, h⟩, i)) else 0

lemma padCtrl_lt {T : ℕ} (w : Fin T × Fin m → ℝ) {k : ℕ}
    (hk : k < T) : padCtrl w k = fun i => w (⟨k, hk⟩, i) := by
  unfold padCtrl
  rw [dif_pos hk]

private lemma continuous_mulVecC {a b : Type*} [Fintype a] [Fintype b]
    (M : Matrix a b ℝ) : Continuous (fun v : b → ℝ => M *ᵥ v) :=
  M.mulVecLin.continuous_of_finiteDimensional

private lemma continuous_quadFormC {a : Type*} [Fintype a]
    (M : Matrix a a ℝ) : Continuous (fun v : a → ℝ => quadForm M v) := by
  unfold quadForm
  exact continuous_id.dotProduct
    ((continuous_mulVecC M).comp continuous_id)

open SpectralPartition in
/-- **Existence of the joint minimum** (`lem:exist`, existence half, by
the paper's route): the cost is continuous and radially unbounded in
the `(α₁, ω̄_T)` coordinates, so Weierstrass applies. -/
theorem exists_min (a : Fin n → ℝ) (T : ℕ) :
    ∃ q : (Fin n → ℝ) × (ℕ → Fin m → ℝ), S.Feasible a q.1 ∧
      ∀ (e₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ), S.Feasible a e₀ →
        S.gCost a q.1 q.2 T ≤ S.gCost a e₀ ω T := by
  classical
  set U1 := U₁ S.hSig0.1 with hU1
  -- the finite-coordinate joint cost
  set jc : ((SuppIdx S.hSig0.1 → ℝ) × (Fin T × Fin m → ℝ)) → ℝ :=
    fun z => S.gCost a (a + U1 *ᵥ z.1) (padCtrl z.2) T with hjc
  -- feasibility of every parameterized point
  have hfeasParam : ∀ α : SuppIdx S.hSig0.1 → ℝ,
      S.Feasible a (a + U1 *ᵥ α) := by
    intro α u hu
    obtain ⟨w, rfl⟩ := (mulVec_eq_zero_iff_exists_U₂ S.hSig0.1 u).mp hu
    have h1 : a + U1 *ᵥ α - a = U1 *ᵥ α := by abel
    have h2 : (U1)ᵀ * U₂ S.hSig0.1 = 0 := by
      rw [hU1]
      exact U₁t_mul_U₂ S.hSig0.1
    rw [h1, dotProduct_mulVec_eq, Matrix.mulVec_mulVec, h2,
      Matrix.zero_mulVec, zero_dotProduct]
  -- continuity of the trajectory in the coordinates
  have htraj : ∀ k, Continuous (fun z :
      ((SuppIdx S.hSig0.1 → ℝ) × (Fin T × Fin m → ℝ)) =>
        S.glq.traj (a + U1 *ᵥ z.1) (padCtrl z.2) k) := by
    intro k
    induction k with
    | zero =>
      simp only [LQSystem.traj_zero]
      exact continuous_const.add
        ((continuous_mulVecC U1).comp continuous_fst)
    | succ k ih =>
      simp only [LQSystem.traj_succ]
      refine Continuous.add ((continuous_mulVecC S.glq.A).comp ih) ?_
      refine (continuous_mulVecC S.glq.B).comp ?_
      by_cases hk : k < T
      · have h1 : (fun z : ((SuppIdx S.hSig0.1 → ℝ)
            × (Fin T × Fin m → ℝ)) => padCtrl z.2 k)
            = fun z => (fun i => z.2 (⟨k, hk⟩, i)) := by
          funext z
          rw [padCtrl_lt z.2 hk]
        rw [h1]
        exact continuous_pi fun i =>
          (continuous_apply ((⟨k, hk⟩ : Fin T), i)).comp continuous_snd
      · have h1 : (fun z : ((SuppIdx S.hSig0.1 → ℝ)
            × (Fin T × Fin m → ℝ)) => padCtrl z.2 k)
            = fun _ => 0 := by
          funext z
          unfold padCtrl
          rw [dif_neg hk]
        rw [h1]
        exact continuous_const
  -- continuity of the joint cost
  have hcont : Continuous jc := by
    rw [hjc]
    unfold gCost priorPen
    refine Continuous.add (continuous_const.mul ?_) (continuous_const.mul ?_)
    · have h1 : (fun z : ((SuppIdx S.hSig0.1 → ℝ)
          × (Fin T × Fin m → ℝ)) =>
          quadForm (symmPinv S.hSig0.1) (a + U1 *ᵥ z.1 - a))
          = fun z => quadForm (symmPinv S.hSig0.1) (U1 *ᵥ z.1) := by
        funext z
        congr 1
        abel
      rw [h1]
      exact (continuous_quadFormC _).comp
        ((continuous_mulVecC U1).comp continuous_fst)
    · unfold LQSystem.cost
      refine continuous_finset_sum _ fun k _ => ?_
      refine Continuous.add ?_ ?_
      · exact (continuous_quadFormC _).comp (htraj k)
      · by_cases hk : k < T
        · have h1 : (fun z : ((SuppIdx S.hSig0.1 → ℝ)
              × (Fin T × Fin m → ℝ)) =>
              quadForm S.glq.Ru (padCtrl z.2 k))
              = fun z => quadForm S.glq.Ru (fun i => z.2 (⟨k, hk⟩, i))
              := by
            funext z
            rw [padCtrl_lt z.2 hk]
          rw [h1]
          exact (continuous_quadFormC _).comp (continuous_pi fun i =>
            (continuous_apply ((⟨k, hk⟩ : Fin T), i)).comp continuous_snd)
        · have h1 : (fun z : ((SuppIdx S.hSig0.1 → ℝ)
              × (Fin T × Fin m → ℝ)) =>
              quadForm S.glq.Ru (padCtrl z.2 k)) = fun _ => 0 := by
            funext z
            unfold padCtrl
            rw [dif_neg hk]
            simp [quadForm]
          rw [h1]
          exact continuous_const
  -- coercivity
  obtain ⟨cS, hcS, hbS⟩ :=
    (sigTildeInv_posDef S.hSig0).exists_le_quadForm
  obtain ⟨cR, hcR, hbR⟩ := S.hQi.exists_le_quadForm
  set cmin := min cS cR / 2 with hcmin
  have hcmin0 : 0 < cmin := div_pos (lt_min hcS hcR) two_pos
  have hprior : ∀ z : ((SuppIdx S.hSig0.1 → ℝ)
      × (Fin T × Fin m → ℝ)),
      cS / 2 * ‖z.1‖ ^ 2 ≤ S.priorPen a (a + U1 *ᵥ z.1) := by
    intro z
    unfold priorPen
    have h1 : a + U1 *ᵥ z.1 - a = U1 *ᵥ z.1 := by abel
    rw [h1, hU1, quadForm_symmPinv_U₁]
    linarith [hbS z.1]
  have hctrl : ∀ z : ((SuppIdx S.hSig0.1 → ℝ)
      × (Fin T × Fin m → ℝ)),
      cR * ‖z.2‖ ^ 2 ≤ S.glq.cost (a + U1 *ᵥ z.1) (padCtrl z.2) T
      := by
    intro z
    rcases isEmpty_or_nonempty (Fin T × Fin m) with hemp | hne
    · have h1 : z.2 = 0 := funext fun q => isEmptyElim q
      rw [h1, norm_zero]
      have h2 : (0:ℝ) ^ 2 = 0 := by ring
      rw [h2, mul_zero]
      exact Finset.sum_nonneg fun k _ => S.glq.stage_nonneg _ _
    · obtain ⟨q, hq⟩ : ∃ q : Fin T × Fin m, ‖z.2‖ = |z.2 q| := by
        obtain ⟨q, hq⟩ := Finite.exists_max (fun q => |z.2 q|)
        refine ⟨q, le_antisymm ?_ ?_⟩
        · rw [show |z.2 q| = ‖z.2 q‖ from rfl]
          refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_
          intro i
          rw [show ‖z.2 i‖ = |z.2 i| from rfl,
            show ‖z.2 q‖ = |z.2 q| from rfl]
          exact hq i
        · rw [show |z.2 q| = ‖z.2 q‖ from rfl]
          exact norm_le_pi_norm z.2 q
      set k0 := q.1 with hk0
      have hkT : (k0 : ℕ) < T := k0.2
      have h3 : |z.2 q| ≤ ‖padCtrl z.2 (k0 : ℕ)‖ := by
        rw [padCtrl_lt z.2 hkT]
        have h4 : z.2 q = z.2 (⟨(k0 : ℕ), hkT⟩, q.2) := by
          congr 1
        rw [show |z.2 q| = ‖z.2 q‖ from rfl, h4]
        exact norm_le_pi_norm (fun i => z.2 (⟨(k0 : ℕ), hkT⟩, i)) q.2
      have h5 : cR * ‖padCtrl z.2 (k0 : ℕ)‖ ^ 2
          ≤ quadForm S.glq.Ru (padCtrl z.2 (k0 : ℕ)) := hbR _
      have h6 : quadForm S.glq.Ru (padCtrl z.2 (k0 : ℕ))
          ≤ S.glq.cost (a + U1 *ᵥ z.1) (padCtrl z.2) T := by
        unfold LQSystem.cost
        have h7 : quadForm S.glq.Ru (padCtrl z.2 (k0 : ℕ))
            ≤ quadForm S.glq.Qs (S.glq.traj (a + U1 *ᵥ z.1)
                (padCtrl z.2) (k0 : ℕ))
              + quadForm S.glq.Ru (padCtrl z.2 (k0 : ℕ)) := by
          have := S.glq.hQs.quadForm_nonneg
            (S.glq.traj (a + U1 *ᵥ z.1) (padCtrl z.2) (k0 : ℕ))
          linarith
        refine le_trans h7 ?_
        refine Finset.single_le_sum (f := fun k =>
          quadForm S.glq.Qs (S.glq.traj (a + U1 *ᵥ z.1)
            (padCtrl z.2) k)
          + quadForm S.glq.Ru (padCtrl z.2 k))
          (fun k _ => S.glq.stage_nonneg _ _)
          (Finset.mem_range.mpr hkT)
      have h8 : ‖z.2‖ ^ 2 ≤ ‖padCtrl z.2 (k0 : ℕ)‖ ^ 2 := by
        rw [hq]
        have h9 : (0:ℝ) ≤ |z.2 q| := abs_nonneg _
        nlinarith [h3]
      nlinarith [h5, h6, hcR]
  have hcoerc : ∀ z : ((SuppIdx S.hSig0.1 → ℝ)
      × (Fin T × Fin m → ℝ)), cmin * ‖z‖ ^ 2 ≤ jc z := by
    intro z
    have hp := hprior z
    have hc := hctrl z
    have hjcz : jc z = S.priorPen a (a + U1 *ᵥ z.1)
        + (1 / 2) * S.glq.cost (a + U1 *ᵥ z.1) (padCtrl z.2) T := rfl
    have hcost0 : (0:ℝ) ≤ S.glq.cost (a + U1 *ᵥ z.1)
        (padCtrl z.2) T :=
      Finset.sum_nonneg fun k _ => S.glq.stage_nonneg _ _
    have hpen0 : (0:ℝ) ≤ S.priorPen a (a + U1 *ᵥ z.1) :=
      S.priorPen_nonneg _ _
    have hznorm : ‖z‖ = max ‖z.1‖ ‖z.2‖ := rfl
    rcases le_total ‖z.1‖ ‖z.2‖ with hle | hle
    · have h1 : ‖z‖ = ‖z.2‖ := by rw [hznorm, max_eq_right hle]
      rw [h1, hjcz]
      have h2 : cmin * ‖z.2‖ ^ 2 ≤ cR / 2 * ‖z.2‖ ^ 2 := by
        have := min_le_right cS cR
        rw [hcmin]
        nlinarith [sq_nonneg ‖z.2‖]
      linarith
    · have h1 : ‖z‖ = ‖z.1‖ := by rw [hznorm, max_eq_left hle]
      rw [h1, hjcz]
      have h2 : cmin * ‖z.1‖ ^ 2 ≤ cS / 2 * ‖z.1‖ ^ 2 := by
        have := min_le_left cS cR
        rw [hcmin]
        nlinarith [sq_nonneg ‖z.1‖]
      linarith
  -- Weierstrass
  have hcoco : Tendsto jc (cocompact _) atTop := by
    have h1 : Tendsto (fun z : ((SuppIdx S.hSig0.1 → ℝ)
        × (Fin T × Fin m → ℝ)) => cmin * ‖z‖ ^ 2) (cocompact _)
        atTop := by
      have h2 := tendsto_norm_cocompact_atTop
        (E := (SuppIdx S.hSig0.1 → ℝ) × (Fin T × Fin m → ℝ))
      have h3 := (tendsto_pow_atTop (n := 2) (by norm_num)).comp h2
      exact h3.const_mul_atTop hcmin0
    exact tendsto_atTop_mono hcoerc h1
  obtain ⟨z0, hz0⟩ := hcont.exists_forall_le hcoco
  refine ⟨(a + U1 *ᵥ z0.1, padCtrl z0.2), hfeasParam z0.1, ?_⟩
  intro e₀ ω hfeas
  -- parameterize the competitor
  have hrange : ∃ z, e₀ - a = S.Sig0 *ᵥ z :=
    (S.feasible_iff_range a e₀).mp hfeas
  set α : SuppIdx S.hSig0.1 → ℝ := (U1)ᵀ *ᵥ (e₀ - a) with hα
  have hback : U1 *ᵥ α = e₀ - a := by
    rw [hα, hU1]
    exact U₁_mulVec_U₁t_of_range S.hSig0 hrange
  have he₀ : e₀ = a + U1 *ᵥ α := by
    rw [hback]
    abel
  -- restrict the competitor noise
  set w : Fin T × Fin m → ℝ := fun q => ω (q.1 : ℕ) q.2 with hw
  have hωagree : ∀ k < T, padCtrl w k = ω k := by
    intro k hk
    rw [padCtrl_lt w hk]
  have hcosteq : S.gCost a e₀ (padCtrl w) T = S.gCost a e₀ ω T := by
    unfold gCost
    congr 2
    exact S.glq.cost_congr e₀ fun j hj => hωagree j hj
  have h1 := hz0 (α, w)
  have h2 : jc (α, w) = S.gCost a e₀ (padCtrl w) T := by
    rw [hjc]
    simp only
    rw [← he₀]
  calc S.gCost a (a + U1 *ᵥ z0.1) (padCtrl z0.2) T
      = jc z0 := rfl
    _ ≤ jc (α, w) := h1
    _ = S.gCost a e₀ ω T := by rw [h2, hcosteq]

/-! ### The value and the optimizer — defined as the paper defines
them: the minimum, and its (unique) argmin. -/

/-- The optimal decision pair (choice from `exists_min`). -/
noncomputable def optSol (a : Fin n → ℝ) (T : ℕ) :
    (Fin n → ℝ) × (ℕ → Fin m → ℝ) :=
  Classical.choose (S.exists_min a T)

/-- The optimal initial error `x(0) − x̂(0|T)`. -/
noncomputable def optInit (a : Fin n → ℝ) (T : ℕ) : Fin n → ℝ :=
  (S.optSol a T).1

/-- The optimal noise `ŵ(·|T)`, normalized to `0` beyond the
horizon. -/
noncomputable def optNoise (a : Fin n → ℝ) (T : ℕ) :
    ℕ → Fin m → ℝ :=
  fun k => if k < T then (S.optSol a T).2 k else 0

lemma optInit_feasible (a : Fin n → ℝ) (T : ℕ) :
    S.Feasible a (S.optInit a T) :=
  (Classical.choose_spec (S.exists_min a T)).1

lemma optSol_min (a : Fin n → ℝ) (T : ℕ) {e₀ : Fin n → ℝ}
    (hfeas : S.Feasible a e₀) (ω : ℕ → Fin m → ℝ) :
    S.gCost a (S.optSol a T).1 (S.optSol a T).2 T
      ≤ S.gCost a e₀ ω T :=
  (Classical.choose_spec (S.exists_min a T)).2 e₀ ω hfeas

lemma gCost_optNoise_eq (a : Fin n → ℝ) (T : ℕ) :
    S.gCost a (S.optInit a T) (S.optNoise a T) T
      = S.gCost a (S.optSol a T).1 (S.optSol a T).2 T := by
  unfold gCost
  congr 2
  refine S.glq.cost_congr _ fun j hj => ?_
  unfold optNoise
  rw [if_pos hj]

/-- **The value `V⁰_T`: the minimum of the problem** (the paper's
definition). -/
@[blueprint "def:PT:value"
  (title := "The optimal value $V_T^0$")
  (latexEnv := "definition")
  (statement := /-- The optimal value $V_T^0$: the minimum of $V_T$ (\cref{def:PT:cost}) over decisions satisfying \cref{def:PT:feasible}. -/)]
noncomputable def value (a : Fin n → ℝ) (T : ℕ) : ℝ :=
  S.gCost a (S.optInit a T) (S.optNoise a T) T

/-- Joint optimality: `min ≤ any feasible cost` — definitional under
the new foundation. -/
theorem value_le_gCost {a e₀ : Fin n → ℝ} (hfeas : S.Feasible a e₀)
    (ω : ℕ → Fin m → ℝ) (T : ℕ) :
    S.value a T ≤ S.gCost a e₀ ω T := by
  unfold value
  rw [S.gCost_optNoise_eq]
  exact S.optSol_min a T hfeas ω

/-- The value is attained by the optimal pair — definitional. -/
theorem gCost_optNoise (a : Fin n → ℝ) (T : ℕ) :
    S.gCost a (S.optInit a T) (S.optNoise a T) T = S.value a T := rfl

lemma value_nonneg (a : Fin n → ℝ) (T : ℕ) : 0 ≤ S.value a T :=
  S.gCost_nonneg _ _ _ _

/-- The optimal pair is critical. -/
theorem opt_isCritical (a : Fin n → ℝ) (T : ℕ) :
    S.IsCritical a (S.optInit a T) (S.optNoise a T) T := by
  refine S.isCritical_of_isMin (S.optInit_feasible a T) ?_
  intro e₀' ω' hfeas'
  rw [S.gCost_optNoise]
  exact S.value_le_gCost hfeas' ω' T

/-! ### Linearity of the optimizer in the prior mismatch — from the
linearity of the first-order conditions (the paper's stationarity). -/

lemma crossTerm_add (a a' e₀ e₀' : Fin n → ℝ)
    (ω ω' : ℕ → Fin m → ℝ) (d : Fin n → ℝ) (δ : ℕ → Fin m → ℝ)
    (T : ℕ) :
    S.crossTerm (a + a') (e₀ + e₀') (fun j => ω j + ω' j) d δ T
      = S.crossTerm a e₀ ω d δ T + S.crossTerm a' e₀' ω' d δ T := by
  unfold crossTerm LQSystem.costCross
  have h1 : e₀ + e₀' - (a + a') = (e₀ - a) + (e₀' - a') := by abel
  rw [h1, add_dotProduct]
  have h2 : ∀ k, S.glq.traj (e₀ + e₀') (fun j => ω j + ω' j) k
      = S.glq.traj e₀ ω k + S.glq.traj e₀' ω' k :=
    fun k => S.glq.traj_add e₀ e₀' ω ω' k
  have h3 : ∀ k ∈ Finset.range T,
      S.glq.traj (e₀ + e₀') (fun j => ω j + ω' j) k
          ⬝ᵥ (S.glq.Qs *ᵥ S.glq.traj d δ k)
        + (ω k + ω' k) ⬝ᵥ (S.glq.Ru *ᵥ δ k)
      = (S.glq.traj e₀ ω k ⬝ᵥ (S.glq.Qs *ᵥ S.glq.traj d δ k)
          + ω k ⬝ᵥ (S.glq.Ru *ᵥ δ k))
        + (S.glq.traj e₀' ω' k ⬝ᵥ (S.glq.Qs *ᵥ S.glq.traj d δ k)
          + ω' k ⬝ᵥ (S.glq.Ru *ᵥ δ k)) := by
    intro k _
    rw [h2 k, add_dotProduct, add_dotProduct]
    ring
  rw [Finset.sum_congr rfl h3, Finset.sum_add_distrib]
  ring

lemma crossTerm_smul (c : ℝ) (a e₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ)
    (d : Fin n → ℝ) (δ : ℕ → Fin m → ℝ) (T : ℕ) :
    S.crossTerm (c • a) (c • e₀) (fun j => c • ω j) d δ T
      = c * S.crossTerm a e₀ ω d δ T := by
  unfold crossTerm LQSystem.costCross
  have h1 : c • e₀ - c • a = c • (e₀ - a) := by rw [smul_sub]
  rw [h1, smul_dotProduct]
  have h2 : ∀ k, S.glq.traj (c • e₀) (fun j => c • ω j) k
      = c • S.glq.traj e₀ ω k :=
    fun k => S.glq.traj_smul c e₀ ω k
  have h3 : ∀ k ∈ Finset.range T,
      S.glq.traj (c • e₀) (fun j => c • ω j) k
          ⬝ᵥ (S.glq.Qs *ᵥ S.glq.traj d δ k)
        + (c • ω k) ⬝ᵥ (S.glq.Ru *ᵥ δ k)
      = c * (S.glq.traj e₀ ω k ⬝ᵥ (S.glq.Qs *ᵥ S.glq.traj d δ k)
          + ω k ⬝ᵥ (S.glq.Ru *ᵥ δ k)) := by
    intro k _
    rw [h2 k, smul_dotProduct, smul_dotProduct]
    simp only [smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl h3, ← Finset.mul_sum]
  simp only [smul_eq_mul]
  ring

/-! ### B11 — the stacked decision `z = (α₁, ω̄_T)` and the paper's Hessian `H_T`

`prop:infhor`, `paper.tex:1135–1148`: with `χ(0) − x̄₀ = U₁α₁` (the constraint
kills `α₂`) and `z = (α₁, ω̄_T)`, the cost is `V_T(z) = ½z'H_Tz + z'd_T + f_T`
with `H_T ≻ 0`; `eq:quadmin` then gives `eq:gap`, and `lem:exist`'s uniqueness
is the strict convexity `H_T ≻ 0`. Here `H_T` is obtained by polarizing the
second-order part of `V_T` — the zero-prior deviation cost, which is exactly
the block-diagonal `diag(Σ̃₀⁻¹, Q⁻¹, …)` contribution plus the psd output
contribution the paper describes — and `H_T ≻ 0` is proved from those two
contributions (the first is positive definite, the second nonnegative). -/

section Stacked

open SpectralPartition

/-- The stacked decision index: the `α₁` coordinates and the horizon-`T`
noise block. -/
abbrev StackIdx (T : ℕ) : Type := SuppIdx S.hSig0.1 ⊕ (Fin T × Fin m)

variable (T : ℕ)

/-- The initial-error deviation `U₁α₁` a stacked decision encodes. -/
noncomputable def stackE (z : S.StackIdx T → ℝ) : Fin n → ℝ :=
  U₁ S.hSig0.1 *ᵥ fun i => z (Sum.inl i)

/-- The noise sequence a stacked decision encodes (zero beyond the horizon). -/
noncomputable def stackW (z : S.StackIdx T → ℝ) : ℕ → Fin m → ℝ :=
  padCtrl fun q => z (Sum.inr q)

lemma stackE_add (z z' : S.StackIdx T → ℝ) :
    S.stackE T (z + z') = S.stackE T z + S.stackE T z' := by
  unfold stackE
  rw [← Matrix.mulVec_add]
  rfl

lemma stackE_smul (c : ℝ) (z : S.StackIdx T → ℝ) :
    S.stackE T (c • z) = c • S.stackE T z := by
  unfold stackE
  rw [← Matrix.mulVec_smul]
  rfl

lemma stackE_sub (z z' : S.StackIdx T → ℝ) :
    S.stackE T (z - z') = S.stackE T z - S.stackE T z' := by
  unfold stackE
  rw [← Matrix.mulVec_sub]
  rfl

lemma stackW_add (z z' : S.StackIdx T → ℝ) (k : ℕ) :
    S.stackW T (z + z') k = S.stackW T z k + S.stackW T z' k := by
  unfold stackW padCtrl
  split_ifs
  · rfl
  · simp

lemma stackW_smul (c : ℝ) (z : S.StackIdx T → ℝ) (k : ℕ) :
    S.stackW T (c • z) k = c • S.stackW T z k := by
  unfold stackW padCtrl
  split_ifs
  · rfl
  · simp

lemma stackW_sub (z z' : S.StackIdx T → ℝ) (k : ℕ) :
    S.stackW T (z - z') k = S.stackW T z k - S.stackW T z' k := by
  unfold stackW padCtrl
  split_ifs
  · rfl
  · simp

/-- The stacked decision's initial error is feasible (it lies in `x̄₀ + ran U₁`,
the paper's `α₂ = 0`). -/
lemma stack_feasible (a : Fin n → ℝ) (z : S.StackIdx T → ℝ) :
    S.Feasible a (a + S.stackE T z) := by
  intro u hu
  obtain ⟨w, rfl⟩ := (mulVec_eq_zero_iff_exists_U₂ S.hSig0.1 u).mp hu
  have h1 : a + S.stackE T z - a = S.stackE T z := by abel
  have h2 : (U₁ S.hSig0.1)ᵀ * U₂ S.hSig0.1 = 0 := U₁t_mul_U₂ S.hSig0.1
  rw [h1]
  unfold stackE
  rw [dotProduct_mulVec_eq, Matrix.mulVec_mulVec, h2,
    Matrix.zero_mulVec, zero_dotProduct]

/-- Every feasible pair is a stacked decision on the horizon:
`α₁ = U₁'(χ(0) − x̄₀)`, `ω̄_T` the horizon block of `ω`. -/
lemma exists_stack_of_feasible {a e₀ : Fin n → ℝ} (hfeas : S.Feasible a e₀)
    (ω : ℕ → Fin m → ℝ) :
    ∃ z : S.StackIdx T → ℝ, e₀ = a + S.stackE T z ∧ ∀ k < T, S.stackW T z k = ω k := by
  refine ⟨Sum.elim ((U₁ S.hSig0.1)ᵀ *ᵥ (e₀ - a)) (fun q => ω (q.1 : ℕ) q.2), ?_, ?_⟩
  · have hrange := (S.feasible_iff_range a e₀).mp hfeas
    have hback : U₁ S.hSig0.1 *ᵥ ((U₁ S.hSig0.1)ᵀ *ᵥ (e₀ - a)) = e₀ - a :=
      U₁_mulVec_U₁t_of_range S.hSig0 hrange
    unfold stackE
    rw [show (fun i => Sum.elim ((U₁ S.hSig0.1)ᵀ *ᵥ (e₀ - a))
        (fun q : Fin T × Fin m => ω (q.1 : ℕ) q.2) (Sum.inl i))
        = (U₁ S.hSig0.1)ᵀ *ᵥ (e₀ - a) from rfl, hback]
    abel
  · intro k hk
    unfold stackW
    rw [padCtrl_lt _ hk]
    rfl

/-! #### The second-order part and its polarization -/

/-- The second-order part of the cost: the zero-prior cost of the deviation
`z` encodes — `‖α₁‖²_{Σ̃₀⁻¹} + Σ(‖ω‖²_{Q⁻¹} + ‖ν‖²_{R⁻¹})`. -/
noncomputable def stackQ (z : S.StackIdx T → ℝ) : ℝ :=
  S.gCost 0 (S.stackE T z) (S.stackW T z) T

/-- The cost's symmetric bilinear form (the polarization of `stackQ`). -/
noncomputable def stackB (z z' : S.StackIdx T → ℝ) : ℝ :=
  S.crossTerm 0 (S.stackE T z) (S.stackW T z) (S.stackE T z') (S.stackW T z') T

lemma stackB_self (z : S.StackIdx T → ℝ) : S.stackB T z z = S.stackQ T z := by
  unfold stackB stackQ crossTerm gCost priorPen LQSystem.costCross LQSystem.cost quadForm
  simp only [sub_zero]
  ring

lemma stackB_add_left (z₁ z₂ z' : S.StackIdx T → ℝ) :
    S.stackB T (z₁ + z₂) z' = S.stackB T z₁ z' + S.stackB T z₂ z' := by
  unfold stackB
  rw [S.stackE_add]
  have hw : S.stackW T (z₁ + z₂) = fun j => S.stackW T z₁ j + S.stackW T z₂ j :=
    funext fun j => S.stackW_add T z₁ z₂ j
  rw [hw]
  have h := S.crossTerm_add 0 0 (S.stackE T z₁) (S.stackE T z₂) (S.stackW T z₁)
    (S.stackW T z₂) (S.stackE T z') (S.stackW T z') T
  rwa [add_zero] at h

lemma stackB_smul_left (c : ℝ) (z z' : S.StackIdx T → ℝ) :
    S.stackB T (c • z) z' = c * S.stackB T z z' := by
  unfold stackB
  rw [S.stackE_smul]
  have hw : S.stackW T (c • z) = fun j => c • S.stackW T z j :=
    funext fun j => S.stackW_smul T c z j
  rw [hw]
  have h := S.crossTerm_smul c 0 (S.stackE T z) (S.stackW T z) (S.stackE T z')
    (S.stackW T z') T
  rwa [smul_zero] at h

lemma stackB_comm (z z' : S.StackIdx T → ℝ) : S.stackB T z z' = S.stackB T z' z := by
  unfold stackB crossTerm LQSystem.costCross
  simp only [sub_zero]
  rw [dotProduct_mulVec_comm (symmPinv_isHermitian S.hSig0.1)]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dotProduct_mulVec_comm S.glq.hQs.1, dotProduct_mulVec_comm S.glq.hRu.1]

lemma stackB_smul_right (c : ℝ) (z z' : S.StackIdx T → ℝ) :
    S.stackB T z (c • z') = c * S.stackB T z z' := by
  rw [S.stackB_comm T z (c • z'), S.stackB_smul_left, S.stackB_comm T z' z]

lemma stackB_zero_left (z' : S.StackIdx T → ℝ) : S.stackB T 0 z' = 0 := by
  have h := S.stackB_smul_left T (0:ℝ) (0 : S.StackIdx T → ℝ) z'
  simpa using h

lemma stackB_sum_left {ι' : Type*} (s : Finset ι') (f : ι' → S.StackIdx T → ℝ)
    (z' : S.StackIdx T → ℝ) :
    S.stackB T (∑ i ∈ s, f i) z' = ∑ i ∈ s, S.stackB T (f i) z' := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [S.stackB_zero_left]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, S.stackB_add_left, ih]

lemma stackB_sum_right {ι' : Type*} (s : Finset ι') (z : S.StackIdx T → ℝ)
    (f : ι' → S.StackIdx T → ℝ) :
    S.stackB T z (∑ i ∈ s, f i) = ∑ i ∈ s, S.stackB T z (f i) := by
  rw [S.stackB_comm, S.stackB_sum_left]
  exact Finset.sum_congr rfl fun i _ => S.stackB_comm T (f i) z

/-- A stacked decision is its coordinate expansion in the standard basis. -/
lemma single_expand (z : S.StackIdx T → ℝ) :
    z = ∑ i, z i • (Pi.single i (1:ℝ) : S.StackIdx T → ℝ) := by
  conv_lhs => rw [← Finset.univ_sum_single z]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Pi.single_smul, smul_eq_mul, mul_one]

/-! #### The paper's `H_T`, `d_T`, `f_T` -/

/-- **The paper's `H_T`**, by polarization: `(H_T)ᵢⱼ = 2B(eᵢ, eⱼ)`. -/
noncomputable def HT : Matrix (S.StackIdx T) (S.StackIdx T) ℝ :=
  Matrix.of fun i j => 2 * S.stackB T (Pi.single i 1) (Pi.single j 1)

/-- `z'H_Tz = 2·Q(z)`: the Hessian's quadratic form is twice the second-order
part, i.e. `½z'H_Tz` is the zero-prior deviation cost. -/
lemma quadForm_HT (z : S.StackIdx T → ℝ) : quadForm (S.HT T) z = 2 * S.stackQ T z := by
  rw [← S.stackB_self]
  conv_rhs => rw [S.single_expand T z]
  rw [S.stackB_sum_left, Finset.mul_sum]
  unfold quadForm
  simp only [dotProduct, Matrix.mulVec, HT, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [S.stackB_smul_left, S.stackB_sum_right]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [S.stackB_smul_right]
  ring

lemma stackQ_nonneg (z : S.StackIdx T → ℝ) : 0 ≤ S.stackQ T z :=
  S.gCost_nonneg _ _ _ _

/-- **`H_T ≻ 0`, the value half**: the second-order part vanishes only at
`z = 0` — the block-diagonal part `‖α₁‖²_{Σ̃₀⁻¹} + Σ‖ω‖²_{Q⁻¹}` is positive
definite (`Σ̃₀ ≻ 0`, `Q ≻ 0`) and the output part is nonnegative. -/
lemma stackQ_eq_zero (z : S.StackIdx T → ℝ) (h : S.stackQ T z = 0) : z = 0 := by
  unfold stackQ gCost at h
  have hpen := S.priorPen_nonneg 0 (S.stackE T z)
  have hcost : (0:ℝ) ≤ S.glq.cost (S.stackE T z) (S.stackW T z) T :=
    Finset.sum_nonneg fun k _ => S.glq.stage_nonneg _ _
  have hpen0 : S.priorPen 0 (S.stackE T z) = 0 := by linarith
  have hcost0 : S.glq.cost (S.stackE T z) (S.stackW T z) T = 0 := by linarith
  -- the `α₁` block: `‖α₁‖²_{Σ̃₀⁻¹} = 0 ⇒ α₁ = 0`
  have hα : (fun i => z (Sum.inl i)) = 0 := by
    unfold priorPen stackE at hpen0
    rw [sub_zero, quadForm_symmPinv_U₁] at hpen0
    have hpen0' : quadForm (sigTildeInv S.hSig0.1) (fun i => z (Sum.inl i)) = 0 := by
      linarith
    by_contra hne
    exact absurd hpen0' (ne_of_gt ((sigTildeInv_posDef S.hSig0).quadForm_pos hne))
  -- the noise block: each stage's `Q⁻¹`-energy vanishes
  have hω : ∀ k < T, S.stackW T z k = 0 := by
    intro k hk
    have h7 : ∀ j ∈ Finset.range T, (0:ℝ)
        ≤ quadForm S.glq.Qs (S.glq.traj (S.stackE T z) (S.stackW T z) j)
          + quadForm S.glq.Ru (S.stackW T z j) :=
      fun j _ => S.glq.stage_nonneg _ _
    have h8 := (Finset.sum_eq_zero_iff_of_nonneg h7).mp hcost0 k
      (Finset.mem_range.mpr hk)
    have h9 := S.glq.hQs.quadForm_nonneg (S.glq.traj (S.stackE T z) (S.stackW T z) k)
    have h10 := S.glq.hRu.posSemidef.quadForm_nonneg (S.stackW T z k)
    have hRu0 : quadForm S.glq.Ru (S.stackW T z k) = 0 := by linarith
    by_contra hne
    exact absurd hRu0 (ne_of_gt (S.glq.hRu.quadForm_pos hne))
  funext i
  cases i with
  | inl i => exact congrFun hα i
  | inr q =>
    have h1 := congrFun (hω q.1 q.1.2) q.2
    unfold stackW at h1
    rw [padCtrl_lt _ q.1.2] at h1
    simpa using h1

theorem HT_isHermitian : (S.HT T).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  rw [star_trivial]
  simp only [HT, Matrix.of_apply]
  rw [S.stackB_comm]

/-- **`H_T ≻ 0`** — the paper's "since `Σ̃₀ > 0` and `Q > 0`, the block
diagonal is positive definite and hence `H_T > 0`". -/
theorem HT_posDef : (S.HT T).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (S.HT_isHermitian T) fun z hz => ?_
  rw [star_trivial]
  show 0 < quadForm (S.HT T) z
  rw [S.quadForm_HT]
  have h1 := S.stackQ_nonneg T z
  have h2 : S.stackQ T z ≠ 0 := fun h => hz (S.stackQ_eq_zero T z h)
  have h3 : 0 < S.stackQ T z := lt_of_le_of_ne h1 (Ne.symm h2)
  linarith

/-- Linearity of the cross term in the direction (second slot). -/
lemma crossTerm_add_right (a e₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ)
    (d d' : Fin n → ℝ) (δ δ' : ℕ → Fin m → ℝ) (T : ℕ) :
    S.crossTerm a e₀ ω (d + d') (fun j => δ j + δ' j) T
      = S.crossTerm a e₀ ω d δ T + S.crossTerm a e₀ ω d' δ' T := by
  unfold crossTerm LQSystem.costCross
  rw [Matrix.mulVec_add, dotProduct_add]
  have h3 : ∀ k ∈ Finset.range T,
      S.glq.traj e₀ ω k ⬝ᵥ (S.glq.Qs *ᵥ S.glq.traj (d + d') (fun j => δ j + δ' j) k)
        + ω k ⬝ᵥ (S.glq.Ru *ᵥ (δ k + δ' k))
      = (S.glq.traj e₀ ω k ⬝ᵥ (S.glq.Qs *ᵥ S.glq.traj d δ k)
          + ω k ⬝ᵥ (S.glq.Ru *ᵥ δ k))
        + (S.glq.traj e₀ ω k ⬝ᵥ (S.glq.Qs *ᵥ S.glq.traj d' δ' k)
          + ω k ⬝ᵥ (S.glq.Ru *ᵥ δ' k)) := by
    intro k _
    rw [S.glq.traj_add d d' δ δ' k, Matrix.mulVec_add, dotProduct_add,
      Matrix.mulVec_add, dotProduct_add]
    ring
  rw [Finset.sum_congr rfl h3, Finset.sum_add_distrib]
  ring

lemma crossTerm_smul_right (c : ℝ) (a e₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ)
    (d : Fin n → ℝ) (δ : ℕ → Fin m → ℝ) (T : ℕ) :
    S.crossTerm a e₀ ω (c • d) (fun j => c • δ j) T = c * S.crossTerm a e₀ ω d δ T := by
  unfold crossTerm LQSystem.costCross
  rw [Matrix.mulVec_smul, dotProduct_smul]
  have h3 : ∀ k ∈ Finset.range T,
      S.glq.traj e₀ ω k ⬝ᵥ (S.glq.Qs *ᵥ S.glq.traj (c • d) (fun j => c • δ j) k)
        + ω k ⬝ᵥ (S.glq.Ru *ᵥ (c • δ k))
      = c * (S.glq.traj e₀ ω k ⬝ᵥ (S.glq.Qs *ᵥ S.glq.traj d δ k)
          + ω k ⬝ᵥ (S.glq.Ru *ᵥ δ k)) := by
    intro k _
    rw [S.glq.traj_smul c d δ k, Matrix.mulVec_smul, dotProduct_smul,
      Matrix.mulVec_smul, dotProduct_smul]
    simp only [smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl h3, ← Finset.mul_sum]
  simp only [smul_eq_mul]
  ring

/-- The first-order part of the cost at the base decision `(a, 0)`, as a
function of the stacked direction. -/
noncomputable def stackL (a : Fin n → ℝ) (z : S.StackIdx T → ℝ) : ℝ :=
  S.crossTerm a a 0 (S.stackE T z) (S.stackW T z) T

lemma stackL_add (a : Fin n → ℝ) (z z' : S.StackIdx T → ℝ) :
    S.stackL T a (z + z') = S.stackL T a z + S.stackL T a z' := by
  unfold stackL
  rw [S.stackE_add]
  have hw : S.stackW T (z + z') = fun j => S.stackW T z j + S.stackW T z' j :=
    funext fun j => S.stackW_add T z z' j
  rw [hw]
  exact S.crossTerm_add_right a a 0 _ _ _ _ T

lemma stackL_smul (a : Fin n → ℝ) (c : ℝ) (z : S.StackIdx T → ℝ) :
    S.stackL T a (c • z) = c * S.stackL T a z := by
  unfold stackL
  rw [S.stackE_smul]
  have hw : S.stackW T (c • z) = fun j => c • S.stackW T z j :=
    funext fun j => S.stackW_smul T c z j
  rw [hw]
  exact S.crossTerm_smul_right c a a 0 _ _ T

lemma stackL_zero (a : Fin n → ℝ) : S.stackL T a 0 = 0 := by
  have h := S.stackL_smul T a (0:ℝ) (0 : S.StackIdx T → ℝ)
  simpa using h

lemma stackL_sum (a : Fin n → ℝ) {ι' : Type*} (s : Finset ι')
    (f : ι' → S.StackIdx T → ℝ) :
    S.stackL T a (∑ i ∈ s, f i) = ∑ i ∈ s, S.stackL T a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [S.stackL_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, S.stackL_add, ih]

/-- **The paper's `d_T`**: the gradient of `V_T` at the base decision
`(a, 0)`, `(d_T)ᵢ = 2·crossTerm(a, a, 0; eᵢ)`. -/
noncomputable def dT (a : Fin n → ℝ) : S.StackIdx T → ℝ :=
  fun i => 2 * S.stackL T a (Pi.single i 1)

/-- **The paper's `f_T`**: the cost of the base decision `(a, 0)`. -/
noncomputable def fT (a : Fin n → ℝ) : ℝ := S.gCost a a 0 T

lemma dT_dotProduct (a : Fin n → ℝ) (z : S.StackIdx T → ℝ) :
    S.dT T a ⬝ᵥ z = 2 * S.stackL T a z := by
  conv_rhs => rw [S.single_expand T z]
  rw [S.stackL_sum, Finset.mul_sum]
  unfold dotProduct dT
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [S.stackL_smul]
  ring

/-- **The cost is the paper's quadratic**: `V_T(z) = ½z'H_Tz + d_T'z + f_T`. -/
theorem stackCost_eq (a : Fin n → ℝ) (z : S.StackIdx T → ℝ) :
    S.gCost a (a + S.stackE T z) (S.stackW T z) T
      = quadForm (S.HT T) z / 2 + S.dT T a ⬝ᵥ z + S.fT T a := by
  have h := S.gCost_add_smul a a (S.stackE T z) 0 (S.stackW T z) T 1
  simp only [one_smul, one_pow, mul_one, one_mul] at h
  have hfun : (fun j => (0 : ℕ → Fin m → ℝ) j + S.stackW T z j) = S.stackW T z := by
    funext j
    simp
  rw [hfun] at h
  rw [h, S.quadForm_HT, S.dT_dotProduct]
  unfold fT stackQ stackL
  ring

/-- **The paper's `ẑ_T = −H_T⁻¹d_T`.** -/
noncomputable def zhat (a : Fin n → ℝ) : S.StackIdx T → ℝ :=
  -((S.HT T)⁻¹ *ᵥ S.dT T a)

/-- **`eq:gap` on the stacked decision, by `eq:quadmin`**:
`V_T(z) = V_T(ẑ_T) + ½‖z − ẑ_T‖²_{H_T}`, and `½‖δz‖²_{H_T}` expanded along the
two contributions to `H_T` is the zero-prior deviation cost
`‖δα₁‖²_{Σ̃₀⁻¹} + Σ(‖δω‖²_{Q⁻¹} + ‖δν‖²_{R⁻¹})` (`stackQ`). -/
theorem stackCost_expand (a : Fin n → ℝ) (z : S.StackIdx T → ℝ) :
    S.gCost a (a + S.stackE T z) (S.stackW T z) T
      = S.gCost a (a + S.stackE T (S.zhat T a)) (S.stackW T (S.zhat T a)) T
        + S.stackQ T (z - S.zhat T a) := by
  rw [S.stackCost_eq, S.stackCost_eq]
  unfold zhat
  rw [quadmin_expand (S.HT_posDef T) (S.dT T a) (S.fT T a) z, S.quadForm_HT,
    S.quadForm_HT]
  ring

/-- The value is attained at `ẑ_T` (minimality of `ẑ_T`, from `eq:quadmin`,
against joint optimality of the value). -/
theorem value_eq_stack_zhat (a : Fin n → ℝ) :
    S.value a T = S.gCost a (a + S.stackE T (S.zhat T a)) (S.stackW T (S.zhat T a)) T := by
  obtain ⟨z, hz, hzω⟩ := S.exists_stack_of_feasible T (S.optInit_feasible a T)
    (S.optNoise a T)
  have h1 : S.gCost a (a + S.stackE T z) (S.stackW T z) T = S.value a T := by
    rw [← S.gCost_optNoise a T, ← hz]
    unfold gCost
    congr 2
    exact S.glq.cost_congr _ fun j hj => hzω j hj
  have h2 : S.gCost a (a + S.stackE T (S.zhat T a)) (S.stackW T (S.zhat T a)) T
      ≤ S.gCost a (a + S.stackE T z) (S.stackW T z) T := by
    rw [S.stackCost_expand T a z]
    linarith [S.stackQ_nonneg T (z - S.zhat T a)]
  have h3 := S.value_le_gCost (S.stack_feasible T a (S.zhat T a)) (S.stackW T (S.zhat T a)) T
  linarith

/-- **The unique minimizer is `ẑ_T`** (`eq:quadmin`, the `H_T ≻ 0` half of
`lem:exist`): a stacked decision attaining the value is `ẑ_T`. -/
theorem stack_eq_zhat_of_min (a : Fin n → ℝ) (z : S.StackIdx T → ℝ)
    (h : S.gCost a (a + S.stackE T z) (S.stackW T z) T = S.value a T) :
    z = S.zhat T a := by
  rw [S.value_eq_stack_zhat, S.stackCost_eq, S.stackCost_eq] at h
  unfold zhat at h ⊢
  exact ((quadmin (S.HT_posDef T) (S.dT T a) (S.fT T a) z).2).mp h

/-- The optimizer's coordinates are `ẑ_T`: `x̂(0|T) = x̄₀ + U₁α̂₁,T`. -/
theorem optInit_eq_zhat (a : Fin n → ℝ) :
    S.optInit a T = a + S.stackE T (S.zhat T a) := by
  obtain ⟨z, hz, hzω⟩ := S.exists_stack_of_feasible T (S.optInit_feasible a T)
    (S.optNoise a T)
  have h1 : S.gCost a (a + S.stackE T z) (S.stackW T z) T = S.value a T := by
    rw [← S.gCost_optNoise a T, ← hz]
    unfold gCost
    congr 2
    exact S.glq.cost_congr _ fun j hj => hzω j hj
  rw [hz, S.stack_eq_zhat_of_min T a z h1]

/-- The optimizer's noise on the horizon is the noise block of `ẑ_T`. -/
theorem optNoise_eq_zhat (a : Fin n → ℝ) (k : ℕ) (hk : k < T) :
    S.optNoise a T k = S.stackW T (S.zhat T a) k := by
  obtain ⟨z, hz, hzω⟩ := S.exists_stack_of_feasible T (S.optInit_feasible a T)
    (S.optNoise a T)
  have h1 : S.gCost a (a + S.stackE T z) (S.stackW T z) T = S.value a T := by
    rw [← S.gCost_optNoise a T, ← hz]
    unfold gCost
    congr 2
    exact S.glq.cost_congr _ fun j hj => hzω j hj
  rw [← hzω k hk, S.stack_eq_zhat_of_min T a z h1]

end Stacked

/-! ### Uniqueness (`lem:exist`, uniqueness half): strict convexity of the
stacked quadratic, `H_T ≻ 0` (B11, `eq:quadmin`). -/

/-- A feasible pair attaining the value agrees with the optimizer in
both components (noise on the horizon) — its stacked coordinates are the
unique minimizer `ẑ_T`. -/
theorem optimal_pair_unique' {a e₀ : Fin n → ℝ} {ω : ℕ → Fin m → ℝ}
    {T : ℕ} (hfeas : S.Feasible a e₀)
    (hmin : S.gCost a e₀ ω T = S.value a T) :
    e₀ = S.optInit a T ∧ ∀ k < T, ω k = S.optNoise a T k := by
  obtain ⟨z, hz, hzω⟩ := S.exists_stack_of_feasible T hfeas ω
  have h1 : S.gCost a (a + S.stackE T z) (S.stackW T z) T = S.value a T := by
    rw [← hmin, ← hz]
    unfold gCost
    congr 2
    exact S.glq.cost_congr _ fun j hj => hzω j hj
  have hzz := S.stack_eq_zhat_of_min T a z h1
  refine ⟨?_, fun k hk => ?_⟩
  · rw [hz, hzz, S.optInit_eq_zhat]
  · rw [← hzω k hk, hzz, S.optNoise_eq_zhat T a k hk]

/-- The optimal initial error is homogeneous in the prior mismatch. -/
lemma optInit_smul (c : ℝ) (a : Fin n → ℝ) (T : ℕ) :
    S.optInit (c • a) T = c • S.optInit a T := by
  have hcrit : S.IsCritical (c • a) (c • S.optInit a T)
      (fun j => c • S.optNoise a T j) T := by
    refine ⟨S.feasible_smul c (S.optInit_feasible a T),
      fun d δ hd => ?_⟩
    rw [S.crossTerm_smul c a _ _ d δ T,
      (S.opt_isCritical a T).2 d δ hd, mul_zero]
  have hmin : S.gCost (c • a) (c • S.optInit a T)
      (fun j => c • S.optNoise a T j) T = S.value (c • a) T := by
    refine le_antisymm ?_ (S.value_le_gCost hcrit.1 _ T)
    have h1 := S.isMin_of_isCritical hcrit
      (S.optInit_feasible (c • a) T) (S.optNoise (c • a) T)
    rw [S.gCost_optNoise (c • a) T] at h1
    exact h1
  exact ((S.optimal_pair_unique' hcrit.1 hmin).1).symm

/-- The optimal noise is homogeneous in the prior mismatch. -/
lemma optNoise_smul (c : ℝ) (a : Fin n → ℝ) (T : ℕ) (k : ℕ) :
    S.optNoise (c • a) T k = c • S.optNoise a T k := by
  by_cases hk : k < T
  · have hcrit : S.IsCritical (c • a) (c • S.optInit a T)
        (fun j => c • S.optNoise a T j) T := by
      refine ⟨S.feasible_smul c (S.optInit_feasible a T),
        fun d δ hd => ?_⟩
      rw [S.crossTerm_smul c a _ _ d δ T,
        (S.opt_isCritical a T).2 d δ hd, mul_zero]
    have hmin : S.gCost (c • a) (c • S.optInit a T)
        (fun j => c • S.optNoise a T j) T = S.value (c • a) T := by
      refine le_antisymm ?_ (S.value_le_gCost hcrit.1 _ T)
      have h1 := S.isMin_of_isCritical hcrit
        (S.optInit_feasible (c • a) T) (S.optNoise (c • a) T)
      rw [S.gCost_optNoise (c • a) T] at h1
      exact h1
    exact ((S.optimal_pair_unique' hcrit.1 hmin).2 k hk).symm
  · unfold optNoise
    rw [if_neg hk, if_neg hk, smul_zero]

/-- The optimal terminal error `x(T) − x̂(T|T)`: the trajectory of the
optimal pair. -/
noncomputable def optTerm (a : Fin n → ℝ) (T : ℕ) : Fin n → ℝ :=
  S.glq.traj (S.optInit a T) (S.optNoise a T) T

lemma optTerm_smul (c : ℝ) (a : Fin n → ℝ) (T : ℕ) :
    S.optTerm (c • a) T = c • S.optTerm a T := by
  unfold optTerm
  rw [S.optInit_smul]
  have h1 : S.optNoise (c • a) T = fun j => c • S.optNoise a T j :=
    funext fun k => S.optNoise_smul c a T k
  rw [h1]
  exact S.glq.traj_smul c _ _ T

lemma optTerm_zero (T : ℕ) : S.optTerm (0 : Fin n → ℝ) T = 0 := by
  have h := S.optTerm_smul 0 0 T
  simpa using h

/-! ### Stability: `def:GAS` literally, with the σ-form as the derived
characterization -/

/-- **`def:GAS`, literal**: there is a class-KL comparison function
`β` with `‖x(k) − x̂(k)‖ ≤ β(‖x(0) − x̄₀‖, k)`, in the paper's Euclidean
norm `‖·‖₂` (`norm₂`). -/
@[blueprint "def:GAS"
  (title := "GAS estimation")
  (latexEnv := "definition")
  (statement := /-- An estimator is GAS if there is a class-$\mc{KL}$ function $\beta$ with $\norm{x(k) - \xhat(k)} \leq \beta(\norm{x(0) - \ox_0}, k)$ for all $k \geq 0$ and all $x(0), \ox_0$. -/)]
def IsGAS : Prop :=
  ∃ β : KLFun, ∀ (k : ℕ) (a : Fin n → ℝ),
    norm₂ (S.optTerm a k) ≤ β (norm₂ a) k

/-- The σ-form of GAS — the linear-rate characterization the proofs
construct (Euclidean norm). -/
@[blueprint "def:GAS:sigma"
  (title := /-- GAS, $\sigma$-form -/)
  (latexEnv := "definition")
  (statement := /-- The $\sigma$-form of GAS for a linear estimator: there is $\sigma(k) \tends 0$ with $\norm{x(k) - \xhat(k)} \leq \sigma(k)\norm{x(0) - \ox_0}$ for all $k$, $x(0)$, $\ox_0$. -/)]
def IsGASsigma : Prop :=
  ∃ σ : ℕ → ℝ, Tendsto σ atTop (nhds 0) ∧
    ∀ (T : ℕ) (a : Fin n → ℝ), norm₂ (S.optTerm a T) ≤ σ T * norm₂ a


/-- **`def:GAS` ⟺ the σ-form** — by linearity of the optimizer (the
paper's own remark: for a linear estimator the KL function may be
taken as `β(r,k) = α(k)·r`). -/
theorem isGAS_iff_sigma : S.IsGAS ↔ S.IsGASsigma := by
  constructor
  · rintro ⟨β, hβ⟩
    refine ⟨fun k => (β : ℝ → ℕ → ℝ) 1 k,
      β.tendsto_zero' 1 one_pos.le, ?_⟩
    intro T a
    by_cases ha : a = 0
    · subst ha
      rw [S.optTerm_zero, norm₂_zero, mul_zero]
    · have hnorm : 0 < norm₂ a := norm₂_pos_iff.mpr ha
      have h2 : S.optTerm a T = norm₂ a • S.optTerm ((norm₂ a)⁻¹ • a) T := by
        rw [← S.optTerm_smul, smul_smul,
          mul_inv_cancel₀ hnorm.ne', one_smul]
      have h3 : norm₂ ((norm₂ a)⁻¹ • a) = 1 := by
        rw [norm₂_smul, abs_of_pos (inv_pos.mpr hnorm),
          inv_mul_cancel₀ hnorm.ne']
      have h4 := hβ T ((norm₂ a)⁻¹ • a)
      rw [h3] at h4
      rw [h2, norm₂_smul, abs_of_pos hnorm]
      calc norm₂ a * norm₂ (S.optTerm ((norm₂ a)⁻¹ • a) T)
          ≤ norm₂ a * (β : ℝ → ℕ → ℝ) 1 T :=
            mul_le_mul_of_nonneg_left h4 hnorm.le
        _ = (β : ℝ → ℕ → ℝ) 1 T * norm₂ a := mul_comm _ _
  · rintro ⟨σ, hσ0, hσb⟩
    obtain ⟨α, hpos, hanti, h0, hle⟩ := exists_antitone_rate hσ0
    refine ⟨KLFun.ofRate α hpos hanti h0, ?_⟩
    intro k a
    have h1 := hσb k a
    have h2 : σ k * norm₂ a ≤ α k * norm₂ a :=
      mul_le_mul_of_nonneg_right (hle k) (norm₂_nonneg _)
    rw [KLFun.ofRate_apply]
    linarith

/-- The sup-norm σ-form — the internal form the operator-norm arguments
produce; equivalent to the Euclidean σ-form through
`‖x‖∞ ≤ ‖x‖₂ ≤ √n·‖x‖∞`. -/
def IsGASsup : Prop :=
  ∃ σ : ℕ → ℝ, Tendsto σ atTop (nhds 0) ∧
    ∀ (T : ℕ) (a : Fin n → ℝ), ‖S.optTerm a T‖ ≤ σ T * ‖a‖

theorem isGASsigma_iff_sup : S.IsGASsigma ↔ S.IsGASsup := by
  set c : ℝ := Real.sqrt (Fintype.card (Fin n) : ℝ) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hrate : ∀ σ : ℕ → ℝ, Tendsto σ atTop (nhds 0) →
      Tendsto (fun T => c * max (σ T) 0) atTop (nhds 0) := by
    intro σ hσ0
    have h1 : Tendsto (fun T => max (σ T) 0) atTop (nhds 0) := by
      have h2 := hσ0.max (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ)))
      simpa using h2
    have h3 := h1.const_mul c
    simpa using h3
  constructor
  · rintro ⟨σ, hσ0, hσb⟩
    refine ⟨fun T => c * max (σ T) 0, hrate σ hσ0, fun T a => ?_⟩
    have h1 := norm_le_enorm (S.optTerm a T)
    have h2 := hσb T a
    have h3 := norm₂_le_sqrt_card_mul_norm a
    have h4 : σ T * norm₂ a ≤ max (σ T) 0 * norm₂ a :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm₂_nonneg _)
    have h5 : max (σ T) 0 * norm₂ a ≤ max (σ T) 0 * (c * ‖a‖) :=
      mul_le_mul_of_nonneg_left h3 (le_max_right _ _)
    calc ‖S.optTerm a T‖ ≤ norm₂ (S.optTerm a T) := h1
      _ ≤ σ T * norm₂ a := h2
      _ ≤ max (σ T) 0 * (c * ‖a‖) := h4.trans h5
      _ = c * max (σ T) 0 * ‖a‖ := by ring
  · rintro ⟨σ, hσ0, hσb⟩
    refine ⟨fun T => c * max (σ T) 0, hrate σ hσ0, fun T a => ?_⟩
    have h1 := norm₂_le_sqrt_card_mul_norm (S.optTerm a T)
    have h2 := hσb T a
    have h3 := norm_le_enorm a
    have h4 : σ T * ‖a‖ ≤ max (σ T) 0 * ‖a‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have h5 : max (σ T) 0 * ‖a‖ ≤ max (σ T) 0 * norm₂ a :=
      mul_le_mul_of_nonneg_left h3 (le_max_right _ _)
    calc norm₂ (S.optTerm a T) ≤ c * ‖S.optTerm a T‖ := h1
      _ ≤ c * (σ T * ‖a‖) := mul_le_mul_of_nonneg_left h2 hc0
      _ ≤ c * (max (σ T) 0 * norm₂ a) :=
          mul_le_mul_of_nonneg_left (h4.trans h5) hc0
      _ = c * max (σ T) 0 * norm₂ a := by ring

/-! ### The invariant standing conditions -/

/-- The real reachability map. -/
noncomputable def realReachMap :
    (Fin n → Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun := fun us => ∑ j : Fin n, (S.A ^ (j : ℕ) * S.G) *ᵥ us j
  map_add' := fun us vs => by
    simp only [Pi.add_apply, Matrix.mulVec_add]
    rw [Finset.sum_add_distrib]
  map_smul' := fun c us => by
    simp only [Pi.smul_apply, Matrix.mulVec_smul, RingHom.id_apply]
    rw [Finset.smul_sum]

/-- The reachable subspace of `(A, G)`. -/
noncomputable def reachSub : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.range S.realReachMap

/-- The stabilizable subspace `V₁ = reachable ⊔ stable`. -/
noncomputable def stabilizableSub : Submodule ℝ (Fin n → ℝ) :=
  S.reachSub ⊔ stableSub S.A

/-- The unstable, uncontrollable subspace (D1): the dot-product
annihilator of the stabilizable subspace — the span of
`col(0, I_{n₂})` in the orthogonal canonical form of the paper. -/
noncomputable def uucSub : Submodule ℝ (Fin n → ℝ) where
  carrier := {v | ∀ u ∈ S.stabilizableSub, u ⬝ᵥ v = 0}
  add_mem' := fun ha hb u hu => by
    rw [dotProduct_add, ha u hu, hb u hu, add_zero]
  zero_mem' := fun u _ => by rw [dotProduct_zero]
  smul_mem' := fun c v hv u hu => by
    rw [dotProduct_smul, hv u hu, smul_zero]

/-- **C1**: `(A, C)` is detectable. -/
@[blueprint "def:C1"
  (title := "Condition C1")
  (latexEnv := "definition")
  (statement := /-- $(A, C)$ is detectable. -/)]
def C1 : Prop := IsDetectable (complexify S.A) (complexify S.C)

/-- **C2**: the kernel of the prior meets the unstable, uncontrollable
subspace only at the origin. -/
@[blueprint "def:C2"
  (title := "Condition C2")
  (latexEnv := "definition")
  (statement := /-- The kernel of $\Sigma_0$ meets the unstable, uncontrollable subspace only at the origin: $\Sigma_0 v = 0$ and $v$ in the unstable uncontrollable subspace imply $v = 0$. -/)]
def C2 : Prop := ∀ v : Fin n → ℝ, S.Sig0 *ᵥ v = 0 → v ∈ S.uucSub →
  v = 0

end GeneralSystem

end Estimation
