import TVKF.LinearSystems.IOSS
import TVKF.LinearSystems.EigenBounds
import Architect

/-!
# The weighted discrete Lyapunov equation (B5)

For Schur-stable `F` and a weight `W`, the series
`S = ∑ₖ (Fᵏ)ᵀ W Fᵏ` solves the discrete Lyapunov equation
`S − Fᵀ S F = W` — the paper's `eq:cc` witness — uniquely, and is psd
for psd `W`. Generalizes `lyapSum` (the `W = 1` case in `IOSS.lean`).
-/

namespace LinearSystems

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {F W : Matrix ι ι ℝ}

open scoped Matrix.Norms.Operator

/-- The weighted Lyapunov sum `S = ∑ₖ (Fᵏ)ᵀ W Fᵏ`. -/
noncomputable def lyapSumW (F W : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∑' k : ℕ, (F ^ k)ᵀ * W * F ^ k

lemma summable_lyapTermW (hF : IsSchurStable F) (W : Matrix ι ι ℝ) :
    Summable (fun k : ℕ => (F ^ k)ᵀ * W * F ^ k) := by
  obtain ⟨c, ρ, hc, hρ0, hρ1, hpow⟩ := hF.exists_pow_norm_le
  obtain ⟨c', ρ', hc', hρ0', hρ1', hpow'⟩ :=
    hF.transpose.exists_pow_norm_le
  refine Summable.of_norm_bounded
    (g := fun k => (c' * c * ‖W‖) * (ρ' * ρ) ^ k) ?_ ?_
  · have h1 : (0:ℝ) ≤ ρ' * ρ := by positivity
    have h2 : ρ' * ρ < 1 := by nlinarith
    exact (summable_geometric_of_lt_one h1 h2).mul_left _
  · intro k
    have ht : ‖(F ^ k)ᵀ‖ ≤ c' * ρ' ^ k := by
      rw [Matrix.transpose_pow]
      exact hpow' k
    have hW : (0:ℝ) ≤ ‖W‖ := norm_nonneg _
    have h4 : (0:ℝ) ≤ ‖F ^ k‖ := norm_nonneg _
    have h5 : (0:ℝ) ≤ c * ρ ^ k := by positivity
    have h6 : (0:ℝ) ≤ c' * ρ' ^ k := by positivity
    have h7 : (0:ℝ) ≤ ‖(F ^ k)ᵀ‖ := norm_nonneg _
    calc ‖(F ^ k)ᵀ * W * F ^ k‖
        ≤ ‖(F ^ k)ᵀ * W‖ * ‖F ^ k‖ := Matrix.linfty_opNorm_mul _ _
      _ ≤ ‖(F ^ k)ᵀ‖ * ‖W‖ * ‖F ^ k‖ := by
          have := Matrix.linfty_opNorm_mul (F ^ k)ᵀ W
          nlinarith
      _ ≤ (c' * ρ' ^ k) * ‖W‖ * (c * ρ ^ k) := by
          have h9 : ‖(F ^ k)ᵀ‖ * ‖W‖ ≤ (c' * ρ' ^ k) * ‖W‖ :=
            mul_le_mul_of_nonneg_right ht hW
          have h10 : ‖(F ^ k)ᵀ‖ * ‖W‖ * ‖F ^ k‖
              ≤ (c' * ρ' ^ k) * ‖W‖ * ‖F ^ k‖ :=
            mul_le_mul_of_nonneg_right h9 h4
          have h11 : (c' * ρ' ^ k) * ‖W‖ * ‖F ^ k‖
              ≤ (c' * ρ' ^ k) * ‖W‖ * (c * ρ ^ k) := by
            refine mul_le_mul_of_nonneg_left (hpow k) ?_
            positivity
          linarith
      _ = (c' * c * ‖W‖) * (ρ' * ρ) ^ k := by
          rw [mul_pow]
          ring

/-- The quadratic form of the weighted sum is the weighted orbit
energy. -/
lemma quadForm_lyapSumW (hF : IsSchurStable F) (W : Matrix ι ι ℝ)
    (x : ι → ℝ) :
    quadForm (lyapSumW F W) x = ∑' k, quadForm W (F ^ k *ᵥ x) := by
  have hL : IsLinearMap ℝ (fun M : Matrix ι ι ℝ => M *ᵥ x) :=
    ⟨fun M N => Matrix.add_mulVec M N x,
      fun c M => Matrix.smul_mulVec c M x⟩
  have hmv : (∑' k : ℕ, (F ^ k)ᵀ * W * F ^ k) *ᵥ x
      = ∑' k : ℕ, ((F ^ k)ᵀ * W * F ^ k) *ᵥ x := by
    have h1 := (LinearMap.toContinuousLinearMap
      (hL.mk' _)).map_tsum (summable_lyapTermW hF W)
    simpa only [LinearMap.coe_toContinuousLinearMap',
      IsLinearMap.mk'_apply] using h1
  have hsum : Summable (fun k => ((F ^ k)ᵀ * W * F ^ k) *ᵥ x) := by
    have h2 := (LinearMap.toContinuousLinearMap
      (hL.mk' _)).summable (summable_lyapTermW hF W)
    simpa only [LinearMap.coe_toContinuousLinearMap',
      IsLinearMap.mk'_apply] using h2
  have hL2 : IsLinearMap ℝ (fun v : ι → ℝ => x ⬝ᵥ v) :=
    ⟨fun a b => dotProduct_add x a b, fun c v => by
      rw [dotProduct_smul, smul_eq_mul]⟩
  have hdp : x ⬝ᵥ (∑' k : ℕ, ((F ^ k)ᵀ * W * F ^ k) *ᵥ x)
      = ∑' k : ℕ, x ⬝ᵥ (((F ^ k)ᵀ * W * F ^ k) *ᵥ x) := by
    have h3 := (LinearMap.toContinuousLinearMap
      (hL2.mk' _)).map_tsum hsum
    simpa only [LinearMap.coe_toContinuousLinearMap',
      IsLinearMap.mk'_apply] using h3
  unfold lyapSumW quadForm
  rw [hmv, hdp]
  refine tsum_congr fun k => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec_eq, Matrix.transpose_transpose]

/-- **The discrete Lyapunov equation**: the weighted sum solves
`S − Fᵀ S F = W` — the witness of the paper's `eq:cc`. -/
theorem lyapSumW_sub_conj (hF : IsSchurStable F) (W : Matrix ι ι ℝ) :
    lyapSumW F W - Fᵀ * lyapSumW F W * F = W := by
  have hL : IsLinearMap ℝ (fun M : Matrix ι ι ℝ => Fᵀ * M * F) :=
    ⟨fun M N => by rw [Matrix.mul_add, Matrix.add_mul],
      fun c M => by rw [Matrix.mul_smul, Matrix.smul_mul]⟩
  have hshift : Fᵀ * (∑' k : ℕ, (F ^ k)ᵀ * W * F ^ k) * F
      = ∑' k : ℕ, Fᵀ * ((F ^ k)ᵀ * W * F ^ k) * F := by
    have h1 := (LinearMap.toContinuousLinearMap
      (hL.mk' _)).map_tsum (summable_lyapTermW hF W)
    simpa only [LinearMap.coe_toContinuousLinearMap',
      IsLinearMap.mk'_apply] using h1
  have hterm : ∀ k : ℕ, Fᵀ * ((F ^ k)ᵀ * W * F ^ k) * F
      = (F ^ (k + 1))ᵀ * W * F ^ (k + 1) := by
    intro k
    rw [pow_succ, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hzero := (summable_lyapTermW hF W).tsum_eq_zero_add
  have h0 : (F ^ 0)ᵀ * W * F ^ 0 = W := by
    rw [pow_zero, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  unfold lyapSumW
  rw [hshift]
  have hcongr : (∑' k : ℕ, Fᵀ * ((F ^ k)ᵀ * W * F ^ k) * F)
      = ∑' k : ℕ, (F ^ (k + 1))ᵀ * W * F ^ (k + 1) :=
    tsum_congr hterm
  rw [hcongr, hzero, h0]
  abel

/-- Uniqueness of the Lyapunov solution for Schur `F`. -/
theorem lyapunov_solution_unique (hF : IsSchurStable F)
    {S₁ S₂ : Matrix ι ι ℝ} (h₁ : S₁ - Fᵀ * S₁ * F = W)
    (h₂ : S₂ - Fᵀ * S₂ * F = W) : S₁ = S₂ := by
  set D := S₁ - S₂ with hD
  have hDrec : D = Fᵀ * D * F := by
    have h3 : S₁ - Fᵀ * S₁ * F = S₂ - Fᵀ * S₂ * F := by rw [h₁, h₂]
    have h4 : S₁ - S₂ = Fᵀ * S₁ * F - Fᵀ * S₂ * F := by
      rw [sub_eq_sub_iff_sub_eq_sub] at h3
      exact h3
    rw [hD]
    calc S₁ - S₂ = Fᵀ * S₁ * F - Fᵀ * S₂ * F := h4
      _ = Fᵀ * (S₁ - S₂) * F := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
  have hiter : ∀ k : ℕ, D = ((F ^ k)ᵀ) * D * F ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.transpose_mul]
      calc D = Fᵀ * D * F := hDrec
        _ = Fᵀ * ((F ^ k)ᵀ * D * F ^ k) * F := by rw [← ih]
        _ = Fᵀ * (F ^ k)ᵀ * D * (F ^ k * F) := by
            simp only [Matrix.mul_assoc]
  obtain ⟨c, ρ, hc, hρ0, hρ1, hpow⟩ := hF.exists_pow_norm_le
  obtain ⟨c', ρ', hc', hρ0', hρ1', hpow'⟩ :=
    hF.transpose.exists_pow_norm_le
  have hbound : ∀ k : ℕ, ‖D‖ ≤ c' * c * ‖D‖ * (ρ' * ρ) ^ k := by
    intro k
    have ht : ‖(F ^ k)ᵀ‖ ≤ c' * ρ' ^ k := by
      rw [Matrix.transpose_pow]
      exact hpow' k
    have hDn : (0:ℝ) ≤ ‖D‖ := norm_nonneg _
    have h4 : (0:ℝ) ≤ ‖F ^ k‖ := norm_nonneg _
    have h5 : (0:ℝ) ≤ c * ρ ^ k := by positivity
    have h6 : (0:ℝ) ≤ c' * ρ' ^ k := by positivity
    have h7 : (0:ℝ) ≤ ‖(F ^ k)ᵀ‖ := norm_nonneg _
    calc ‖D‖ = ‖(F ^ k)ᵀ * D * F ^ k‖ := by rw [← hiter k]
      _ ≤ ‖(F ^ k)ᵀ * D‖ * ‖F ^ k‖ := Matrix.linfty_opNorm_mul _ _
      _ ≤ ‖(F ^ k)ᵀ‖ * ‖D‖ * ‖F ^ k‖ := by
          have := Matrix.linfty_opNorm_mul (F ^ k)ᵀ D
          nlinarith
      _ ≤ (c' * ρ' ^ k) * ‖D‖ * (c * ρ ^ k) := by
          have h9 : ‖(F ^ k)ᵀ‖ * ‖D‖ ≤ (c' * ρ' ^ k) * ‖D‖ :=
            mul_le_mul_of_nonneg_right ht hDn
          have h10 : ‖(F ^ k)ᵀ‖ * ‖D‖ * ‖F ^ k‖
              ≤ (c' * ρ' ^ k) * ‖D‖ * ‖F ^ k‖ :=
            mul_le_mul_of_nonneg_right h9 h4
          have h11 : (c' * ρ' ^ k) * ‖D‖ * ‖F ^ k‖
              ≤ (c' * ρ' ^ k) * ‖D‖ * (c * ρ ^ k) := by
            refine mul_le_mul_of_nonneg_left (hpow k) ?_
            positivity
          linarith
      _ = c' * c * ‖D‖ * (ρ' * ρ) ^ k := by rw [mul_pow]; ring
  have hlim : Filter.Tendsto (fun k : ℕ => c' * c * ‖D‖ * (ρ' * ρ) ^ k)
      Filter.atTop (nhds 0) := by
    have h1 : (0:ℝ) ≤ ρ' * ρ := by positivity
    have h2 : ρ' * ρ < 1 := by nlinarith
    have h3 := tendsto_pow_atTop_nhds_zero_of_lt_one h1 h2
    have h4 := h3.const_mul (c' * c * ‖D‖)
    simpa using h4
  have hD0 : ‖D‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖D‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    obtain ⟨k, hk⟩ := (hlim.eventually_lt_const hpos).exists
    exact absurd (hbound k) (not_le.mpr hk)
  have hD' : D = 0 := norm_eq_zero.mp hD0
  have h6 : S₁ = S₂ + 0 := by
    rw [← hD', hD]
    abel
  simpa using h6

/-- The weighted sum is symmetric for symmetric weights. -/
lemma lyapSumW_isHermitian (hF : IsSchurStable F)
    (hW : W.IsHermitian) : (lyapSumW F W).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  have hL : IsLinearMap ℝ (fun M : Matrix ι ι ℝ => Mᵀ) :=
    ⟨fun M N => Matrix.transpose_add M N, fun c M => rfl⟩
  have h1 : (∑' k : ℕ, (F ^ k)ᵀ * W * F ^ k)ᵀ
      = ∑' k : ℕ, ((F ^ k)ᵀ * W * F ^ k)ᵀ := by
    have h2 := (LinearMap.toContinuousLinearMap
      (hL.mk' _)).map_tsum (summable_lyapTermW hF W)
    simpa only [LinearMap.coe_toContinuousLinearMap',
      IsLinearMap.mk'_apply] using h2
  unfold lyapSumW
  rw [h1]
  refine tsum_congr fun k => ?_
  rw [Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  have hWt : Wᵀ = W := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hW
  rw [hWt, Matrix.mul_assoc]

/-- The weighted sum is psd for psd weights. -/
lemma lyapSumW_posSemidef (hF : IsSchurStable F)
    (hW : W.PosSemidef) : (lyapSumW F W).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (lyapSumW_isHermitian hF hW.1) fun x => ?_
  rw [show star x = x from star_trivial x]
  have h1 : x ⬝ᵥ (lyapSumW F W) *ᵥ x = quadForm (lyapSumW F W) x := rfl
  rw [h1, quadForm_lyapSumW hF W x]
  exact tsum_nonneg fun k => hW.quadForm_nonneg _



/-! ### `eq:cc`: the stabilizing feedback's cost is the Lyapunov
quadratic (the paper's route, not the geometric-series bound) -/

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **`eq:cc`, paper-literal**: for a stabilizing feedback `u = Kx`
(closed loop `F = A + BK` Schur), the infinite-horizon cost of the
closed-loop rollout is the Lyapunov quadratic `x₀' S x₀`, with
`S = lyapSumW F (Qs + KᵀRuK)` the unique solution of the discrete
Lyapunov equation `S − FᵀSF = Qs + KᵀRuK` (`lyapSumW_sub_conj`). The
finite-horizon cost is bounded by it. -/
theorem cost_feedback_le_lyap (Sys : LQSystem ι κ) (K : Matrix κ ι ℝ)
    (hSchur : IsSchurStable (Sys.A + Sys.B * K)) (x₀ : ι → ℝ) (T : ℕ) :
    Sys.cost x₀ (fun j => K *ᵥ ((Sys.A + Sys.B * K) ^ j *ᵥ x₀)) T
      ≤ quadForm (lyapSumW (Sys.A + Sys.B * K)
          (Sys.Qs + Kᵀ * Sys.Ru * K)) x₀ := by
  set F := Sys.A + Sys.B * K with hF
  set W := Sys.Qs + Kᵀ * Sys.Ru * K with hW
  -- each stage cost is the W-energy of the closed-loop state
  have hstage : ∀ k,
      quadForm Sys.Qs (Sys.traj x₀
          (fun j => K *ᵥ (F ^ j *ᵥ x₀)) k)
        + quadForm Sys.Ru (K *ᵥ (F ^ k *ᵥ x₀))
      = quadForm W (F ^ k *ᵥ x₀) := by
    intro k
    rw [Sys.traj_feedback K x₀ k,
      show quadForm Sys.Ru (K *ᵥ (F ^ k *ᵥ x₀))
          = quadForm (Kᵀ * Sys.Ru * K) (F ^ k *ᵥ x₀) from
        quadForm_mulVec _ _ _,
      hW, quadForm_add_matrix]
  have hWcost : Sys.cost x₀ (fun j => K *ᵥ (F ^ j *ᵥ x₀)) T
      = ∑ k ∈ Finset.range T, quadForm W (F ^ k *ᵥ x₀) := by
    unfold LQSystem.cost
    exact Finset.sum_congr rfl fun k _ => hstage k
  have hWpsd : W.PosSemidef := by
    refine Sys.hQs.add ?_
    have h := Sys.hRu.posSemidef.mul_mul_conjTranspose_same Kᵀ
    rwa [show (Kᵀ)ᴴ = K from by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]]
      at h
  rw [hWcost, quadForm_lyapSumW hSchur W x₀]
  -- finite prefix ≤ the whole nonnegative series
  refine (Summable.sum_le_tsum (Finset.range T) (fun k _ => ?_) ?_)
  · exact hWpsd.quadForm_nonneg _
  · -- summable: quadForm_lyapSumW's series
    have hsum := summable_lyapTermW hSchur W
    have hL : IsLinearMap ℝ (fun M : Matrix ι ι ℝ => x₀ ⬝ᵥ (M *ᵥ x₀)) :=
      ⟨fun M N => by rw [Matrix.add_mulVec, dotProduct_add],
        fun c M => by rw [Matrix.smul_mulVec, dotProduct_smul,
          smul_eq_mul]⟩
    have h2 := (LinearMap.toContinuousLinearMap (hL.mk' _)).summable hsum
    simp only [LinearMap.coe_toContinuousLinearMap',
      IsLinearMap.mk'_apply] at h2
    refine h2.congr fun k => ?_
    show x₀ ⬝ᵥ (((F ^ k)ᵀ * W * F ^ k) *ᵥ x₀) = quadForm W (F ^ k *ᵥ x₀)
    rw [quadForm, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec_eq, Matrix.transpose_transpose]

/-! ### `eq:cc` as the paper states it (sprint 3, S3.4)

The paper's fact: for `x⁺ = Ax + Bu` with `(A, B)` stabilizable there is
a stabilizing feedback `u = Kx` (`A + BK` Schur) whose infinite-horizon
cost is `½x₀'Sx₀ ≤ c_c‖x₀‖²`, `c_c = ½λ̄(S)`, where `S ⪰ 0` is the unique
solution of the Lyapunov equation `S − (A+BK)'S(A+BK) = Q̃ + K'R̃K`. The
paper's stage cost is `ℓ_R = ½(‖x‖²_Q̃ + ‖u‖²_R̃)`; the library's `cost`
is the stage sum without the `½`, so the paper's `V_{R,∞}` is
`½·cost`. The Euclidean norm is written `x₀ ⬝ᵥ x₀`. -/

section EqCC

variable {d k : ℕ}

/-- Stabilizable ⇒ some state feedback is Schur (the assertion of
`eq:cc`), from the cited `detect_inj` by duality. -/
@[blueprint "eq:cc:gain"
  (title := "Stabilizing feedback")
  (latexEnv := "fact")
  (statement := /-- For $x^+ = Ax + Bu$ with $(A, B)$ stabilizable there exists a stabilizing feedback law $u = Kx$, i.e. $A + BK$ is Schur. -/)]
theorem LQSystem.exists_schur_gain (Sys : LQSystem (Fin d) (Fin k))
    (hstab : IsStabilizable (complexify Sys.A) (complexify Sys.B)) :
    ∃ K : Matrix (Fin k) (Fin d) ℝ, IsSchurStable (Sys.A + Sys.B * K) := by
  have hdet : IsDetectable (complexify Sys.Aᵀ) (complexify Sys.Bᵀ) := by
    rw [complexify_transpose, complexify_transpose]
    exact hstab
  obtain ⟨L, hL⟩ := detect_inj Sys.Aᵀ Sys.Bᵀ hdet
  refine ⟨-Lᵀ, ?_⟩
  have h1 : (Sys.Aᵀ - L * Sys.Bᵀ)ᵀ = Sys.A + Sys.B * -Lᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_transpose, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_neg, sub_eq_add_neg]
  have h2 := hL.transpose
  rwa [h1] at h2

/-- **`eq:cc`**: for `(A, B)` stabilizable there is a stabilizing
feedback `u = Kx` whose infinite-horizon cost (every horizon-`T` partial
cost, with the paper's `ℓ_R = ½(‖x‖²_Q̃ + ‖u‖²_R̃)`) is at most
`½x₀'Sx₀ ≤ c_c‖x₀‖²` with `c_c = ½λ̄(S)`, where `S ⪰ 0` is the unique
solution of the Lyapunov equation `S − (A+BK)'S(A+BK) = Q̃ + K'R̃K`. -/
@[blueprint "eq:cc"
  (title := "Stabilizing feedback with bounded infinite-horizon cost")
  (latexEnv := "fact")
  (statement := /-- For $x^+ = Ax + Bu$ with $(A, B)$ stabilizable and stage cost $\tfrac12(\norm{x}^2_{\tilde Q} + \norm{u}^2_{\tilde R})$, $\tilde Q \geq 0$, $\tilde R > 0$, the stabilizing feedback of \cref{eq:cc:gain} has bounded infinite-horizon cost $V = \tfrac12 x_0'Sx_0 \leq c_c \norm{x_0}^2$ for all $x_0$, with $c_c = \tfrac12\olambda(S)$, where $S \geq 0$ is the unique solution of the Lyapunov equation $S - (A+BK)'S(A+BK) = \tilde Q + K'\tilde R K$. -/)]
theorem LQSystem.eq_cc (Sys : LQSystem (Fin d) (Fin k))
    (hstab : IsStabilizable (complexify Sys.A) (complexify Sys.B)) :
    ∃ K : Matrix (Fin k) (Fin d) ℝ, IsSchurStable (Sys.A + Sys.B * K) ∧
      ∃ (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef),
        S - (Sys.A + Sys.B * K)ᵀ * S * (Sys.A + Sys.B * K)
          = Sys.Qs + Kᵀ * Sys.Ru * K ∧
        (∀ S' : Matrix (Fin d) (Fin d) ℝ,
          S' - (Sys.A + Sys.B * K)ᵀ * S' * (Sys.A + Sys.B * K)
            = Sys.Qs + Kᵀ * Sys.Ru * K → S' = S) ∧
        ∀ (x₀ : Fin d → ℝ) (T : ℕ),
          (1 / 2) * Sys.cost x₀ (fun j => K *ᵥ ((Sys.A + Sys.B * K) ^ j *ᵥ x₀)) T
              ≤ (1 / 2) * quadForm S x₀ ∧
            (1 / 2) * quadForm S x₀ ≤ ((1 / 2) * eigMax hS.1) * (x₀ ⬝ᵥ x₀) := by
  obtain ⟨K, hK⟩ := Sys.exists_schur_gain hstab
  have hWpsd : (Sys.Qs + Kᵀ * Sys.Ru * K).PosSemidef := by
    have h1 := Sys.hRu.posSemidef.mul_mul_conjTranspose_same Kᵀ
    rw [show (Kᵀ)ᴴ = K from by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]] at h1
    exact Sys.hQs.add h1
  refine ⟨K, hK, lyapSumW (Sys.A + Sys.B * K) (Sys.Qs + Kᵀ * Sys.Ru * K),
    lyapSumW_posSemidef hK hWpsd, lyapSumW_sub_conj hK _,
    fun S' hS' => lyapunov_solution_unique hK hS' (lyapSumW_sub_conj hK _),
    fun x₀ T => ⟨by linarith [cost_feedback_le_lyap Sys K hK x₀ T], ?_⟩⟩
  have h1 := quadForm_le_eigMax_dotProduct (lyapSumW_posSemidef hK hWpsd).1 x₀
  linarith

end EqCC

end LinearSystems
