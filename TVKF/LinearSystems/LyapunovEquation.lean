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

/-- Conjugation norm bound: submultiplicativity applied twice to the
triple product `(Fᵏ)ᵀ M Fᵏ` gives the exponential decay envelope. -/
private lemma norm_conj_pow_le
    {c c' ρ ρ' : ℝ} (hc' : 0 < c') (hρ0' : 0 ≤ ρ')
    (hpow : ∀ k, ‖F ^ k‖ ≤ c * ρ ^ k)
    (hpow' : ∀ k, ‖Fᵀ ^ k‖ ≤ c' * ρ' ^ k)
    (M : Matrix ι ι ℝ) (k : ℕ) :
    ‖(F ^ k)ᵀ * M * F ^ k‖ ≤ c' * c * ‖M‖ * (ρ' * ρ) ^ k := by
  have hpow_trans_norm : ‖(F ^ k)ᵀ‖ ≤ c' * ρ' ^ k := by
    rw [Matrix.transpose_pow]; exact hpow' k
  have hM_nonneg : (0:ℝ) ≤ ‖M‖ := norm_nonneg _
  have hpow_nonneg : (0:ℝ) ≤ ‖F ^ k‖ := norm_nonneg _
  calc ‖(F ^ k)ᵀ * M * F ^ k‖
      ≤ ‖(F ^ k)ᵀ * M‖ * ‖F ^ k‖ := Matrix.linfty_opNorm_mul _ _
    _ ≤ ‖(F ^ k)ᵀ‖ * ‖M‖ * ‖F ^ k‖ := by
        have := Matrix.linfty_opNorm_mul (F ^ k)ᵀ M
        nlinarith
    _ ≤ (c' * ρ' ^ k) * ‖M‖ * (c * ρ ^ k) := by
        have hleft_bound : ‖(F ^ k)ᵀ‖ * ‖M‖ ≤ (c' * ρ' ^ k) * ‖M‖ :=
          mul_le_mul_of_nonneg_right hpow_trans_norm hM_nonneg
        have hmid_bound : ‖(F ^ k)ᵀ‖ * ‖M‖ * ‖F ^ k‖
            ≤ (c' * ρ' ^ k) * ‖M‖ * ‖F ^ k‖ :=
          mul_le_mul_of_nonneg_right hleft_bound hpow_nonneg
        have hright_bound : (c' * ρ' ^ k) * ‖M‖ * ‖F ^ k‖
            ≤ (c' * ρ' ^ k) * ‖M‖ * (c * ρ ^ k) := by
          refine mul_le_mul_of_nonneg_left (hpow k) ?_
          positivity
        linarith
    _ = c' * c * ‖M‖ * (ρ' * ρ) ^ k := by rw [mul_pow]; ring

lemma summable_lyapTermW (hF : IsSchurStable F) (W : Matrix ι ι ℝ) :
    Summable (fun k : ℕ => (F ^ k)ᵀ * W * F ^ k) := by
  -- stage: exponential decay bounds ‖F^k‖ ≤ c ρ^k and ‖(F^k)ᵀ‖ ≤ c' ρ'^k
  obtain ⟨c, ρ, hc, hρ0, hρ1, hpow⟩ := hF.exists_pow_norm_le
  obtain ⟨c', ρ', hc', hρ0', hρ1', hpow'⟩ :=
    hF.transpose.exists_pow_norm_le
  refine Summable.of_norm_bounded
    (g := fun k => (c' * c * ‖W‖) * (ρ' * ρ) ^ k) ?_ ?_
  · -- stage: the geometric envelope has ratio ρ'ρ < 1 and is summable
    have hρprod_nonneg : (0:ℝ) ≤ ρ' * ρ := by positivity
    have hρprod_lt_one : ρ' * ρ < 1 := by nlinarith
    exact (summable_geometric_of_lt_one hρprod_nonneg hρprod_lt_one).mul_left _
  · -- stage: each summand is bounded by that envelope (submultiplicativity)
    intro k
    exact norm_conj_pow_le hc' hρ0'.le hpow hpow' W k

/-- The quadratic form of the weighted sum is the weighted orbit
energy. -/
lemma quadForm_lyapSumW (hF : IsSchurStable F) (W : Matrix ι ι ℝ)
    (x : ι → ℝ) :
    quadForm (lyapSumW F W) x = ∑' k, quadForm W (F ^ k *ᵥ x) := by
  -- stage: multiplication by x on the right is a continuous linear map,
  -- so it commutes past the tsum
  have hmulVec_lin : IsLinearMap ℝ (fun M : Matrix ι ι ℝ => M *ᵥ x) :=
    ⟨fun M N => Matrix.add_mulVec M N x,
      fun c M => Matrix.smul_mulVec c M x⟩
  have htsum_mulVec : (∑' k : ℕ, (F ^ k)ᵀ * W * F ^ k) *ᵥ x
      = ∑' k : ℕ, ((F ^ k)ᵀ * W * F ^ k) *ᵥ x := by
    have hcommute := (LinearMap.toContinuousLinearMap
      (hmulVec_lin.mk' _)).map_tsum (summable_lyapTermW hF W)
    simpa only [LinearMap.coe_toContinuousLinearMap',
      IsLinearMap.mk'_apply] using hcommute
  have hsum_mulVec : Summable (fun k => ((F ^ k)ᵀ * W * F ^ k) *ᵥ x) := by
    have hlift := (LinearMap.toContinuousLinearMap
      (hmulVec_lin.mk' _)).summable (summable_lyapTermW hF W)
    simpa only [LinearMap.coe_toContinuousLinearMap',
      IsLinearMap.mk'_apply] using hlift
  -- stage: dot product with x on the left is also continuous linear
  have hdotProduct_lin : IsLinearMap ℝ (fun v : ι → ℝ => x ⬝ᵥ v) :=
    ⟨fun a b => dotProduct_add x a b, fun c v => by
      rw [dotProduct_smul, smul_eq_mul]⟩
  have htsum_dotProduct : x ⬝ᵥ (∑' k : ℕ, ((F ^ k)ᵀ * W * F ^ k) *ᵥ x)
      = ∑' k : ℕ, x ⬝ᵥ (((F ^ k)ᵀ * W * F ^ k) *ᵥ x) := by
    have hcommute := (LinearMap.toContinuousLinearMap
      (hdotProduct_lin.mk' _)).map_tsum hsum_mulVec
    simpa only [LinearMap.coe_toContinuousLinearMap',
      IsLinearMap.mk'_apply] using hcommute
  -- stage: identify each summand with the orbit quadratic form
  unfold lyapSumW quadForm
  rw [htsum_mulVec, htsum_dotProduct]
  refine tsum_congr fun k => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec_eq, Matrix.transpose_transpose]

/-- **The discrete Lyapunov equation**: the weighted sum solves
`S − Fᵀ S F = W` — the witness of the paper's `eq:cc`. -/
theorem lyapSumW_sub_conj (hF : IsSchurStable F) (W : Matrix ι ι ℝ) :
    lyapSumW F W - Fᵀ * lyapSumW F W * F = W := by
  -- stage: conjugation M ↦ FᵀMF is continuous linear, hence commutes with tsum
  have hconj_lin : IsLinearMap ℝ (fun M : Matrix ι ι ℝ => Fᵀ * M * F) :=
    ⟨fun M N => by rw [Matrix.mul_add, Matrix.add_mul],
      fun c M => by rw [Matrix.mul_smul, Matrix.smul_mul]⟩
  have htsum_conj : Fᵀ * (∑' k : ℕ, (F ^ k)ᵀ * W * F ^ k) * F
      = ∑' k : ℕ, Fᵀ * ((F ^ k)ᵀ * W * F ^ k) * F := by
    have hcommute := (LinearMap.toContinuousLinearMap
      (hconj_lin.mk' _)).map_tsum (summable_lyapTermW hF W)
    simpa only [LinearMap.coe_toContinuousLinearMap',
      IsLinearMap.mk'_apply] using hcommute
  -- stage: conjugating the k-th summand shifts it to index k+1
  have hshift_index : ∀ k : ℕ, Fᵀ * ((F ^ k)ᵀ * W * F ^ k) * F
      = (F ^ (k + 1))ᵀ * W * F ^ (k + 1) := by
    intro k
    rw [pow_succ, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  -- stage: split the tsum at k = 0 (which contributes W) and reindex the tail
  have htsum_split := (summable_lyapTermW hF W).tsum_eq_zero_add
  have hterm_zero : (F ^ 0)ᵀ * W * F ^ 0 = W := by
    rw [pow_zero, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  unfold lyapSumW
  rw [htsum_conj]
  have htail_reindex : (∑' k : ℕ, Fᵀ * ((F ^ k)ᵀ * W * F ^ k) * F)
      = ∑' k : ℕ, (F ^ (k + 1))ᵀ * W * F ^ (k + 1) :=
    tsum_congr hshift_index
  rw [htail_reindex, htsum_split, hterm_zero]
  abel

/-- Uniqueness of the Lyapunov solution for Schur `F`. -/
theorem lyapunov_solution_unique (hF : IsSchurStable F)
    {S₁ S₂ : Matrix ι ι ℝ} (h₁ : S₁ - Fᵀ * S₁ * F = W)
    (h₂ : S₂ - Fᵀ * S₂ * F = W) : S₁ = S₂ := by
  -- stage: the difference D := S₁ − S₂ satisfies the homogeneous
  -- Lyapunov identity D = FᵀDF
  set D := S₁ - S₂ with hD
  have hDrec : D = Fᵀ * D * F := by
    have hlyap_eq : S₁ - Fᵀ * S₁ * F = S₂ - Fᵀ * S₂ * F := by rw [h₁, h₂]
    have hdiff_eq : S₁ - S₂ = Fᵀ * S₁ * F - Fᵀ * S₂ * F := by
      rw [sub_eq_sub_iff_sub_eq_sub] at hlyap_eq
      exact hlyap_eq
    rw [hD]
    calc S₁ - S₂ = Fᵀ * S₁ * F - Fᵀ * S₂ * F := hdiff_eq
      _ = Fᵀ * (S₁ - S₂) * F := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
  -- stage: iterating the homogeneous identity gives D = (F^k)ᵀ D F^k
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
  -- stage: bound ‖D‖ by the decaying envelope from Schur stability
  obtain ⟨c, ρ, hc, hρ0, hρ1, hpow⟩ := hF.exists_pow_norm_le
  obtain ⟨c', ρ', hc', hρ0', hρ1', hpow'⟩ :=
    hF.transpose.exists_pow_norm_le
  have hbound : ∀ k : ℕ, ‖D‖ ≤ c' * c * ‖D‖ * (ρ' * ρ) ^ k := by
    intro k
    calc ‖D‖ = ‖(F ^ k)ᵀ * D * F ^ k‖ := by rw [← hiter k]
      _ ≤ c' * c * ‖D‖ * (ρ' * ρ) ^ k :=
          norm_conj_pow_le hc' hρ0'.le hpow hpow' D k
  -- stage: the envelope tends to 0, forcing ‖D‖ = 0 hence D = 0
  have hlim : Filter.Tendsto (fun k : ℕ => c' * c * ‖D‖ * (ρ' * ρ) ^ k)
      Filter.atTop (nhds 0) := by
    have hρprod_nonneg : (0:ℝ) ≤ ρ' * ρ := by positivity
    have hρprod_lt_one : ρ' * ρ < 1 := by nlinarith
    have htendsto_pow :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρprod_nonneg hρprod_lt_one
    have htendsto_scaled := htendsto_pow.const_mul (c' * c * ‖D‖)
    simpa using htendsto_scaled
  have hD_norm_zero : ‖D‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖D‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    obtain ⟨k, hk⟩ := (hlim.eventually_lt_const hpos).exists
    exact absurd (hbound k) (not_le.mpr hk)
  have hD_zero : D = 0 := norm_eq_zero.mp hD_norm_zero
  exact sub_eq_zero.mp (hD ▸ hD_zero)

/-- The weighted sum is symmetric for symmetric weights. -/
lemma lyapSumW_isHermitian (hF : IsSchurStable F)
    (hW : W.IsHermitian) : (lyapSumW F W).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  -- stage: transpose is continuous linear and commutes with tsum
  have htranspose_lin : IsLinearMap ℝ (fun M : Matrix ι ι ℝ => Mᵀ) :=
    ⟨fun M N => Matrix.transpose_add M N, fun c M => rfl⟩
  have htsum_transpose : (∑' k : ℕ, (F ^ k)ᵀ * W * F ^ k)ᵀ
      = ∑' k : ℕ, ((F ^ k)ᵀ * W * F ^ k)ᵀ := by
    have hcommute := (LinearMap.toContinuousLinearMap
      (htranspose_lin.mk' _)).map_tsum (summable_lyapTermW hF W)
    simpa only [LinearMap.coe_toContinuousLinearMap',
      IsLinearMap.mk'_apply] using hcommute
  unfold lyapSumW
  rw [htsum_transpose]
  -- stage: each summand is self-transpose because W is symmetric
  refine tsum_congr fun k => ?_
  rw [Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  have hW_symm : Wᵀ = W := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hW
  rw [hW_symm, Matrix.mul_assoc]

/-- The weighted sum is psd for psd weights. -/
lemma lyapSumW_posSemidef (hF : IsSchurStable F)
    (hW : W.PosSemidef) : (lyapSumW F W).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (lyapSumW_isHermitian hF hW.1) fun x => ?_
  rw [show star x = x from star_trivial x]
  -- the quadratic form equals the sum of nonneg orbit energies
  have horbit_expansion : x ⬝ᵥ (lyapSumW F W) *ᵥ x = quadForm (lyapSumW F W) x := rfl
  rw [horbit_expansion, quadForm_lyapSumW hF W x]
  exact tsum_nonneg fun k => hW.quadForm_nonneg _



/-! ### `eq:cc`: the stabilizing feedback's cost is the Lyapunov
quadratic (the paper's route, not the geometric-series bound) -/

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The Lyapunov weight `Qs + KᵀRuK` for a feedback `K` is psd:
`Qs` is psd and `KᵀRuK` is a conjugation of the psd `Ru`. -/
private lemma stageWeight_posSemidef (Sys : LQSystem ι κ) (K : Matrix κ ι ℝ) :
    (Sys.Qs + Kᵀ * Sys.Ru * K).PosSemidef := by
  refine Sys.hQs.add ?_
  have hRu_conj := Sys.hRu.posSemidef.mul_mul_conjTranspose_same Kᵀ
  rwa [show (Kᵀ)ᴴ = K from by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]]
    at hRu_conj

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
  set F := Sys.A + Sys.B * K
  set W := Sys.Qs + Kᵀ * Sys.Ru * K with hW
  -- stage: each stage cost `‖x‖²_Qs + ‖Kx‖²_Ru` is the W-energy of the state
  have hstage_cost : ∀ k,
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
  have hcost_as_orbit_sum : Sys.cost x₀ (fun j => K *ᵥ (F ^ j *ᵥ x₀)) T
      = ∑ k ∈ Finset.range T, quadForm W (F ^ k *ᵥ x₀) := by
    unfold LQSystem.cost
    exact Finset.sum_congr rfl fun k _ => hstage_cost k
  have hW_psd : W.PosSemidef := stageWeight_posSemidef Sys K
  rw [hcost_as_orbit_sum, quadForm_lyapSumW hSchur W x₀]
  -- stage: the finite prefix is bounded by the full nonneg series
  refine (Summable.sum_le_tsum (Finset.range T) (fun k _ => ?_) ?_)
  · exact hW_psd.quadForm_nonneg _
  · -- summability transferred from `summable_lyapTermW` via the CLM x₀ · (·) x₀
    have hsum_matrix := summable_lyapTermW hSchur W
    have hquad_lin : IsLinearMap ℝ (fun M : Matrix ι ι ℝ => x₀ ⬝ᵥ (M *ᵥ x₀)) :=
      ⟨fun M N => by rw [Matrix.add_mulVec, dotProduct_add],
        fun c M => by rw [Matrix.smul_mulVec, dotProduct_smul,
          smul_eq_mul]⟩
    have hsum_lifted :=
      (LinearMap.toContinuousLinearMap (hquad_lin.mk' _)).summable hsum_matrix
    simp only [LinearMap.coe_toContinuousLinearMap',
      IsLinearMap.mk'_apply] at hsum_lifted
    refine hsum_lifted.congr fun k => ?_
    show x₀ ⬝ᵥ (((F ^ k)ᵀ * W * F ^ k) *ᵥ x₀) = quadForm W (F ^ k *ᵥ x₀)
    rw [quadForm, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec_eq, Matrix.transpose_transpose]

/-! ### `eq:cc` as the paper states it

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
  (statement := /-- For $x^+ = Ax + Bu$ with $(A, B)$ stabilizable there exists a stabilizing
    feedback law $u = Kx$, i.e. $A + BK$ is Schur. -/)]
theorem LQSystem.exists_schur_gain (Sys : LQSystem (Fin d) (Fin k))
    (hstab : IsStabilizable (complexify Sys.A) (complexify Sys.B)) :
    ∃ K : Matrix (Fin k) (Fin d) ℝ, IsSchurStable (Sys.A + Sys.B * K) := by
  -- stage: (A,B) stabilizable ⇔ (Aᵀ,Bᵀ) detectable (duality)
  have hdet : IsDetectable (complexify Sys.Aᵀ) (complexify Sys.Bᵀ) := by
    rw [complexify_transpose, complexify_transpose]
    exact hstab
  -- stage: detectability yields an observer gain L with Aᵀ − LBᵀ Schur
  obtain ⟨L, hL⟩ := detect_inj Sys.Aᵀ Sys.Bᵀ hdet
  refine ⟨-Lᵀ, ?_⟩
  -- stage: the feedback K = −Lᵀ turns Aᵀ − LBᵀ into (A + BK)ᵀ, still Schur
  have htranspose_closed : (Sys.Aᵀ - L * Sys.Bᵀ)ᵀ = Sys.A + Sys.B * -Lᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_transpose, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_neg, sub_eq_add_neg]
  have hSchur_transposed := hL.transpose
  rwa [htranspose_closed] at hSchur_transposed

/-- **`eq:cc`**: for `(A, B)` stabilizable there is a stabilizing
feedback `u = Kx` whose infinite-horizon cost (every horizon-`T` partial
cost, with the paper's `ℓ_R = ½(‖x‖²_Q̃ + ‖u‖²_R̃)`) is at most
`½x₀'Sx₀ ≤ c_c‖x₀‖²` with `c_c = ½λ̄(S)`, where `S ⪰ 0` is the unique
solution of the Lyapunov equation `S − (A+BK)'S(A+BK) = Q̃ + K'R̃K`. -/
@[blueprint "eq:cc"
  (title := "Stabilizing feedback with bounded infinite-horizon cost")
  (latexEnv := "fact")
  (statement := /-- For $x^+ = Ax + Bu$ with $(A, B)$ stabilizable and stage cost
    $\tfrac12(\norm{x}^2_{\tilde Q} + \norm{u}^2_{\tilde R})$, $\tilde Q \geq 0$, $\tilde R > 0$,
    the stabilizing feedback of \cref{eq:cc:gain} has bounded infinite-horizon cost $V = \tfrac12
    x_0'Sx_0 \leq c_c \norm{x_0}^2$ for all $x_0$, with $c_c = \tfrac12\olambda(S)$, where $S \geq
    0$ is the unique solution of the Lyapunov equation $S - (A+BK)'S(A+BK) = \tilde Q + K'\tilde R
    K$. -/)]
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
  -- stage: obtain a stabilizing feedback K (eq:cc:gain)
  obtain ⟨K, hK⟩ := Sys.exists_schur_gain hstab
  have hW_psd : (Sys.Qs + Kᵀ * Sys.Ru * K).PosSemidef := stageWeight_posSemidef Sys K
  -- stage: the Lyapunov sum S is psd, solves Lyapunov, is unique, and bounds the cost
  refine ⟨K, hK, lyapSumW (Sys.A + Sys.B * K) (Sys.Qs + Kᵀ * Sys.Ru * K),
    lyapSumW_posSemidef hK hW_psd, lyapSumW_sub_conj hK _,
    fun S' hS' => lyapunov_solution_unique hK hS' (lyapSumW_sub_conj hK _),
    fun x₀ T => ⟨by linarith [cost_feedback_le_lyap Sys K hK x₀ T], ?_⟩⟩
  -- stage: x₀'S x₀ ≤ λ̄(S)·‖x₀‖² by the eigenvalue bound on psd matrices
  have hquad_bound :=
    quadForm_le_eigMax_dotProduct (lyapSumW_posSemidef hK hW_psd).1 x₀
  linarith

end EqCC

end LinearSystems
