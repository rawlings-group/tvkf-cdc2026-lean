import LeanForControl.LinearSystems.LQ.FeedbackCost
import LeanForControl.LinearSystems.Stabilization
import LeanForControl.Matrix.EigenBounds

/-!
# CDC paper: the stabilizing feedback with bounded infinite-horizon cost

The fact `eq:cc` of Rawlings–Quah–Müller (2026a), stated as the paper states
it (with the paper's `½` and constant `c_c = ½λ̄(S)`), from the library's
stabilizing feedback and Lyapunov theory.
-/

namespace LinearSystems

open Matrix

/-! ### `eq:cc` as the paper states it

The paper's fact: for `x⁺ = Ax + Bu` with `(A, B)` stabilizable there is
a stabilizing feedback `u = Kx` (`A + BK` Schur) whose infinite-horizon
cost is `½x₀'Sx₀ ≤ c_c‖x₀‖²`, `c_c = ½λ̄(S)`, where `S ≥ 0` is the unique
solution of the Lyapunov equation `S − (A+BK)'S(A+BK) = Q̃ + K'R̃K`. The
paper's stage cost is `ℓ_R = ½(‖x‖²_Q̃ + ‖u‖²_R̃)`; the library's `cost`
is the stage sum without the `½`, so the paper's `V_{R,∞}` is
`½·cost`. The Euclidean norm is written `x₀ ⬝ᵥ x₀`. -/

variable {d k : ℕ}

/-- **`eq:cc`**: for `(A, B)` stabilizable there is a stabilizing
feedback `u = Kx` whose infinite-horizon cost, with the paper's
`ℓ_R = ½(‖x‖²_Q̃ + ‖u‖²_R̃)`, is `V_{R,∞} = ½x₀'Sx₀ ≤ c_c‖x₀‖²` (every
horizon-`T` partial cost is at most `½x₀'Sx₀`) with `c_c = ½λ̄(S)`,
where `S ≥ 0` is the unique solution of the Lyapunov equation
`S − (A+BK)'S(A+BK) = Q̃ + K'R̃K`. -/
theorem LQSystem.eq_cc (Sys : LQSystem (Fin d) (Fin k))
    (hstab : IsStabilizable (complexify Sys.A) (complexify Sys.B)) :
    ∃ K : Matrix (Fin k) (Fin d) ℝ, IsSchurStable (Sys.A + Sys.B * K) ∧
      ∃ (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef),
        S - (Sys.A + Sys.B * K)ᵀ * S * (Sys.A + Sys.B * K)
          = Sys.Qs + Kᵀ * Sys.Ru * K ∧
        (∀ S' : Matrix (Fin d) (Fin d) ℝ,
          S' - (Sys.A + Sys.B * K)ᵀ * S' * (Sys.A + Sys.B * K)
            = Sys.Qs + Kᵀ * Sys.Ru * K → S' = S) ∧
        (∀ x₀ : Fin d → ℝ,
          ∑' j : ℕ, (1 / 2) * (quadForm Sys.Qs ((Sys.A + Sys.B * K) ^ j *ᵥ x₀)
              + quadForm Sys.Ru (K *ᵥ ((Sys.A + Sys.B * K) ^ j *ᵥ x₀)))
            = (1 / 2) * quadForm S x₀) ∧
        ∀ (x₀ : Fin d → ℝ) (T : ℕ),
          (1 / 2) * Sys.cost x₀ (fun j => K *ᵥ ((Sys.A + Sys.B * K) ^ j *ᵥ x₀)) T
              ≤ (1 / 2) * quadForm S x₀ ∧
            (1 / 2) * quadForm S x₀ ≤ ((1 / 2) * eigMax hS.1) * (x₀ ⬝ᵥ x₀) := by
  -- stage: obtain a stabilizing feedback K (eq:cc:gain)
  obtain ⟨K, hK⟩ := exists_isSchurStable_add_mul Sys.A Sys.B hstab
  have hW_psd : (Sys.Qs + Kᵀ * Sys.Ru * K).PosSemidef :=
    LQSystem.posSemidef_Qs_add_transpose_mul_Ru_mul Sys K
  -- stage: the infinite-horizon cost is the W-energy series, which sums to x₀'Sx₀
  have hinf : ∀ x₀ : Fin d → ℝ,
      ∑' j : ℕ, (1 / 2) * (quadForm Sys.Qs ((Sys.A + Sys.B * K) ^ j *ᵥ x₀)
          + quadForm Sys.Ru (K *ᵥ ((Sys.A + Sys.B * K) ^ j *ᵥ x₀)))
        = (1 / 2) * quadForm (lyapunovSum (Sys.A + Sys.B * K) (Sys.Qs + Kᵀ * Sys.Ru * K)) x₀ := by
    intro x₀
    rw [tsum_mul_left, quadForm_lyapunovSum hK]
    congr 1
    refine tsum_congr fun j => ?_
    rw [quadForm_add_left]
    congr 1
    exact quadForm_mulVec _ _ _
  -- stage: the Lyapunov sum S is psd, solves Lyapunov, is unique, and bounds the cost
  refine ⟨K, hK, lyapunovSum (Sys.A + Sys.B * K) (Sys.Qs + Kᵀ * Sys.Ru * K),
    posSemidef_lyapunovSum hK hW_psd, lyapunovSum_sub_transpose_mul_mul hK _,
    fun S' hS' => hK.lyapunov_unique hS' (lyapunovSum_sub_transpose_mul_mul hK _), hinf,
    fun x₀ T => ⟨by linarith [LQSystem.cost_feedback_le_quadForm_lyapunovSum Sys K hK x₀ T], ?_⟩⟩
  -- stage: x₀'S x₀ ≤ λ̄(S)·‖x₀‖² by the eigenvalue bound on psd matrices
  have hquad_bound :=
    quadForm_le_eigMax_dotProduct (posSemidef_lyapunovSum hK hW_psd).1 x₀
  linarith

end LinearSystems
