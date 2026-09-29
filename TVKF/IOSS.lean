/-
Copyright (c) 2026 James B. Rawlings. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James B. Rawlings
-/
import LeanForControl.LinearSystems.Stability.IOSS

/-!
# The IOSS-Lyapunov function with the paper's `½`

The paper writes the IOSS-Lyapunov function as `V_io(x̃) = ½x̃'Px̃`. This
file states the library's `IsDetectable.exists_ioss_lyapunov_dotProduct` in
that form: the `½` is absorbed by doubling the matrix.
-/

namespace LinearSystems

open Matrix

variable {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ]

/-- **The quadratic IOSS-Lyapunov function, Euclidean form**, with
`V_io(x̃) = ½x̃'Px̃` and `‖·‖₂² = ⬝ᵥ`: detectability yields `P > 0` and
constants `a₁, a₂, a₃, c₁, c₂ > 0` with `a₁‖x‖² ≤ V_io(x) ≤ a₂‖x‖²` and
`V_io(Ax+Gw) − V_io(x) ≤ −a₃‖x‖² + c₁‖w‖² + c₂‖Cx‖²`. -/
theorem exists_ioss_lyapunov_euclid (A : Matrix ι ι ℝ) (C : Matrix κ ι ℝ)
    (G : Matrix ι σ ℝ)
    (hdet : IsDetectable (complexify A) (complexify C)) :
    ∃ (P : Matrix ι ι ℝ) (a₁ a₂ a₃ c₁ c₂ : ℝ),
      P.PosDef ∧ 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      (∀ x, a₁ * (x ⬝ᵥ x) ≤ (1 / 2) * quadForm P x
        ∧ (1 / 2) * quadForm P x ≤ a₂ * (x ⬝ᵥ x)) ∧
      (∀ x w, (1 / 2) * quadForm P (A *ᵥ x + G *ᵥ w) - (1 / 2) * quadForm P x
        ≤ -a₃ * (x ⬝ᵥ x) + c₁ * (w ⬝ᵥ w)
          + c₂ * ((C *ᵥ x) ⬝ᵥ (C *ᵥ x))) := by
  obtain ⟨P, a₁, a₂, a₃, c₁, c₂, hP, ha₁, ha₂, ha₃, hc₁, hc₂, hb, hd⟩ :=
    IsDetectable.exists_ioss_lyapunov_dotProduct A C G hdet
  -- `½·x'(2P)x = x'Px`
  have h2P : ∀ x, (1 / 2) * quadForm ((2:ℝ) • P) x = quadForm P x := by
    intro x
    rw [quadForm_smul_left]
    ring
  refine ⟨(2:ℝ) • P, a₁, a₂, a₃, c₁, c₂, hP.smul (by norm_num), ha₁, ha₂, ha₃, hc₁, hc₂,
    fun x => ?_, fun x w => ?_⟩
  · rw [h2P]
    exact hb x
  · rw [h2P, h2P]
    exact hd x w

end LinearSystems
