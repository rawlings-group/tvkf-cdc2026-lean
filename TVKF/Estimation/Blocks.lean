import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic

/-!
# Block vectors on `Fin n₁ ⊕ Fin n₂`

The first/second block projections of a state vector in a two-block
coordinate system, and their algebra. Shared by the reduced-coordinate
`FIESystem` layer and the staircase layer of the general system; kept in
its own file so that the latter does not import the former.
-/

namespace Estimation

namespace FIESystem

variable {n₁ n₂ : ℕ}

/-! ### Block vectors -/

/-- First (stabilizable) block of a state vector. -/
def blk₁ (e : Fin n₁ ⊕ Fin n₂ → ℝ) : Fin n₁ → ℝ := e ∘ Sum.inl

/-- Second (antistable) block of a state vector. -/
def blk₂ (e : Fin n₁ ⊕ Fin n₂ → ℝ) : Fin n₂ → ℝ := e ∘ Sum.inr

@[simp] lemma blk₁_apply (e : Fin n₁ ⊕ Fin n₂ → ℝ) (i : Fin n₁) :
    blk₁ e i = e (Sum.inl i) := rfl

@[simp] lemma blk₂_apply (e : Fin n₁ ⊕ Fin n₂ → ℝ) (i : Fin n₂) :
    blk₂ e i = e (Sum.inr i) := rfl

@[simp] lemma blk₁_zero : blk₁ (0 : Fin n₁ ⊕ Fin n₂ → ℝ) = 0 := rfl

@[simp] lemma blk₂_zero : blk₂ (0 : Fin n₁ ⊕ Fin n₂ → ℝ) = 0 := rfl

@[simp] lemma blk₁_add (e f : Fin n₁ ⊕ Fin n₂ → ℝ) :
    blk₁ (e + f) = blk₁ e + blk₁ f := rfl

@[simp] lemma blk₂_add (e f : Fin n₁ ⊕ Fin n₂ → ℝ) :
    blk₂ (e + f) = blk₂ e + blk₂ f := rfl

@[simp] lemma blk₁_sub (e f : Fin n₁ ⊕ Fin n₂ → ℝ) :
    blk₁ (e - f) = blk₁ e - blk₁ f := rfl

@[simp] lemma blk₂_sub (e f : Fin n₁ ⊕ Fin n₂ → ℝ) :
    blk₂ (e - f) = blk₂ e - blk₂ f := rfl

@[simp] lemma blk₁_neg (e : Fin n₁ ⊕ Fin n₂ → ℝ) :
    blk₁ (-e) = -blk₁ e := rfl

@[simp] lemma blk₂_neg (e : Fin n₁ ⊕ Fin n₂ → ℝ) :
    blk₂ (-e) = -blk₂ e := rfl

@[simp] lemma blk₁_smul (c : ℝ) (e : Fin n₁ ⊕ Fin n₂ → ℝ) :
    blk₁ (c • e) = c • blk₁ e := rfl

@[simp] lemma blk₂_smul (c : ℝ) (e : Fin n₁ ⊕ Fin n₂ → ℝ) :
    blk₂ (c • e) = c • blk₂ e := rfl

@[simp] lemma blk₁_sumElim (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) :
    blk₁ (Sum.elim x y) = x := rfl

@[simp] lemma blk₂_sumElim (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) :
    blk₂ (Sum.elim x y) = y := rfl

lemma sumElim_blk (e : Fin n₁ ⊕ Fin n₂ → ℝ) :
    Sum.elim (blk₁ e) (blk₂ e) = e := by
  funext i
  cases i <;> rfl

end FIESystem

end Estimation
