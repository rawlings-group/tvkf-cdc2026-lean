import TVKF.Estimation.Staircase
import TVKF.LinearSystems.StagedFacts
/-!
# The paper's canonical form, used directly (sprint 3, S3.3)

The paper works in the *orthogonal* stabilizability canonical form
`eq:contrb` and reads two things off it: the stabilizable-block LQ
problem `(A₁, G₁, C₁)` behind `lem:unibounded`'s step (e), and the
autonomous antistable block `x₂(k+1) = A₂ x₂(k)` behind the C2-necessity
argument. Until this file those were reached through the reduction of
`Estimation/Reduction.lean`, which composes the staircase transform with
a prior-decoupling congruence `T₂ = [I −Σ₁₂Σ₂₂⁻¹; 0 I]` the paper never
forms (and which is not orthogonal). Here they are read off the
orthonormal staircase basis `W` itself:

* `W Wᵀ = I` and Parseval (`stairW_mul_transpose`, `stairW_mulVec_dot_self`);
* the block equations of `stairA`, `stairG`, `stairC`;
* the antistable block is autonomous along every error trajectory
  (`stairW_traj_inr`);
* for an initial error in the stabilizable subspace the trajectory
  stays there and its cost is the block LQ cost (`stairW_traj_of_mem`,
  `cost_of_mem`);
* a stabilizing gain for `(A₁, G₁)` from the cited `detect_inj`.

Nothing here uses `Reduction`, `FIE`'s reduced system, `Prelim` or
`Coercive`; only the block helpers `blk₁`/`blk₂` of `FIE.lean`.
-/

namespace Estimation

namespace GeneralSystem

open Matrix LinearSystems Filter

open scoped Matrix.Norms.Operator

variable {n m p : ℕ} (S : GeneralSystem n m p)

/-! ### Orthonormality of the intertwiner -/

/-- `W Wᵀ = I`: the rows of `W` are the orthonormal staircase vectors. -/
lemma stairW_mul_transpose : S.stairW * S.stairWᵀ = 1 := by
  ext i j
  have h := S.stairVec_dot i j
  rw [← S.staircaseBasis_apply i, ← S.staircaseBasis_apply j,
    ← S.stairW_row_eq_basis i, ← S.stairW_row_eq_basis j] at h
  rw [Matrix.mul_apply, Matrix.one_apply]
  simpa [dotProduct, Matrix.transpose_apply] using h

/-- Parseval, matrix form: `|Wx|₂² = |x|₂²`. -/
lemma stairW_mulVec_dot_self (x : Fin n → ℝ) :
    (S.stairW *ᵥ x) ⬝ᵥ (S.stairW *ᵥ x) = x ⬝ᵥ x := by
  rw [S.parseval x]
  simp only [dotProduct, S.stairW_mulVec, staircaseBasis_repr_eq_dot, sq]

lemma blk₂_dot_le (a : Fin S.rk1 ⊕ Fin S.rk2 → ℝ) :
    FIESystem.blk₂ a ⬝ᵥ FIESystem.blk₂ a ≤ a ⬝ᵥ a := by
  simp only [dotProduct, Fintype.sum_sum_type, FIESystem.blk₂, Function.comp]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => mul_self_nonneg _)

/-! ### The block equations of the canonical form -/

/-- The staircase dynamics in explicit block form (the `(2,1)` block is
zero). -/
lemma stairA_blocks_eq :
    S.stairA = Matrix.fromBlocks S.stairA.toBlocks₁₁
      S.stairA.toBlocks₁₂ 0 S.stairA.toBlocks₂₂ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks S.stairA]
  rw [S.stairA_toBlocks₂₁]

/-- The staircase noise input in explicit block form (the antistable
block is unforced). -/
lemma stairG_blocks_eq :
    S.stairG = Matrix.fromRows S.stairG₁ 0 := by
  ext i j
  rcases i with i | i
  · rfl
  · rw [show S.stairG (Sum.inr i) j = 0 from S.stairG_inr_eq_zero i j]
    rfl

/-- The staircase output map split into column blocks. -/
noncomputable def stairC₁ : Matrix (Fin p) (Fin S.rk1) ℝ :=
  S.stairC.submatrix id Sum.inl

/-- Second column block of the staircase output map. -/
noncomputable def stairC₂ : Matrix (Fin p) (Fin S.rk2) ℝ :=
  S.stairC.submatrix id Sum.inr

lemma stairC_blocks_eq :
    S.stairC = Matrix.fromCols S.stairC₁ S.stairC₂ := by
  ext i j
  rcases j with j | j <;> rfl

/-- The paper's `A₂` is completely unstable (D1a(i), at the block). -/
theorem stairA₂_anti :
    ∀ μ ∈ spectrum ℂ (complexify S.stairA.toBlocks₂₂), 1 ≤ ‖μ‖ :=
  S.stairA₂_antistable

/-- The paper's `(A₁, G₁)` is stabilizable (D1a(ii), at the block). -/
theorem stairA₁_stabilizable :
    IsStabilizable (complexify S.stairA.toBlocks₁₁) (complexify S.stairG₁) :=
  S.stair_stabilizable

/-! ### Error dynamics in staircase coordinates -/

/-- One step of the error dynamics in staircase coordinates:
`W(Ax − Gu) = Ā(Wx) − Ḡu`. -/
lemma stairW_step (x : Fin n → ℝ) (u : Fin m → ℝ) :
    S.stairW *ᵥ (S.glq.A *ᵥ x + S.glq.B *ᵥ u)
      = S.stairA *ᵥ (S.stairW *ᵥ x) + (-S.stairG) *ᵥ u := by
  have h1 : S.stairW *ᵥ (S.A *ᵥ x) = S.stairA *ᵥ (S.stairW *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, S.stairA_conj]
  have h2 : S.stairW *ᵥ ((-S.G) *ᵥ u) = (-S.stairG) *ᵥ u := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_neg, ← S.stairG_eq]
  rw [glq_A_eq, glq_B_eq, Matrix.mulVec_add, h1, h2]

lemma stairW_traj_succ (e₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ) (k : ℕ) :
    S.stairW *ᵥ S.glq.traj e₀ ω (k + 1)
      = S.stairA *ᵥ (S.stairW *ᵥ S.glq.traj e₀ ω k) + (-S.stairG) *ᵥ ω k := by
  rw [LQSystem.traj_succ, S.stairW_step]

/-- The antistable rows of `Ā y` see only the antistable block of `y`. -/
lemma blk₂_stairA_mulVec (y : Fin S.rk1 ⊕ Fin S.rk2 → ℝ) :
    FIESystem.blk₂ (S.stairA *ᵥ y) = S.stairA.toBlocks₂₂ *ᵥ FIESystem.blk₂ y := by
  conv_lhs => rw [S.stairA_blocks_eq]
  rw [Matrix.fromBlocks_mulVec]
  funext i
  simp only [FIESystem.blk₂_apply, Sum.elim_inr, Pi.add_apply, Matrix.zero_mulVec,
    Pi.zero_apply, zero_add]
  rfl

/-- The antistable rows of `Ḡ u` vanish. -/
lemma blk₂_stairG_mulVec (u : Fin m → ℝ) :
    FIESystem.blk₂ (S.stairG *ᵥ u) = 0 := by
  conv_lhs => rw [S.stairG_blocks_eq]
  rw [Matrix.fromRows_mulVec]
  funext i
  simp [FIESystem.blk₂_apply]

/-- `Ā` on a first-block vector is the block dynamics. -/
lemma stairA_mulVec_sumElim (y : Fin S.rk1 → ℝ) :
    S.stairA *ᵥ Sum.elim y 0 = Sum.elim (S.stairA.toBlocks₁₁ *ᵥ y) 0 := by
  conv_lhs => rw [S.stairA_blocks_eq]
  rw [Matrix.fromBlocks_mulVec]
  funext i
  cases i with
  | inl i =>
    simp only [Sum.elim_inl, Pi.add_apply, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.mulVec_zero, Pi.zero_apply, add_zero]
  | inr i =>
    simp only [Sum.elim_inr, Pi.add_apply, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.mulVec_zero, Matrix.zero_mulVec, Pi.zero_apply, add_zero]

/-- `Ḡ u` lives in the first block. -/
lemma stairG_mulVec_eq (u : Fin m → ℝ) :
    S.stairG *ᵥ u = Sum.elim (S.stairG₁ *ᵥ u) 0 := by
  conv_lhs => rw [S.stairG_blocks_eq]
  rw [Matrix.fromRows_mulVec, Matrix.zero_mulVec]

lemma blk₂_neg (e : Fin S.rk1 ⊕ Fin S.rk2 → ℝ) :
    FIESystem.blk₂ (-e) = -FIESystem.blk₂ e := rfl

/-- **The antistable block is autonomous** (the paper's
`x̂₂(k+1|T) = A₂ x̂₂(k|T)`): `(W e(k))₂ = A₂ᵏ (W e₀)₂` along every
error trajectory, whatever the noise. -/
lemma stairW_traj_inr (e₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ) : ∀ k,
    FIESystem.blk₂ (S.stairW *ᵥ S.glq.traj e₀ ω k)
      = S.stairA.toBlocks₂₂ ^ k *ᵥ FIESystem.blk₂ (S.stairW *ᵥ e₀)
  | 0 => by
    rw [LQSystem.traj_zero, pow_zero, Matrix.one_mulVec]
  | k + 1 => by
    rw [S.stairW_traj_succ, FIESystem.blk₂_add, S.blk₂_stairA_mulVec,
      Matrix.neg_mulVec, blk₂_neg, S.blk₂_stairG_mulVec, neg_zero, add_zero,
      stairW_traj_inr e₀ ω k, Matrix.mulVec_mulVec, ← pow_succ']

/-! ### The stabilizable-block LQ problem (the paper's `(A₁, G₁, C₁)`) -/

/-- The tail LQ problem on the stabilizable block, read off the
staircase form: `e₁⁺ = A₁ e₁ − G₁ ω`, stage cost
`‖C₁e₁‖²_{R⁻¹} + ‖ω‖²_{Q⁻¹}` — the paper's remaining system in
`lem:unibounded`'s deferred proof. -/
noncomputable def stairLQ : LQSystem (Fin S.rk1) (Fin m) where
  A := S.stairA.toBlocks₁₁
  B := -S.stairG₁
  Qs := S.stairC₁ᵀ * S.Ri * S.stairC₁
  Ru := S.Qi
  hQs := by
    have h := S.hRi.posSemidef.mul_mul_conjTranspose_same S.stairC₁ᵀ
    rwa [show (S.stairC₁ᵀ)ᴴ = S.stairC₁ from by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]] at h
  hRu := S.hQi

lemma stairLQ_A : S.stairLQ.A = S.stairA.toBlocks₁₁ := rfl

lemma stairLQ_B : S.stairLQ.B = -S.stairG₁ := rfl

/-- **`e₂(j) = 0` for all `j`** (the paper's step (d)): for an initial
error in the stabilizable subspace the staircase coordinates of the
trajectory stay in the first block and follow the block LQ dynamics. -/
lemma stairW_traj_of_mem {e₀ : Fin n → ℝ} (he₀ : e₀ ∈ S.stabilizableSub)
    (ω : ℕ → Fin m → ℝ) : ∀ k,
    S.stairW *ᵥ S.glq.traj e₀ ω k
      = Sum.elim (S.stairLQ.traj (FIESystem.blk₁ (S.stairW *ᵥ e₀)) ω k) 0
  | 0 => by
    rw [LQSystem.traj_zero, LQSystem.traj_zero]
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact (S.mem_stabilizableSub_iff_inr e₀).mp he₀ i
  | k + 1 => by
    rw [S.stairW_traj_succ, stairW_traj_of_mem he₀ ω k, S.stairA_mulVec_sumElim,
      Matrix.neg_mulVec, S.stairG_mulVec_eq, LQSystem.traj_succ, stairLQ_A, stairLQ_B,
      Matrix.neg_mulVec]
    funext i
    cases i with
    | inl i => simp only [Pi.add_apply, Sum.elim_inl, Pi.neg_apply]
    | inr i => simp only [Pi.add_apply, Sum.elim_inr, Pi.neg_apply, Pi.zero_apply, neg_zero, add_zero]

/-- The state penalty of an error with vanishing antistable block is the
block penalty of its stabilizable coordinates. -/
lemma quadForm_glq_Qs_of_blk₂_zero (x : Fin n → ℝ)
    (hx : FIESystem.blk₂ (S.stairW *ᵥ x) = 0) :
    quadForm S.glq.Qs x = quadForm S.stairLQ.Qs (FIESystem.blk₁ (S.stairW *ᵥ x)) := by
  rw [S.quadForm_glq_Qs]
  have hC : S.C *ᵥ x = S.stairC *ᵥ (S.stairW *ᵥ x) := by
    rw [S.stairC_eq, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec x S.stairWinv S.stairW,
      S.stairWinv_mul_stairW, Matrix.one_mulVec]
  have hsplit : S.stairW *ᵥ x = Sum.elim (FIESystem.blk₁ (S.stairW *ᵥ x)) 0 := by
    rw [← hx]
    exact (FIESystem.sumElim_blk _).symm
  rw [hC]
  conv_lhs => rw [hsplit]
  rw [S.stairC_blocks_eq, Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, add_zero,
    quadForm_mulVec]
  rfl

/-- **The paper's step (e), cost side**: for an initial error in the
stabilizable subspace the general cost is the stabilizable-block LQ cost
of its first-block coordinates. -/
lemma cost_of_mem {e₀ : Fin n → ℝ} (he₀ : e₀ ∈ S.stabilizableSub)
    (ω : ℕ → Fin m → ℝ) (T : ℕ) :
    S.glq.cost e₀ ω T = S.stairLQ.cost (FIESystem.blk₁ (S.stairW *ᵥ e₀)) ω T := by
  unfold LQSystem.cost
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := S.stairW_traj_of_mem he₀ ω k
  have h2 : FIESystem.blk₂ (S.stairW *ᵥ S.glq.traj e₀ ω k) = 0 := by
    rw [h1]
    rfl
  rw [S.quadForm_glq_Qs_of_blk₂_zero _ h2, h1]
  rfl

end GeneralSystem

end Estimation
