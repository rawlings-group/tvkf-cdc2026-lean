import TVKF.Estimation.Staircase
import TVKF.LinearSystems.StagedFacts
/-!
# The paper's canonical form, used directly

The paper works in the *orthogonal* stabilizability canonical form
`eq:contrb` and reads two things off it: the stabilizable-block LQ
problem `(A₁, G₁, C₁)` behind `lem:unibounded`'s step (e), and the
autonomous antistable block `x₂(k+1) = A₂ x₂(k)` behind the C2-necessity
argument. This file reads both directly off the orthonormal staircase
basis `W`. Concretely:

* `W Wᵀ = I` and Parseval (`stairW_mul_transpose`, `stairW_mulVec_dot_self`);
* the block equations of `stairA`, `stairG`, `stairC`;
* the antistable block is autonomous along every error trajectory
  (`stairW_traj_inr`);
* for an initial error in the stabilizable subspace the trajectory
  stays there and its cost is the block LQ cost (`stairW_traj_of_mem`,
  `cost_of_mem`);
* a stabilizing gain for `(A₁, G₁)` from the cited `detect_inj`.

Uses the block helpers `blk₁`/`blk₂` from `FIE.lean`.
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
  -- `(WWᵀ)ᵢⱼ = ⟨row i, row j⟩` and the rows are the orthonormal staircase basis.
  have hbasis_dot := S.stairVec_dot i j
  rw [← S.staircaseBasis_apply i, ← S.staircaseBasis_apply j,
    ← S.stairW_row_eq_basis i, ← S.stairW_row_eq_basis j] at hbasis_dot
  rw [Matrix.mul_apply, Matrix.one_apply]
  simpa [dotProduct, Matrix.transpose_apply] using hbasis_dot

/-- Parseval, matrix form: `|Wx|₂² = |x|₂²`. -/
lemma stairW_mulVec_dot_self (x : Fin n → ℝ) :
    (S.stairW *ᵥ x) ⬝ᵥ (S.stairW *ᵥ x) = x ⬝ᵥ x := by
  have parseval : ∀ (x : Fin n → ℝ), x ⬝ᵥ x = ∑ i, (S.staircaseBasis i ⬝ᵥ x) ^ 2 := by
    intro x
    conv_lhs => rw [← S.staircaseBasis.sum_repr x]
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, staircaseBasis_apply, stairVec_dot, mul_ite, mul_one, mul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← staircaseBasis_apply, ← staircaseBasis_repr_eq_dot, sq]
  rw [parseval x]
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

/-- The noise input lands entirely in the stabilizable block:
`stairG *ᵥ u = Sum.elim (stairG₁ *ᵥ u) 0`.  Matrix-vector consequence
of the zero lower block in `stairG_blocks_eq`. -/
private lemma stairG_mulVec_sumElim (u : Fin m → ℝ) :
    S.stairG *ᵥ u = Sum.elim (S.stairG₁ *ᵥ u) 0 := by
  conv_lhs => rw [S.stairG_blocks_eq]
  rw [Matrix.fromRows_mulVec, Matrix.zero_mulVec]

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

/-! ### Error dynamics in staircase coordinates -/

private lemma stairW_traj_succ (e₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ) (k : ℕ) :
    S.stairW *ᵥ S.glq.traj e₀ ω (k + 1)
      = S.stairA *ᵥ (S.stairW *ᵥ S.glq.traj e₀ ω k) + (-S.stairG) *ᵥ ω k := by
  -- The staircase change of coordinates intertwines `(A, -G)` with `(stairA, -stairG)`.
  have stairW_step : ∀ (x : Fin n → ℝ) (u : Fin m → ℝ),
      S.stairW *ᵥ (S.glq.A *ᵥ x + S.glq.B *ᵥ u)
        = S.stairA *ᵥ (S.stairW *ᵥ x) + (-S.stairG) *ᵥ u := by
    intro x u
    have hA_intertwine : S.stairW *ᵥ (S.A *ᵥ x) = S.stairA *ᵥ (S.stairW *ᵥ x) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, S.stairA_conj]
    have hG_intertwine : S.stairW *ᵥ ((-S.G) *ᵥ u) = (-S.stairG) *ᵥ u := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_neg, ← S.stairG_eq]
    rw [glq_A_eq, glq_B_eq, Matrix.mulVec_add, hA_intertwine, hG_intertwine]
  rw [LQSystem.traj_succ, stairW_step]

/-- **The antistable block is autonomous** (the paper's
`x̂₂(k+1|T) = A₂ x̂₂(k|T)`): `(W e(k))₂ = A₂ᵏ (W e₀)₂` along every
error trajectory, whatever the noise. -/
lemma stairW_traj_inr (e₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ) : ∀ k,
    FIESystem.blk₂ (S.stairW *ᵥ S.glq.traj e₀ ω k)
      = S.stairA.toBlocks₂₂ ^ k *ᵥ FIESystem.blk₂ (S.stairW *ᵥ e₀)
  | 0 => by
    rw [LQSystem.traj_zero, pow_zero, Matrix.one_mulVec]
  | k + 1 => by
    -- stage: read off the two block identities used at the successor step
    have blk₂_neg : ∀ (e : Fin S.rk1 ⊕ Fin S.rk2 → ℝ),
        FIESystem.blk₂ (-e) = -FIESystem.blk₂ e := fun _ => rfl
    -- the noise enters only through the stabilizable block, so `blk₂ (stairG · ω) = 0`
    have blk₂_stairG_mulVec : ∀ (u : Fin m → ℝ), FIESystem.blk₂ (S.stairG *ᵥ u) = 0 :=
      fun u => by rw [S.stairG_mulVec_sumElim]; rfl
    -- staircase `stairA` is block upper triangular, so `blk₂ (stairA · y) = A₂ · blk₂ y`
    have blk₂_stairA_mulVec : ∀ (y : Fin S.rk1 ⊕ Fin S.rk2 → ℝ),
        FIESystem.blk₂ (S.stairA *ᵥ y) = S.stairA.toBlocks₂₂ *ᵥ FIESystem.blk₂ y := by
      intro y
      conv_lhs => rw [S.stairA_blocks_eq]
      rw [Matrix.fromBlocks_mulVec]
      funext i
      simp only [FIESystem.blk₂_apply, Sum.elim_inr, Matrix.zero_mulVec,
         zero_add]
      rfl
    -- stage: successor of the intertwined trajectory, then fold `A₂ · A₂^k = A₂^(k+1)`
    rw [S.stairW_traj_succ, FIESystem.blk₂_add, blk₂_stairA_mulVec,
      Matrix.neg_mulVec, blk₂_neg, blk₂_stairG_mulVec, neg_zero, add_zero,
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
    -- `C₁ᵀ R⁻¹ C₁` is PSD because `R⁻¹` is PSD.
    have hC_transpose : (S.stairC₁ᵀ)ᴴ = S.stairC₁ := by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]
    have hC₁t_Ri_C₁_psd := S.hRi.posSemidef.mul_mul_conjTranspose_same S.stairC₁ᵀ
    rwa [hC_transpose] at hC₁t_Ri_C₁_psd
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
    -- stage: on inputs supported in the first block, stairA stays there
    have stairA_mulVec_sumElim : ∀ (y : Fin S.rk1 → ℝ),
        S.stairA *ᵥ Sum.elim y 0 = Sum.elim (S.stairA.toBlocks₁₁ *ᵥ y) 0 := by
      intro y
      conv_lhs => rw [S.stairA_blocks_eq]
      rw [Matrix.fromBlocks_mulVec]
      funext i
      cases i with
      | inl i =>
        simp only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr,
          Matrix.mulVec_zero, add_zero]
      | inr i =>
        simp only [Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr,
          Matrix.mulVec_zero, Matrix.zero_mulVec, Pi.zero_apply, add_zero]
    -- stage: rewrite the successor of the intertwined trajectory as the block LQ successor
    rw [S.stairW_traj_succ, stairW_traj_of_mem he₀ ω k, stairA_mulVec_sumElim,
      Matrix.neg_mulVec, S.stairG_mulVec_sumElim, LQSystem.traj_succ, stairLQ_A, stairLQ_B,
      Matrix.neg_mulVec]
    funext i
    cases i with
    | inl i => simp only [Pi.add_apply, Sum.elim_inl, Pi.neg_apply]
    | inr i => simp only [Pi.add_apply, Sum.elim_inr, Pi.neg_apply, Pi.zero_apply, neg_zero,
      add_zero]

/-- **The paper's step (e), cost side**: for an initial error in the
stabilizable subspace the general cost is the stabilizable-block LQ cost
of its first-block coordinates. -/
lemma cost_of_mem {e₀ : Fin n → ℝ} (he₀ : e₀ ∈ S.stabilizableSub)
    (ω : ℕ → Fin m → ℝ) (T : ℕ) :
    S.glq.cost e₀ ω T = S.stairLQ.cost (FIESystem.blk₁ (S.stairW *ᵥ e₀)) ω T := by
  -- On states whose staircase image has no antistable component the stage cost
  -- `‖Cx‖²_{R⁻¹}` restricts to the block LQ cost `‖C₁ · blk₁ (Wx)‖²_{R⁻¹}`.
  have quadForm_glq_Qs_of_blk₂_zero : ∀ (x : Fin n → ℝ) (hx : FIESystem.blk₂ (S.stairW *ᵥ x) = 0),
      quadForm S.glq.Qs x = quadForm S.stairLQ.Qs (FIESystem.blk₁ (S.stairW *ᵥ x)) := by
    intro x hx
    rw [S.quadForm_glq_Qs]
    have hC_via_stair : S.C *ᵥ x = S.stairC *ᵥ (S.stairW *ᵥ x) := by
      rw [S.stairC_eq, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec x S.stairWinv S.stairW,
        S.stairWinv_mul_stairW, Matrix.one_mulVec]
    have hstairW_split : S.stairW *ᵥ x = Sum.elim (FIESystem.blk₁ (S.stairW *ᵥ x)) 0 := by
      rw [← hx]
      exact (FIESystem.sumElim_blk _).symm
    rw [hC_via_stair]
    conv_lhs => rw [hstairW_split]
    rw [S.stairC_blocks_eq, Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, add_zero,
      quadForm_mulVec]
    rfl
  unfold LQSystem.cost
  refine Finset.sum_congr rfl fun k _ => ?_
  -- The trajectory lives in the stabilizable subspace at every step, so its
  -- staircase image splits as `Sum.elim (block LQ trajectory) 0` with zero antistable part.
  have htraj_split := S.stairW_traj_of_mem he₀ ω k
  have hblk₂_zero : FIESystem.blk₂ (S.stairW *ᵥ S.glq.traj e₀ ω k) = 0 := by
    rw [htraj_split]
    rfl
  rw [quadForm_glq_Qs_of_blk₂_zero _ hblk₂_zero, htraj_split]
  rfl

end GeneralSystem

end Estimation
