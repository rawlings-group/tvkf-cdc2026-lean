import TVKF.LinearSystems.StagedFacts
import TVKF.LinearSystems.QuadForm
import TVKF.LinearSystems.EuclidNorm
import Architect

/-!
# A quadratic IOSS-Lyapunov function from detectability

The paper's `eq:iioss-bounds`/`eq:iioss-dec` (Cai–Teel style, quadratic
case): for a detectable pair `(A, C)` and the system
`x⁺ = Ax + Gw`, `y = Cx`, there is `P ≻ 0` with

* `a₁‖x‖² ≤ x'Px ≤ a₂‖x‖²`, and
* `V(Ax + Gw) − V(x) ≤ −a₃‖x‖² + c₁‖w‖² + c₂‖y‖²`.

Construction: `L` from `detect_inj` makes `F := A − LC` Schur, and
`P := ∑ₖ (Fᵏ)'(Fᵏ)` solves the discrete Lyapunov equation
`F'PF − P = −I`; the dissipation follows from Young's inequality on the
cross terms of `Ax + Gw = Fx + (L y + G w)`. The rescaling freedom the
paper uses (`ρ·V_io`) is immediate since every inequality is
homogeneous in `P`.
-/

namespace LinearSystems

open Matrix Filter

open scoped Matrix.Norms.Operator

variable {ι κ σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [Fintype σ]

section LyapunovSum

variable {F : Matrix ι ι ℝ}

/-- Summability of the Lyapunov series for a Schur matrix. -/
private lemma summable_lyapTerm (hF : IsSchurStable F) :
    Summable (fun k : ℕ => (F ^ k)ᵀ * F ^ k) := by
  obtain ⟨c, ρ, hc, hρ0, hρ1, hpow⟩ := hF.exists_pow_norm_le
  obtain ⟨c', ρ', hc', hρ0', hρ1', hpow'⟩ :=
    hF.transpose.exists_pow_norm_le
  refine Summable.of_norm_bounded
    (g := fun k => (c' * c) * (ρ' * ρ) ^ k) ?_ ?_
  · have hρ_nonneg : (0:ℝ) ≤ ρ' * ρ := by positivity
    have hρ_lt_one : ρ' * ρ < 1 := by nlinarith
    exact (summable_geometric_of_lt_one hρ_nonneg hρ_lt_one).mul_left _
  · intro k
    calc ‖(F ^ k)ᵀ * F ^ k‖ ≤ ‖(F ^ k)ᵀ‖ * ‖F ^ k‖ :=
          Matrix.linfty_opNorm_mul _ _
      _ = ‖(Fᵀ) ^ k‖ * ‖F ^ k‖ := by rw [Matrix.transpose_pow]
      _ ≤ (c' * ρ' ^ k) * (c * ρ ^ k) := by
          refine mul_le_mul (hpow' k) (hpow k) (norm_nonneg _) ?_
          positivity
      _ = (c' * c) * (ρ' * ρ) ^ k := by
          rw [mul_pow]
          ring

/-- The Lyapunov sum `P = ∑ₖ (Fᵏ)'(Fᵏ)`. -/
private noncomputable def lyapSum (F : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∑' k : ℕ, (F ^ k)ᵀ * F ^ k

omit [DecidableEq ι] in
/-- The action of a matrix `tsum` is the `tsum` of actions. -/
private lemma tsum_mulVec {f : ℕ → Matrix ι ι ℝ} (hf : Summable f)
    (x : ι → ℝ) : (∑' k, f k) *ᵥ x = ∑' k, f k *ᵥ x := by
  have hL : IsLinearMap ℝ (fun M : Matrix ι ι ℝ => M *ᵥ x) :=
    ⟨fun M N => Matrix.add_mulVec M N x,
      fun c M => Matrix.smul_mulVec c M x⟩
  have htsum_linear := (LinearMap.toContinuousLinearMap (hL.mk' _)).map_tsum hf
  simp only [LinearMap.coe_toContinuousLinearMap',
    IsLinearMap.mk'_apply] at htsum_linear
  exact htsum_linear

/-- The quadratic form of the Lyapunov sum is the orbit energy. -/
private lemma quadForm_lyapSum (hF : IsSchurStable F) (x : ι → ℝ) :
    quadForm (lyapSum F) x = ∑' k, (F ^ k *ᵥ x) ⬝ᵥ (F ^ k *ᵥ x) := by
  unfold lyapSum quadForm
  rw [tsum_mulVec (summable_lyapTerm hF) x]
  have hsum : Summable (fun k => ((F ^ k)ᵀ * F ^ k) *ᵥ x) := by
    have hL : IsLinearMap ℝ (fun M : Matrix ι ι ℝ => M *ᵥ x) :=
      ⟨fun M N => Matrix.add_mulVec M N x,
        fun c M => Matrix.smul_mulVec c M x⟩
    have hsum_mulvec := (LinearMap.toContinuousLinearMap
      (hL.mk' _)).summable (summable_lyapTerm hF)
    simp only [LinearMap.coe_toContinuousLinearMap',
      IsLinearMap.mk'_apply] at hsum_mulvec
    exact hsum_mulvec
  have hL2 : IsLinearMap ℝ (fun v : ι → ℝ => x ⬝ᵥ v) :=
    ⟨fun a b => dotProduct_add x a b, fun c v => by
      rw [dotProduct_smul, smul_eq_mul]⟩
  have hdot_tsum := (LinearMap.toContinuousLinearMap (hL2.mk' _)).map_tsum hsum
  simp only [LinearMap.coe_toContinuousLinearMap',
    IsLinearMap.mk'_apply] at hdot_tsum
  rw [hdot_tsum]
  refine tsum_congr fun k => ?_
  rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_eq,
    Matrix.transpose_transpose]

/-- Summability of the orbit energies. -/
private lemma summable_orbit (hF : IsSchurStable F) (x : ι → ℝ) :
    Summable (fun k => (F ^ k *ᵥ x) ⬝ᵥ (F ^ k *ᵥ x)) := by
  obtain ⟨c, ρ, hc, hρ0, hρ1, hpow⟩ := hF.exists_pow_norm_le
  refine Summable.of_norm_bounded
    (g := fun k => (Fintype.card ι : ℝ) * (c * ‖x‖) ^ 2 * (ρ ^ 2) ^ k)
    ?_ ?_
  · have hρ_nonneg : (0:ℝ) ≤ ρ ^ 2 := by positivity
    have hρ_lt_one : ρ ^ 2 < 1 := by nlinarith
    exact (summable_geometric_of_lt_one hρ_nonneg hρ_lt_one).mul_left _
  · intro k
    have hnorm_pow : ‖F ^ k *ᵥ x‖ ≤ c * ρ ^ k * ‖x‖ := by
      refine (Matrix.linfty_opNorm_mulVec _ _).trans ?_
      exact mul_le_mul_of_nonneg_right (hpow k) (norm_nonneg _)
    have hself_dot := abs_dotProduct_le (F ^ k *ᵥ x) (F ^ k *ᵥ x)
    have hnorm_nonneg : (0:ℝ) ≤ ‖F ^ k *ᵥ x‖ := norm_nonneg _
    have hbound_nonneg : (0:ℝ) ≤ c * ρ ^ k * ‖x‖ := by positivity
    rw [Real.norm_eq_abs]
    calc |(F ^ k *ᵥ x) ⬝ᵥ (F ^ k *ᵥ x)|
        ≤ (Fintype.card ι : ℝ) * ‖F ^ k *ᵥ x‖ * ‖F ^ k *ᵥ x‖ := hself_dot
      _ ≤ (Fintype.card ι : ℝ) * (c * ρ ^ k * ‖x‖)
          * (c * ρ ^ k * ‖x‖) := by
          have hcard : (0:ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
          nlinarith [mul_le_mul hnorm_pow hnorm_pow hnorm_nonneg hbound_nonneg]
      _ = (Fintype.card ι : ℝ) * (c * ‖x‖) ^ 2 * (ρ ^ 2) ^ k := by
          ring

/-- The Lyapunov identity `V(Fx) = V(x) − x⬝x`. -/
private lemma quadForm_lyapSum_shift (hF : IsSchurStable F) (x : ι → ℝ) :
    quadForm (lyapSum F) (F *ᵥ x)
      = quadForm (lyapSum F) x - x ⬝ᵥ x := by
  rw [quadForm_lyapSum hF, quadForm_lyapSum hF]
  have hshift_eq : (fun k => (F ^ k *ᵥ (F *ᵥ x)) ⬝ᵥ (F ^ k *ᵥ (F *ᵥ x)))
      = fun k => (F ^ (k + 1) *ᵥ x) ⬝ᵥ (F ^ (k + 1) *ᵥ x) := by
    funext k
    rw [Matrix.mulVec_mulVec, ← pow_succ]
  rw [hshift_eq]
  have hzero_add := (summable_orbit hF x).tsum_eq_zero_add
  have hzero_term : (F ^ 0 *ᵥ x) ⬝ᵥ (F ^ 0 *ᵥ x) = x ⬝ᵥ x := by
    rw [pow_zero, Matrix.one_mulVec]
  rw [hzero_term] at hzero_add
  linarith

/-- The Lyapunov sum is symmetric. -/
private lemma lyapSum_isHermitian (hF : IsSchurStable F) :
    (lyapSum F).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  unfold lyapSum
  have hL : IsLinearMap ℝ (fun M : Matrix ι ι ℝ => Mᵀ) :=
    ⟨fun M N => Matrix.transpose_add M N, fun c M => rfl⟩
  have htsum_transp := (LinearMap.toContinuousLinearMap
    (hL.mk' _)).map_tsum (summable_lyapTerm hF)
  simp only [LinearMap.coe_toContinuousLinearMap',
    IsLinearMap.mk'_apply] at htsum_transp
  rw [htsum_transp]
  refine tsum_congr fun k => ?_
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

end LyapunovSum

set_option maxHeartbeats 1000000 in -- the Lyapunov-series bound elaborates slowly
omit [DecidableEq ι] in
/-- **The quadratic IOSS-Lyapunov function** (`eq:iioss-bounds` and
`eq:iioss-dec`): detectability yields `P ≻ 0` whose quadratic form
dissipates along `x⁺ = Ax + Gw` up to input and output energies. -/
theorem exists_ioss_lyapunov (A : Matrix ι ι ℝ) (C : Matrix κ ι ℝ)
    (G : Matrix ι σ ℝ)
    (hdet : IsDetectable (complexify A) (complexify C)) :
    ∃ (P : Matrix ι ι ℝ) (a₁ a₂ a₃ c₁ c₂ : ℝ),
      P.PosDef ∧ 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      (∀ x, a₁ * ‖x‖ ^ 2 ≤ quadForm P x
        ∧ quadForm P x ≤ a₂ * ‖x‖ ^ 2) ∧
      (∀ x w, quadForm P (A *ᵥ x + G *ᵥ w) - quadForm P x
        ≤ -a₃ * ‖x‖ ^ 2 + c₁ * ‖w‖ ^ 2 + c₂ * ‖C *ᵥ x‖ ^ 2) := by
  classical
  obtain ⟨L, hL⟩ := detect_inj A C hdet
  set F := A - L * C with hFdef
  set P := lyapSum F with hPdef
  have hherm := lyapSum_isHermitian hL
  -- coarse data
  obtain ⟨cq, hcq, hbq⟩ := exists_quadForm_le P
  set n₀ : ℝ := (Fintype.card ι : ℝ)
  -- trivial index type: everything degenerates
  rcases isEmpty_or_nonempty ι with hemp | hne
  · refine ⟨1, 1, 1, 1, 1, 1, Matrix.PosDef.one, one_pos, one_pos,
      one_pos, one_pos, one_pos, ?_, ?_⟩
    · intro x
      have hx0 : x = 0 := Subsingleton.elim x 0
      simp [hx0, quadForm]
    · intro x w
      have hAx : A *ᵥ x + G *ᵥ w = 0 :=
        Subsingleton.elim (A *ᵥ x + G *ᵥ w) 0
      have hx0 : x = 0 := Subsingleton.elim x 0
      rw [hAx, hx0]
      simp [quadForm]
  -- the real case
  haveI := hne
  have hn₀pos : (0:ℝ) < n₀ := by
    show (0:ℝ) < (Fintype.card ι : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  -- lower bound: the k = 0 term
  have hlow : ∀ x : ι → ℝ, ‖x‖ ^ 2 ≤ quadForm P x := by
    intro x
    rw [hPdef, quadForm_lyapSum hL]
    -- the k=0 term of the orbit energy is x⬝x
    have hdot_le_tsum : x ⬝ᵥ x ≤ ∑' k, (F ^ k *ᵥ x) ⬝ᵥ (F ^ k *ᵥ x) := by
      have hzero_add := (summable_orbit hL x).tsum_eq_zero_add
      have hzero_term : (F ^ 0 *ᵥ x) ⬝ᵥ (F ^ 0 *ᵥ x) = x ⬝ᵥ x := by
        rw [pow_zero, Matrix.one_mulVec]
      rw [hzero_term] at hzero_add
      have htail_nonneg : (0:ℝ) ≤ ∑' k, (F ^ (k + 1) *ᵥ x) ⬝ᵥ (F ^ (k + 1) *ᵥ x) := by
        refine tsum_nonneg fun k => ?_
        have := sq_norm_le_dotProduct (F ^ (k + 1) *ᵥ x)
        nlinarith [sq_nonneg ‖F ^ (k + 1) *ᵥ x‖]
      linarith
    have hsq_norm := sq_norm_le_dotProduct x
    linarith
  -- positive-definiteness from the lower bound
  have hPD : P.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm ?_
    intro x hx
    rw [star_trivial]
    have hlow_x := hlow x
    have hnorm_pos : (0:ℝ) < ‖x‖ ^ 2 := by
      have := norm_pos_iff.mpr hx
      positivity
    change 0 < x ⬝ᵥ (P *ᵥ x)
    unfold quadForm at hlow_x
    linarith
  -- dissipation constants
  set cP : ℝ := ‖P‖ with hcP
  set cF : ℝ := ‖F‖ with hcF
  set K : ℝ := n₀ * cP * cF with hK
  refine ⟨P, 1, cq, 1 / 2,
    2 * (2 * K ^ 2 + cq) * (‖G‖ + 1) ^ 2 + 1,
    2 * (2 * K ^ 2 + cq) * (‖L‖ + 1) ^ 2 + 1,
    hPD, one_pos, hcq, by norm_num, by positivity, by positivity,
    fun x => ⟨by rw [one_mul]; exact hlow x, hbq x⟩, ?_⟩
  intro x w
  set s : ι → ℝ := L *ᵥ (C *ᵥ x) + G *ᵥ w with hs
  have hsplit : A *ᵥ x + G *ᵥ w = F *ᵥ x + s := by
    rw [hFdef, hs, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
    module
  rw [hsplit]
  have hexp : quadForm P (F *ᵥ x + s)
      = quadForm P (F *ᵥ x) + 2 * ((F *ᵥ x) ⬝ᵥ (P *ᵥ s))
        + quadForm P s :=
    quadForm_add_of_isHermitian hherm _ _
  have hshift := quadForm_lyapSum_shift hL x
  rw [← hPdef] at hshift
  -- the shifted term drops by the full dot square
  have hdrop : quadForm P (F *ᵥ x) ≤ quadForm P x - ‖x‖ ^ 2 := by
    have hsq_norm := sq_norm_le_dotProduct x
    linarith
  -- cross-term bound and Young's inequality
  have hcross : |(F *ᵥ x) ⬝ᵥ (P *ᵥ s)| ≤ K * ‖x‖ * ‖s‖ := by
    calc |(F *ᵥ x) ⬝ᵥ (P *ᵥ s)|
        ≤ n₀ * ‖F *ᵥ x‖ * ‖P *ᵥ s‖ := abs_dotProduct_le _ _
      _ ≤ n₀ * (cF * ‖x‖) * (cP * ‖s‖) := by
          have hFx_le := Matrix.linfty_opNorm_mulVec F x
          have hPs_le := Matrix.linfty_opNorm_mulVec P s
          rw [← hcF] at hFx_le
          rw [← hcP] at hPs_le
          have hFx_nonneg : (0:ℝ) ≤ ‖F *ᵥ x‖ := norm_nonneg _
          have hn₀_nonneg : (0:ℝ) ≤ n₀ := hn₀pos.le
          have hcFx_nonneg : (0:ℝ) ≤ cF * ‖x‖ := by
            rw [hcF]
            positivity
          nlinarith [norm_nonneg (P *ᵥ s), norm_nonneg s,
            mul_le_mul hFx_le hPs_le (norm_nonneg _) hcFx_nonneg]
      _ = K * ‖x‖ * ‖s‖ := by
          rw [hK]
          ring
  have hyoung : 2 * ((F *ᵥ x) ⬝ᵥ (P *ᵥ s))
      ≤ (1 / 2) * ‖x‖ ^ 2 + 2 * K ^ 2 * ‖s‖ ^ 2 := by
    have hcross_upper : (F *ᵥ x) ⬝ᵥ (P *ᵥ s) ≤ K * ‖x‖ * ‖s‖ :=
      le_trans (le_abs_self _) hcross
    nlinarith [sq_nonneg (‖x‖ - 2 * K * ‖s‖), norm_nonneg x,
      norm_nonneg s]
  have hVs : quadForm P s ≤ cq * ‖s‖ ^ 2 := hbq s
  -- the driving term
  have hsbound : ‖s‖ ^ 2 ≤ 2 * (‖L‖ + 1) ^ 2 * ‖C *ᵥ x‖ ^ 2
      + 2 * (‖G‖ + 1) ^ 2 * ‖w‖ ^ 2 := by
    have hs_le : ‖s‖ ≤ ‖L‖ * ‖C *ᵥ x‖ + ‖G‖ * ‖w‖ := by
      rw [hs]
      refine (norm_add_le _ _).trans ?_
      have hLCx := Matrix.linfty_opNorm_mulVec L (C *ᵥ x)
      have hGw := Matrix.linfty_opNorm_mulVec G w
      linarith
    have hs_nonneg : (0:ℝ) ≤ ‖s‖ := norm_nonneg _
    have hsum_nonneg : (0:ℝ) ≤ ‖L‖ * ‖C *ᵥ x‖ + ‖G‖ * ‖w‖ := by positivity
    nlinarith [sq_nonneg (‖L‖ * ‖C *ᵥ x‖ - ‖G‖ * ‖w‖), hs_le,
      norm_nonneg (C *ᵥ x), norm_nonneg w, norm_nonneg L, norm_nonneg G,
      sq_nonneg ‖C *ᵥ x‖, sq_nonneg ‖w‖,
      mul_nonneg (norm_nonneg L) (norm_nonneg (C *ᵥ x)),
      mul_nonneg (norm_nonneg G) (norm_nonneg w)]
  -- assemble
  have hfinal : quadForm P (F *ᵥ x + s) - quadForm P x
      ≤ -(1 / 2) * ‖x‖ ^ 2 + (2 * K ^ 2 + cq) * ‖s‖ ^ 2 := by
    rw [hexp]
    nlinarith
  have hcoef : (0:ℝ) ≤ 2 * K ^ 2 + cq := by positivity
  calc quadForm P (F *ᵥ x + s) - quadForm P x
      ≤ -(1 / 2) * ‖x‖ ^ 2 + (2 * K ^ 2 + cq) * ‖s‖ ^ 2 := hfinal
    _ ≤ -(1 / 2) * ‖x‖ ^ 2
        + (2 * K ^ 2 + cq) * (2 * (‖L‖ + 1) ^ 2 * ‖C *ᵥ x‖ ^ 2
          + 2 * (‖G‖ + 1) ^ 2 * ‖w‖ ^ 2) := by
        have := mul_le_mul_of_nonneg_left hsbound hcoef
        linarith
    _ ≤ -(1 / 2) * ‖x‖ ^ 2
        + (2 * (2 * K ^ 2 + cq) * (‖G‖ + 1) ^ 2 + 1) * ‖w‖ ^ 2
        + (2 * (2 * K ^ 2 + cq) * (‖L‖ + 1) ^ 2 + 1) * ‖C *ᵥ x‖ ^ 2 := by
        nlinarith [sq_nonneg ‖w‖, sq_nonneg ‖C *ᵥ x‖]

/-! ### The summed dissipation, Euclidean form (the paper's norms) -/

omit [DecidableEq ι] in
/-- `eq:iioss-dec` summed along a trajectory, Euclidean: the terminal
energy against the initial energy and the input/output energies. -/
theorem terminal_dot_bound_of_ioss {A : Matrix ι ι ℝ}
    {C : Matrix κ ι ℝ} {G : Matrix ι σ ℝ} {V : (ι → ℝ) → ℝ}
    {a₁ a₂ a₃ c₁ c₂ : ℝ} (ha₃ : 0 ≤ a₃)
    (hbounds : ∀ x, a₁ * (x ⬝ᵥ x) ≤ V x ∧ V x ≤ a₂ * (x ⬝ᵥ x))
    (hdiss : ∀ x w, V (A *ᵥ x + G *ᵥ w) - V x
      ≤ -a₃ * (x ⬝ᵥ x) + c₁ * (w ⬝ᵥ w) + c₂ * ((C *ᵥ x) ⬝ᵥ (C *ᵥ x)))
    (x : ℕ → ι → ℝ) (w : ℕ → σ → ℝ)
    (hrec : ∀ k, x (k + 1) = A *ᵥ x k + G *ᵥ w k) (T : ℕ) :
    a₁ * (x T ⬝ᵥ x T)
      ≤ a₂ * (x 0 ⬝ᵥ x 0)
        + c₁ * ∑ k ∈ Finset.range T, (w k ⬝ᵥ w k)
        + c₂ * ∑ k ∈ Finset.range T, ((C *ᵥ x k) ⬝ᵥ (C *ᵥ x k)) := by
  have htel : ∀ N : ℕ, V (x N)
      ≤ V (x 0)
        + ∑ k ∈ Finset.range N,
            (c₁ * (w k ⬝ᵥ w k) + c₂ * ((C *ᵥ x k) ⬝ᵥ (C *ᵥ x k))) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hdiss_step := hdiss (x N) (w N)
      rw [← hrec N] at hdiss_step
      have ha3_drop : -a₃ * (x N ⬝ᵥ x N) ≤ 0 := by
        have := dot_self_nonneg (x N)
        nlinarith
      rw [Finset.sum_range_succ]
      linarith
  have hlow_T := (hbounds (x T)).1
  have hupper_0 := (hbounds (x 0)).2
  have htel_T := htel T
  have hsum_split : ∑ k ∈ Finset.range T,
      (c₁ * (w k ⬝ᵥ w k) + c₂ * ((C *ᵥ x k) ⬝ᵥ (C *ᵥ x k)))
      = c₁ * ∑ k ∈ Finset.range T, (w k ⬝ᵥ w k)
        + c₂ * ∑ k ∈ Finset.range T, ((C *ᵥ x k) ⬝ᵥ (C *ᵥ x k)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hsum_split] at htel_T
  linarith

omit [DecidableEq ι] in
/-- **`eq:iosssum`, Euclidean**: the cumulative state energy against the
initial energy and the input/output energies. -/
theorem sum_dot_bound_of_ioss {A : Matrix ι ι ℝ}
    {C : Matrix κ ι ℝ} {G : Matrix ι σ ℝ} {V : (ι → ℝ) → ℝ}
    {a₃ c₁ c₂ : ℝ}
    (hV : ∀ x, 0 ≤ V x)
    (hdiss : ∀ x w, V (A *ᵥ x + G *ᵥ w) - V x
      ≤ -a₃ * (x ⬝ᵥ x) + c₁ * (w ⬝ᵥ w) + c₂ * ((C *ᵥ x) ⬝ᵥ (C *ᵥ x)))
    (x : ℕ → ι → ℝ) (w : ℕ → σ → ℝ)
    (hrec : ∀ k, x (k + 1) = A *ᵥ x k + G *ᵥ w k) (T : ℕ) :
    a₃ * ∑ k ∈ Finset.range T, (x k ⬝ᵥ x k)
      ≤ V (x 0)
        + c₁ * ∑ k ∈ Finset.range T, (w k ⬝ᵥ w k)
        + c₂ * ∑ k ∈ Finset.range T, ((C *ᵥ x k) ⬝ᵥ (C *ᵥ x k)) := by
  have htel : ∀ N : ℕ, V (x N)
      + a₃ * ∑ k ∈ Finset.range N, (x k ⬝ᵥ x k)
      ≤ V (x 0)
        + ∑ k ∈ Finset.range N,
            (c₁ * (w k ⬝ᵥ w k) + c₂ * ((C *ᵥ x k) ⬝ᵥ (C *ᵥ x k))) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hdiss_step := hdiss (x N) (w N)
      rw [← hrec N] at hdiss_step
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hmul_split : a₃ * (∑ k ∈ Finset.range N, (x k ⬝ᵥ x k) + x N ⬝ᵥ x N)
          = a₃ * ∑ k ∈ Finset.range N, (x k ⬝ᵥ x k) + a₃ * (x N ⬝ᵥ x N) := by
        ring
      rw [hmul_split]
      linarith
  have htel_T := htel T
  have hV_nonneg := hV (x T)
  have hsum_split : ∑ k ∈ Finset.range T,
      (c₁ * (w k ⬝ᵥ w k) + c₂ * ((C *ᵥ x k) ⬝ᵥ (C *ᵥ x k)))
      = c₁ * ∑ k ∈ Finset.range T, (w k ⬝ᵥ w k)
        + c₂ * ∑ k ∈ Finset.range T, ((C *ᵥ x k) ⬝ᵥ (C *ᵥ x k)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hsum_split] at htel_T
  linarith

/-! ### `eq:iioss-bounds` / `eq:iioss-dec` in the paper's Euclidean form

The paper's IOSS displays use Euclidean norms. Over `ℝ`,
`‖x‖₂² = x ⬝ᵥ x`, so the statement below is the paper's, character for
character; it follows from the sup-norm form by norm equivalence
(`‖x‖∞² ≤ x ⬝ᵥ x ≤ |ι|·‖x‖∞²`). -/

omit [DecidableEq ι] in
/-- **The quadratic IOSS-Lyapunov function, Euclidean form** — the
paper's `eq:iioss-bounds`/`eq:iioss-dec` literally, with
`V_io(x̃) = ½x̃'Px̃` and `‖·‖₂² = ⬝ᵥ`: detectability yields `P ≻ 0` and
constants `a₁, a₂, a₃, c₁, c₂ > 0` with `a₁‖x‖² ≤ V_io(x) ≤ a₂‖x‖²` and
`V_io(Ax+Gw) − V_io(x) ≤ −a₃‖x‖² + c₁‖w‖² + c₂‖Cx‖²`. -/
@[blueprint "eq:iioss-bounds"
  (title := "Quadratic IOSS-Lyapunov function from detectability")
  (latexEnv := "fact")
  (statement := /-- If $(A, C)$ is detectable, then for the system $\tx^+ = A\tx + G\tw$, $\ty =
    C\tx$ there exist $P > 0$ and $a_1, a_2, a_3, c_1, c_2 > 0$ such that $V_\io(\tx) = \tfrac12
    \tx'P\tx$ satisfies $a_1\norm{\tx}^2 \leq V_\io(\tx) \leq a_2\norm{\tx}^2$ (eq:iioss-bounds) and
    $V_\io(\tx^+) - V_\io(\tx) \leq -a_3\norm{\tx}^2 + c_1\norm{\tw}^2 + c_2\norm{\ty}^2$
    (eq:iioss-dec). -/)]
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
    exists_ioss_lyapunov A C G hdet
  set N : ℝ := (Fintype.card ι : ℝ) + 1 with hN
  have hN0 : 0 < N := by rw [hN]; positivity
  have hdot_le : ∀ x : ι → ℝ, x ⬝ᵥ x ≤ N * ‖x‖ ^ 2 := by
    intro x
    have habs_dot := abs_dotProduct_le x x
    have hle_abs : x ⬝ᵥ x ≤ |x ⬝ᵥ x| := le_abs_self _
    have hcard_le : (Fintype.card ι : ℝ) * ‖x‖ * ‖x‖ ≤ N * ‖x‖ ^ 2 := by
      rw [hN]
      nlinarith [norm_nonneg x]
    linarith
  -- the paper's `½` is absorbed by doubling the matrix: `½·x'(2P)x = x'Px`
  have h2P : ∀ x, (1 / 2) * quadForm ((2:ℝ) • P) x = quadForm P x := by
    intro x
    rw [quadForm_smul_matrix]
    ring
  have h2Pd : ((2:ℝ) • P).PosDef := hP.smul (by norm_num)
  refine ⟨(2:ℝ) • P, a₁ / N, a₂, a₃ / N, c₁, c₂, h2Pd, by positivity, ha₂,
    by positivity, hc₁, hc₂, fun x => ⟨?_, ?_⟩, fun x w => ?_⟩
  · -- a₁‖x‖∞² ≤ V and x⬝x ≤ N‖x‖∞²  ⇒  (a₁/N)(x⬝x) ≤ V
    rw [h2P]
    have hlow_x := (hb x).1
    have hdot_x := hdot_le x
    rw [div_mul_eq_mul_div, div_le_iff₀ hN0]
    nlinarith [ha₁.le]
  · -- V ≤ a₂‖x‖∞² ≤ a₂ (x⬝x)
    rw [h2P]
    have hupper_x := (hb x).2
    have hsq_norm := sq_norm_le_dotProduct x
    nlinarith [ha₂.le]
  · -- dissipation: rescale from sup-norm to Euclidean
    rw [h2P, h2P]
    have hdiss_sup := hd x w
    have hdot_x := hdot_le x
    have hsq_w := sq_norm_le_dotProduct w
    have hsq_Cx := sq_norm_le_dotProduct (C *ᵥ x)
    have ha3_rescale : -a₃ * ‖x‖ ^ 2 ≤ -(a₃ / N) * (x ⬝ᵥ x) := by
      rw [neg_mul, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div,
        div_le_iff₀ hN0]
      nlinarith [ha₃.le]
    nlinarith [hc₁.le, hc₂.le]

end LinearSystems
