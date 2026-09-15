import TVKF.Estimation.StaircaseLQ
import TVKF.LinearSystems.GramianJordan
import TVKF.LinearSystems.IOSS
/-!
# Necessity of C1 and C2 at the general level

The necessity halves of the headline theorem cannot be routed through
the reduction of `Estimation.Reduction`, because the correspondence of
prior penalties itself requires C2. This file replays the two necessity
arguments directly on a `GeneralSystem`: the unobservable-direction
argument for C1, and the patched pinned-kernel argument for C2 (linear
window growth against the sublinear GAS cap). The growth is produced
by the paper's `eq:iosssum` chain — the IOSS Lyapunov summation along
the optimal trajectories, dominated by the optimal cost, against the
antistable gramian — with no penalty correspondence needed.
-/

namespace Estimation

open Matrix LinearSystems Filter

open scoped Matrix.Norms.Operator

namespace GeneralSystem

variable {n m p : ℕ} (S : GeneralSystem n m p)

/-! ### C1 is necessary -/

private lemma traj_eq_pow_of_zero_inputs (e₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) {T : ℕ} (hu : ∀ k < T, u k = 0) :
    ∀ k ≤ T, S.glq.traj e₀ u k = S.A ^ k *ᵥ e₀ := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [LQSystem.traj_zero]
  | succ k ih =>
    intro hk
    rw [LQSystem.traj_succ, ih (by omega), hu k (by omega),
      Matrix.mulVec_zero, add_zero, glq_A_eq, Matrix.mulVec_mulVec,
      ← pow_succ']

/-- Along an unobservable real direction, the optimal solution is the
free rollout of the prior mismatch. -/
theorem optTerm_eq_pow_of_unobservable (a : Fin n → ℝ)
    (hCa : ∀ k, S.C *ᵥ (S.A ^ k *ᵥ a) = 0) (T : ℕ) :
    S.optTerm a T = S.A ^ T *ᵥ a := by
  classical
  -- stage: the free trajectory from `a` with zero noise achieves zero cost
  have hfeas := S.feasible_self a
  have hcost0 : S.gCost a a (fun _ => 0) T = 0 := by
    unfold gCost priorPen
    rw [sub_self]
    have hcost : S.glq.cost a (fun _ => 0) T = 0 := by
      unfold LQSystem.cost
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [S.traj_eq_pow_of_zero_inputs a (fun _ => 0) (fun _ _ => rfl)
        k (Finset.mem_range.mp hk).le]
      rw [S.quadForm_glq_Qs, hCa k]
      simp [quadForm]
    rw [hcost]
    simp [quadForm]
  -- stage: hence the optimal value is zero, and prior + running cost both vanish
  have hval0 : S.value a T = 0 :=
    le_antisymm
      (le_trans (S.value_le_gCost hfeas _ T) (le_of_eq hcost0))
      (S.value_nonneg a T)
  have hattain : S.priorPen a (S.optInit a T)
      + (1 / 2) * S.glq.cost (S.optInit a T) (S.optNoise a T) T = 0 := by
    have hgCost_opt := S.gCost_optNoise a T
    unfold gCost at hgCost_opt
    rw [hval0] at hgCost_opt
    exact hgCost_opt
  have hprior_nn := S.priorPen_nonneg a (S.optInit a T)
  have hcost_nn : (0:ℝ)
      ≤ S.glq.cost (S.optInit a T) (S.optNoise a T) T :=
    Finset.sum_nonneg fun k _ => S.glq.stage_nonneg _ _
  have hprior0 : S.priorPen a (S.optInit a T) = 0 := by linarith
  have hrun0 : S.glq.cost (S.optInit a T) (S.optNoise a T) T = 0 := by
    linarith
  -- stage: prior penalty vanishes ⇒ optimal initial state equals `a`
  have hopt : S.optInit a T = a := by
    obtain ⟨z, hz⟩ := (S.feasible_iff_range a _).mp
      (S.optInit_feasible a T)
    have hpinv_zero : quadForm (symmPinv S.hSig0.1) (S.optInit a T - a) = 0 := by
      unfold priorPen at hprior0
      linarith
    rw [hz, quadForm_symmPinv_image S.hSig0] at hpinv_zero
    have hSig0_zero := S.hSig0.mulVec_eq_zero_of_quadForm_eq_zero hpinv_zero
    rw [← hz] at hSig0_zero
    simpa using (show S.optInit a T = a + 0 by rw [← hSig0_zero]; abel)
  -- stage: running cost vanishes ⇒ each optimal noise value is zero (via `Ru` PD)
  have hctrl0 : ∀ k < T, S.optNoise a T k = 0 := by
    intro k hk
    have hstage_nn : ∀ j ∈ Finset.range T, (0:ℝ)
        ≤ quadForm S.glq.Qs (S.glq.traj (S.optInit a T)
            (S.optNoise a T) j)
          + quadForm S.glq.Ru (S.optNoise a T j) :=
      fun j _ => S.glq.stage_nonneg _ _
    have hstage_zero := (Finset.sum_eq_zero_iff_of_nonneg hstage_nn).mp hrun0 k
      (Finset.mem_range.mpr hk)
    have hQs_nn := S.glq.hQs.quadForm_nonneg (S.glq.traj (S.optInit a T)
      (S.optNoise a T) k)
    have hRu_zero : quadForm S.glq.Ru (S.optNoise a T k) = 0 := by
      have hRu_nn := S.glq.hRu.posSemidef.quadForm_nonneg
        (S.optNoise a T k)
      linarith
    by_contra hne
    exact absurd hRu_zero (ne_of_gt (S.glq.hRu.quadForm_pos hne))
  -- stage: zero noise on the window pushes the trajectory back to `Aᵀ a`
  unfold optTerm
  rw [S.traj_eq_pow_of_zero_inputs _ _ hctrl0 T le_rfl, hopt]

/-- **C1 is necessary for GAS** (general coordinates). -/
theorem C1_of_isGAS (hgas : S.IsGAS) : S.C1 := by
  classical
  by_contra hnc1
  -- stage: failure of C1 exposes an antistable, unobservable complex mode `(μ, v)`
  -- unfold C1 definitionally (no auto-generated equation lemma, so no
  -- dependency on whichever module first generated it)
  have hnc1' : ¬ ∀ (μ : ℂ) (v : Fin n → ℂ), 1 ≤ ‖μ‖ →
      complexify S.A *ᵥ v = μ • v → complexify S.C *ᵥ v = 0 → v = 0 := hnc1
  push Not at hnc1'
  obtain ⟨μ, v, hμ, hveig, hvC, hvne⟩ := hnc1'
  rw [S.isGAS_iff_sigma, S.isGASsigma_iff_sup] at hgas
  obtain ⟨σ, hσ0, hσb⟩ := hgas
  -- stage: split `v = vr + i·vi` into real and imaginary parts
  set vr : Fin n → ℝ := fun i => (v i).re
  set vi : Fin n → ℝ := fun i => (v i).im
  have heig : ∀ k, (complexify S.A) ^ k *ᵥ v = μ ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
        hveig, smul_smul, ← pow_succ]
  have hre : ∀ k j, (((complexify S.A) ^ k *ᵥ v) j).re
      = (S.A ^ k *ᵥ vr) j := by
    intro k j
    rw [← complexify_pow]
    exact complexify_mulVec_re _ v j
  have him : ∀ k j, (((complexify S.A) ^ k *ᵥ v) j).im
      = (S.A ^ k *ᵥ vi) j := by
    intro k j
    rw [← complexify_pow]
    exact complexify_mulVec_im _ v j
  -- stage: both real parts `vr, vi` are unobservable (kernel of `C Aᵏ`)
  have hkerC : ∀ k, complexify S.C
      *ᵥ ((complexify S.A) ^ k *ᵥ v) = 0 := by
    intro k
    rw [heig k, Matrix.mulVec_smul, hvC, smul_zero]
  have hCr : ∀ k, S.C *ᵥ (S.A ^ k *ᵥ vr) = 0 := by
    intro k
    funext i
    have hre_zero : ((complexify S.C
        *ᵥ ((complexify S.A) ^ k *ᵥ v)) i).re = 0 := by
      rw [hkerC k]
      rfl
    rw [complexify_mulVec_re] at hre_zero
    have hcoord_vr : (fun j => (((complexify S.A) ^ k *ᵥ v) j).re)
        = S.A ^ k *ᵥ vr := funext fun j => hre k j
    rw [hcoord_vr] at hre_zero
    exact hre_zero
  have hCi : ∀ k, S.C *ᵥ (S.A ^ k *ᵥ vi) = 0 := by
    intro k
    funext i
    have him_zero : ((complexify S.C
        *ᵥ ((complexify S.A) ^ k *ᵥ v)) i).im = 0 := by
      rw [hkerC k]
      rfl
    rw [complexify_mulVec_im] at him_zero
    have hcoord_vi : (fun j => (((complexify S.A) ^ k *ᵥ v) j).im)
        = S.A ^ k *ᵥ vi := funext fun j => him k j
    rw [hcoord_vi] at him_zero
    exact him_zero
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hvne (funext hall)
  have hjpos : 0 < ‖v j‖ := norm_pos_iff.mpr hj
  -- stage: at coordinate `j`, `|μᵀ v_j| ≥ |v_j|` bounds `|Aᵀ vr|, |Aᵀ vi|` from above
  have hgrow : ∀ T, ‖v j‖ ≤ σ T * (‖vr‖ + ‖vi‖) := by
    intro T
    have hnorm_smul : ‖μ ^ T • v j‖ = ‖μ‖ ^ T * ‖v j‖ := by
      rw [norm_smul, norm_pow]
    have hlower : ‖v j‖ ≤ ‖μ ^ T • v j‖ := by
      rw [hnorm_smul]
      have hpow_ge_one : (1:ℝ) ≤ ‖μ‖ ^ T := one_le_pow₀ hμ
      nlinarith
    have hsmul_eq : μ ^ T • v j = ((complexify S.A) ^ T *ᵥ v) j := by
      rw [heig T]
      rfl
    -- coordinate bound: `|z| ≤ |Re z| + |Im z|`
    have hcoord_bound : ‖μ ^ T • v j‖
        ≤ |(S.A ^ T *ᵥ vr) j| + |(S.A ^ T *ᵥ vi) j| := by
      rw [hsmul_eq]
      have := Complex.norm_le_abs_re_add_abs_im
        (((complexify S.A) ^ T *ᵥ v) j)
      rw [hre T j, him T j] at this
      exact this
    have hvr_coord : |(S.A ^ T *ᵥ vr) j| ≤ ‖S.A ^ T *ᵥ vr‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm _ j
    have hvi_coord : |(S.A ^ T *ᵥ vi) j| ≤ ‖S.A ^ T *ᵥ vi‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm _ j
    -- unobservable ⇒ `optTerm = Aᵀ v_{r/i}`, so the GAS bound applies
    have hgas_vr : ‖S.A ^ T *ᵥ vr‖ ≤ σ T * ‖vr‖ := by
      have hbnd := hσb T vr
      rwa [S.optTerm_eq_pow_of_unobservable vr hCr T] at hbnd
    have hgas_vi : ‖S.A ^ T *ᵥ vi‖ ≤ σ T * ‖vi‖ := by
      have hbnd := hσb T vi
      rwa [S.optTerm_eq_pow_of_unobservable vi hCi T] at hbnd
    calc ‖v j‖ ≤ ‖μ ^ T • v j‖ := hlower
    _ ≤ |(S.A ^ T *ᵥ vr) j| + |(S.A ^ T *ᵥ vi) j| := hcoord_bound
    _ ≤ σ T * ‖vr‖ + σ T * ‖vi‖ := by linarith
    _ = σ T * (‖vr‖ + ‖vi‖) := by ring
  -- stage: `σ T → 0` collapses the bound below `|v_j|`, contradiction
  have hlim : Tendsto (fun T => σ T * (‖vr‖ + ‖vi‖)) atTop (nhds 0) := by
    have h := hσ0.mul_const (‖vr‖ + ‖vi‖)
    simpa using h
  have hev := hlim.eventually_lt_const hjpos
  obtain ⟨T, hT⟩ := hev.exists
  exact absurd (hgrow T) (not_le.mpr hT)

/-! ### The measured-energy cap (`eq:Venergy`) -/

/-- The value is capped by the cumulative measured energy of the
terminal errors. -/
theorem value_le_sum_optTerm (a : Fin n → ℝ) : ∀ T : ℕ,
    S.value a T
      ≤ ∑ k ∈ Finset.range T, (1 / 2) * quadForm S.glq.Qs (S.optTerm a k)
  | 0 => by
    have value_zero : S.value a 0 = 0 := by
      refine le_antisymm ?_ (S.value_nonneg a 0)
      refine le_trans (S.value_le_gCost (S.feasible_self a)
        (fun _ => 0) 0) ?_
      unfold gCost priorPen
      rw [sub_self, LQSystem.cost_zero]
      simp [quadForm]
    rw [value_zero]
    simp
  | T + 1 => by
    have value_succ_le :
        S.value a (T + 1) ≤ S.value a T + (1 / 2) * quadForm S.glq.Qs (S.optTerm a T) := by
      classical
      -- stage: use the length-(T+1) plan that continues the T-optimum with zero noise
      set e₀ := S.optInit a T with he₀
      set u : ℕ → Fin m → ℝ := S.optNoise a T with hu
      set u' : ℕ → Fin m → ℝ := fun j => if j < T then u j else 0 with hu'
      have hval_le := S.value_le_gCost (S.optInit_feasible a T) u' (T + 1)
      rw [← he₀] at hval_le
      -- stage: split the length-(T+1) LQ cost into its length-T prefix and the terminal stage
      have hcost_split : S.glq.cost e₀ u' (T + 1)
          = S.glq.cost e₀ u' T
            + (quadForm S.glq.Qs (S.glq.traj e₀ u' T)
              + quadForm S.glq.Ru (u' T)) := by
        unfold LQSystem.cost
        rw [Finset.sum_range_succ]
      have hagree : ∀ j < T, u' j = u j := by
        intro j hj
        rw [hu']
        simp [hj]
      -- on the length-T prefix, `u'` agrees with the optimum
      have hcost_prefix : S.glq.cost e₀ u' T = S.glq.cost e₀ u T := by
        unfold LQSystem.cost
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [S.glq.traj_congr e₀ fun j hj =>
            hagree j (lt_of_lt_of_le hj (Finset.mem_range.mp hk).le),
          hagree k (Finset.mem_range.mp hk)]
      have hu'T_zero : u' T = 0 := by
        rw [hu']
        simp
      have hterminal : S.glq.traj e₀ u' T = S.optTerm a T := by
        rw [S.glq.traj_congr e₀ fun j hj => hagree j hj]
        rfl
      -- optimality: prior + prefix cost is exactly `value a T`
      have hopt_split : S.priorPen a e₀ + (1 / 2) * S.glq.cost e₀ u T = S.value a T := by
        have hgCost_opt := S.gCost_optNoise a T
        unfold gCost at hgCost_opt
        exact hgCost_opt
      -- stage: adding the terminal quadratic form gives the claimed increment
      have hgCost_succ : S.gCost a e₀ u' (T + 1)
          = S.value a T + (1 / 2) * quadForm S.glq.Qs (S.optTerm a T) := by
        unfold gCost
        rw [hcost_split, hcost_prefix, hu'T_zero, hterminal]
        have hRu_zero : quadForm S.glq.Ru (0 : Fin m → ℝ) = 0 := by
          simp [quadForm]
        rw [hRu_zero]
        linarith
      linarith [hgCost_succ ▸ hval_le]
    rw [Finset.sum_range_succ]
    have hIH := value_le_sum_optTerm a T
    linarith

/-! ### C2 is necessary (patched argument, general coordinates) -/

/-- **The paper's aside** (`paper.tex:538–540`): C1 and ¬C2 force `C ≠ 0`.
Failure of C2 makes the antistable block `A₂` nonempty; `C = 0` would leave
every mode of it unobservable, contradicting C1. -/
theorem C_ne_zero_of_C1_not_C2 (hC1 : S.C1) (hnc2 : ¬ S.C2) : S.C ≠ 0 := by
  classical
  intro hC0
  -- stage: ¬C2 hands over ξ ≠ 0 in ker Σ₀ ∩ uuc, hence a nonempty antistable block
  have hnc2' : ¬ ∀ v : Fin n → ℝ, S.Sig0 *ᵥ v = 0 → v ∈ S.uucSub → v = 0 := hnc2
  push Not at hnc2'
  obtain ⟨ξ, _hξker, hξuuc, hξne⟩ := hnc2'
  have hne2 : Nonempty (Fin S.rk2) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hξstab : ξ ∈ S.stabilizableSub :=
      (S.mem_stabilizableSub_iff_inr ξ).mpr fun i => (hemp.false i).elim
    have hξ_self := hξuuc ξ hξstab
    exact hξne (dotProduct_self_eq_zero.mp hξ_self)
  haveI := hne2
  haveI : Nontrivial (Matrix (Fin S.rk2) (Fin S.rk2) ℂ) := by
    refine ⟨0, 1, fun h => ?_⟩
    obtain ⟨i⟩ := hne2
    have := congrFun (congrFun h i) i
    simp at this
  -- stage: pick an antistable eigenvalue μ of A₂
  obtain ⟨μ, hμroot⟩ := IsAlgClosed.exists_root
    (complexify S.stairA.toBlocks₂₂).charpoly (by
      rw [Matrix.charpoly_degree_eq_dim]
      exact_mod_cast (Fintype.card_pos (α := Fin S.rk2)).ne')
  have hμspec : μ ∈ spectrum ℂ (complexify S.stairA.toBlocks₂₂) :=
    Matrix.mem_spectrum_of_isRoot_charpoly hμroot
  have hμ1 : 1 ≤ ‖μ‖ := S.stairA₂_anti μ hμspec
  -- stage: an eigenvector `u` of A₂ᵀ, lifted through the staircase to an eigenvector of Aᵀ
  have hμT : μ ∈ spectrum ℂ (complexify S.stairA.toBlocks₂₂)ᵀ := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_transpose]
    exact hμroot
  have hμT' : μ ∈ spectrum ℂ (Matrix.toLin' (complexify S.stairA.toBlocks₂₂)ᵀ) := by
    rw [Matrix.spectrum_toLin']
    exact hμT
  obtain ⟨u, hu⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hμT').exists_hasEigenvector
  have hAu : (complexify S.stairA.toBlocks₂₂)ᵀ *ᵥ u = μ • u := by
    have h := hu.apply_eq_smul
    rwa [Matrix.toLin'_apply] at h
  have hune : u ≠ 0 := hu.2
  set z : (Fin S.rk1 ⊕ Fin S.rk2) → ℂ := Sum.elim 0 u with hz
  -- the (2,1) block of `stairA` vanishes, so `stairAᵀ` sends `(0, u)` to `μ · (0, u)`
  have hstair21_zero : ∀ (i : Fin S.rk2) (j : Fin S.rk1),
      S.stairA (Sum.inr i) (Sum.inl j) = 0 :=
    fun i j => S.stairA_inr_inl i j
  have hSz : (complexify S.stairA)ᵀ *ᵥ z = μ • z := by
    funext i
    cases i with
    | inl i =>
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hz,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, Pi.zero_apply,
        smul_zero, complexify_apply, mul_zero, Finset.sum_const_zero, add_zero,
        hstair21_zero, Complex.ofReal_zero, zero_mul]
    | inr i =>
      have h := congrFun hAu i
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.toBlocks₂₂,
        Matrix.of_apply, complexify_apply, Pi.smul_apply] at h
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hz,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, Pi.zero_apply,
        complexify_apply, mul_zero, Finset.sum_const_zero, zero_add]
      exact h
  set x : Fin n → ℂ := (complexify S.stairW)ᵀ *ᵥ z with hx
  have hAx : (complexify S.A)ᵀ *ᵥ x = μ • x := by
    rw [hx, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← S.stairA_c_comm,
      Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hSz, Matrix.mulVec_smul]
  have hxne : x ≠ 0 := by
    intro hx_zero
    have hWx_zero : complexify S.stairW *ᵥ x = 0 := by
      rw [hx_zero, Matrix.mulVec_zero]
    rw [hx, Matrix.mulVec_mulVec, ← complexify_transpose, ← complexify_mul,
      S.stairW_mul_transpose, complexify_one, Matrix.one_mulVec] at hWx_zero
    exact hune (funext fun i => by
      have := congrFun hWx_zero (Sum.inr i)
      simpa [hz] using this)
  -- stage: μ ∈ spec(Aᵀ) = spec(A); take an eigenvector `v` of A itself
  have hμA : μ ∈ spectrum ℂ (complexify S.A) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, ← Matrix.charpoly_transpose,
      ← Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact mem_spectrum_of_mulVec_eq_smul hxne hAx
  have hμA' : μ ∈ spectrum ℂ (Matrix.toLin' (complexify S.A)) := by
    rw [Matrix.spectrum_toLin']
    exact hμA
  obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hμA').exists_hasEigenvector
  have hAv : complexify S.A *ᵥ v = μ • v := by
    have h := hv.apply_eq_smul
    rwa [Matrix.toLin'_apply] at h
  -- stage: `C = 0` would make the mode unobservable, which C1 forbids
  have hCv : complexify S.C *ᵥ v = 0 := by
    rw [hC0, complexify_zero, Matrix.zero_mulVec]
  exact hv.2 (hC1 μ v hμ1 hAv hCv)

/-- **`eq:rhs-bound`** on the IOSS RHS. Given the paper's constants
`P` (IOSS Lyapunov), `c₁`, `c₂` (IOSS coefficients), `αQ`, `αR` (input/output
cost lower spectral bounds), `cr` (prior upper spectral bound), `lP` (`P` upper
spectral bound), and their aggregate `cV = max(lP·cr, c₁/αQ, c₂/αR)`, the
initial / input / measured-output energies along the optimum are dominated by
`lP·‖ξ‖² + 2·cV·S.value ξ T`: each of the three ratios is bounded by `cV`, and
the `cV`-scaled envelope reassembles as `2·cV · value` through the value split.
Extracted from `C2_of_isGAS` for readability. -/
private lemma rhs_bound_of_C2 (ξ : Fin n → ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ}
    {c₁ c₂ αQ αR cr lP cV : ℝ}
    (hlP : 0 ≤ lP) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hαQ : 0 < αQ) (hαR : 0 < αR)
    (hbP : ∀ x, quadForm P x ≤ lP * (x ⬝ᵥ x))
    (hbQ : ∀ w, αQ * (w ⬝ᵥ w) ≤ quadForm S.Qi w)
    (hbR : ∀ w, αR * (w ⬝ᵥ w) ≤ quadForm S.Ri w)
    (hbr : ∀ z, (S.Sig0 *ᵥ z) ⬝ᵥ (S.Sig0 *ᵥ z) ≤ cr * quadForm S.Sig0 z)
    (hcV : cV = max (lP * cr) (max (c₁ / αQ) (c₂ / αR)))
    (eT : ℕ → ℕ → Fin n → ℝ)
    (heT : ∀ T k, eT T k
      = S.glq.traj (S.optInit ξ T) (S.optNoise ξ T) k)
    (T : ℕ) :
    (1 / 2) * quadForm P (eT T 0)
      + c₁ * ∑ k ∈ Finset.range T,
          (S.optNoise ξ T k ⬝ᵥ S.optNoise ξ T k)
      + c₂ * ∑ k ∈ Finset.range T,
          ((S.C *ᵥ eT T k) ⬝ᵥ (S.C *ᵥ eT T k))
      ≤ lP * (ξ ⬝ᵥ ξ) + 2 * cV * S.value ξ T := by
  classical
  -- stage: initial-state energy — `eq:quadbound` on `V_io`,
  -- `‖x+y‖² ≤ 2(‖x‖²+‖y‖²)`, and `eq:rangebound` against the prior term
  -- `ℓ_x = ½‖·‖²_{Σ₀†}`
  have heT0 : eT T 0 = S.optInit ξ T := heT T 0
  have hinit : (1 / 2) * quadForm P (eT T 0)
      ≤ 2 * (lP * cr) * S.priorPen ξ (S.optInit ξ T)
        + lP * (ξ ⬝ᵥ ξ) := by
    rw [heT0]
    have hP_bound := hbP (S.optInit ξ T)
    have hsplit : S.optInit ξ T ⬝ᵥ S.optInit ξ T
        ≤ 2 * ((S.optInit ξ T - ξ) ⬝ᵥ (S.optInit ξ T - ξ))
          + 2 * (ξ ⬝ᵥ ξ) := by
      have := dot_add_le_two_mul (S.optInit ξ T - ξ) ξ
      rw [sub_add_cancel] at this
      exact this
    have hprior_bound : (S.optInit ξ T - ξ) ⬝ᵥ (S.optInit ξ T - ξ)
        ≤ cr * (2 * S.priorPen ξ (S.optInit ξ T)) := by
      obtain ⟨z, hz⟩ := (S.feasible_iff_range ξ _).mp
        (S.optInit_feasible ξ T)
      unfold priorPen
      rw [hz, quadForm_symmPinv_image S.hSig0]
      linarith [hbr z]
    have hlP_split := mul_le_mul_of_nonneg_left hsplit hlP
    have hlP_prior := mul_le_mul_of_nonneg_left hprior_bound hlP
    nlinarith
  -- stage: input energy against the input cost — `c₁ ⟨u,u⟩ ≤ (c₁/α_Q) · qF Qi u`
  have hin : c₁ * ∑ k ∈ Finset.range T,
      (S.optNoise ξ T k ⬝ᵥ S.optNoise ξ T k)
      ≤ (c₁ / αQ) * ∑ k ∈ Finset.range T,
          quadForm S.Qi (S.optNoise ξ T k) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hQ_stage := hbQ (S.optNoise ξ T k)
    rw [div_mul_eq_mul_div, le_div_iff₀ hαQ]
    nlinarith [dot_self_nonneg (S.optNoise ξ T k)]
  -- stage: measured-output energy against the measurement cost
  have hout : c₂ * ∑ k ∈ Finset.range T,
      ((S.C *ᵥ eT T k) ⬝ᵥ (S.C *ᵥ eT T k))
      ≤ (c₂ / αR) * ∑ k ∈ Finset.range T,
          quadForm S.Ri (S.C *ᵥ eT T k) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hR_stage := hbR (S.C *ᵥ eT T k)
    rw [div_mul_eq_mul_div, le_div_iff₀ hαR]
    nlinarith [dot_self_nonneg (S.C *ᵥ eT T k)]
  -- stage: the optimal cost splits into exactly these prior + stage costs
  have hvalue_split : S.priorPen ξ (S.optInit ξ T)
      + (1 / 2) * ∑ k ∈ Finset.range T,
          (quadForm S.Qi (S.optNoise ξ T k)
            + quadForm S.Ri (S.C *ᵥ eT T k))
      = S.value ξ T := by
    have hgCost_opt := S.gCost_optNoise ξ T
    unfold gCost at hgCost_opt
    rw [← hgCost_opt]
    congr 2
    unfold LQSystem.cost
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [S.quadForm_glq_Qs]
    have hRu_eq : quadForm S.glq.Ru (S.optNoise ξ T k)
        = quadForm S.Qi (S.optNoise ξ T k) := rfl
    rw [hRu_eq, heT T k, add_comm]
  have hprior_nn : (0:ℝ) ≤ S.priorPen ξ (S.optInit ξ T) :=
    S.priorPen_nonneg _ _
  have hQi_stage_nn : ∀ k ∈ Finset.range T, (0:ℝ)
      ≤ quadForm S.Qi (S.optNoise ξ T k) :=
    fun k _ => S.hQi.posSemidef.quadForm_nonneg _
  have hRi_stage_nn : ∀ k ∈ Finset.range T, (0:ℝ)
      ≤ quadForm S.Ri (S.C *ᵥ eT T k) :=
    fun k _ => S.hRi.posSemidef.quadForm_nonneg _
  -- stage: **cV dominates all three ratios** (`lP·cr`, `c₁/αQ`, `c₂/αR`), so
  -- each ratio·energy piece sits below the matching `cV`-scaled component of
  -- the value split, and the three combine into `2·cV·value`
  have hprior_le_cV : lP * cr ≤ cV := by
    rw [hcV]; exact le_max_left _ _
  have hQ_le_cV : c₁ / αQ ≤ cV := by
    rw [hcV]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hR_le_cV : c₂ / αR ≤ cV := by
    rw [hcV]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hvalue_cV : 2 * cV * S.priorPen ξ (S.optInit ξ T)
      + cV * ∑ k ∈ Finset.range T,
          quadForm S.Qi (S.optNoise ξ T k)
      + cV * ∑ k ∈ Finset.range T,
          quadForm S.Ri (S.C *ᵥ eT T k)
      = 2 * cV * S.value ξ T := by
    rw [← hvalue_split, Finset.sum_add_distrib]
    ring
  have hfold : 2 * (lP * cr) * S.priorPen ξ (S.optInit ξ T)
      + (c₁ / αQ) * ∑ k ∈ Finset.range T,
          quadForm S.Qi (S.optNoise ξ T k)
      + (c₂ / αR) * ∑ k ∈ Finset.range T,
          quadForm S.Ri (S.C *ᵥ eT T k)
      ≤ 2 * cV * S.value ξ T := by
    nlinarith [mul_le_mul_of_nonneg_right hprior_le_cV hprior_nn,
               mul_le_mul_of_nonneg_right hQ_le_cV
                 (Finset.sum_nonneg hQi_stage_nn),
               mul_le_mul_of_nonneg_right hR_le_cV
                 (Finset.sum_nonneg hRi_stage_nn),
               hvalue_cV]
  linarith

set_option maxHeartbeats 1600000 in
-- the spectral constants and the long Cesàro endgame make defeq checks pricier
/-- **C2 is necessary for GAS given C1** (general coordinates). -/
theorem C2_of_isGAS (hC1 : S.C1) (hgas : S.IsGAS) : S.C2 := by
  classical
  by_contra hnc2
  -- **the paper's witness**: ¬C2 hands over ξ ≠ 0 in ker Σ₀ ∩ uuc
  -- directly (`C2` IS the paper's intersection condition)
  obtain ⟨ξ, hξker, hξuuc, hξne⟩ : ∃ ξ : Fin n → ℝ,
      S.Sig0 *ᵥ ξ = 0 ∧ ξ ∈ S.uucSub ∧ ξ ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hnc2 fun v hv hvu => hno v hv hvu
  -- stage: read ξ in the orthonormal staircase frame (B13) as `ξ = Wᵀ(0, w)`,
  -- because ξ annihilates the stabilizable subspace, i.e. its stabilizable
  -- (inl) block vanishes; orthonormality gives |ξ|² = |w|²
  set w : Fin S.rk2 → ℝ := FIESystem.blk₂ (S.stairWinvᵀ *ᵥ ξ)
  have hξ : ξ = S.stairWᵀ *ᵥ Sum.elim (0 : Fin S.rk1 → ℝ) w := by
    have hinl : ∀ i, (S.stairWinvᵀ *ᵥ ξ) (Sum.inl i) = 0 := by
      intro i
      have hstab_basis :
          S.stairWinv *ᵥ Sum.elim (Pi.single i 1) (0 : Fin S.rk2 → ℝ)
            ∈ S.stabilizableSub := by
        rw [S.mem_stabilizableSub_iff_inr]
        intro j
        rw [Matrix.mulVec_mulVec, S.stairW_mul_stairWinv, Matrix.one_mulVec]
        rfl
      have hξ_annihilates := hξuuc _ hstab_basis
      rw [mulVec_dotProduct_eq] at hξ_annihilates
      simpa [dotProduct, Fintype.sum_sum_type, Pi.single_apply] using hξ_annihilates
    have hWinvT_ξ : S.stairWinvᵀ *ᵥ ξ = Sum.elim (0 : Fin S.rk1 → ℝ) w := by
      funext i
      cases i with
      | inl i => exact hinl i
      | inr i => rfl
    calc ξ = S.stairWᵀ *ᵥ (S.stairWinvᵀ *ᵥ ξ) := by
          rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
            S.stairWinv_mul_stairW, Matrix.transpose_one, Matrix.one_mulVec]
      _ = S.stairWᵀ *ᵥ Sum.elim 0 w := by rw [hWinvT_ξ]
  have hwne : w ≠ 0 := by
    intro hw_zero
    apply hξne
    rw [hξ, hw_zero]
    simp
  -- pairing: `⟨w, (Wx)₂⟩ = ⟨ξ, x⟩` for every `x` (Wᵀ pushes the second block out)
  have hpair : ∀ x : Fin n → ℝ,
      w ⬝ᵥ (fun i => (S.stairW *ᵥ x) (Sum.inr i)) = ξ ⬝ᵥ x := by
    intro x
    rw [hξ, mulVec_dotProduct_eq, Matrix.transpose_transpose]
    simp [dotProduct, Fintype.sum_sum_type]
  -- feasibility ⇒ ξ ⋅ (x̂(0|T) − ξ) = 0, so ξ ⋅ x̂(0|T) = |ξ|²
  have hpin : ∀ T, ξ ⬝ᵥ S.optInit ξ T = ξ ⬝ᵥ ξ := by
    intro T
    have hξ_feas : ξ ⬝ᵥ (S.optInit ξ T - ξ) = 0 :=
      S.optInit_feasible ξ T ξ hξker
    rw [dotProduct_sub] at hξ_feas
    linarith
  -- `⟨v, v⟩ > 0` whenever `v ≠ 0`, via `dotProduct_self_eq_zero`
  have hξξ : 0 < ξ ⬝ᵥ ξ :=
    (dot_self_nonneg ξ).lt_of_ne
      (fun hzero => hξne (dotProduct_self_eq_zero.mp hzero.symm))
  have hww : 0 < w ⬝ᵥ w :=
    (dot_self_nonneg w).lt_of_ne
      (fun hzero => hwne (dotProduct_self_eq_zero.mp hzero.symm))
  -- **B13 payoff**: the rows of `W` are orthonormal, so `|ξ|² = |w|²`
  have hξw : ξ ⬝ᵥ ξ = w ⬝ᵥ w := by
    have h := S.transposeW_elim_dot_self w
    rwa [← hξ] at h
  -- **`eq:pin`**: the antistable coordinates of every optimizer satisfy
  -- `|x̂₂(0|T)|₂ ≥ |ξ|₂` — the paper's constant `‖ξ‖²` exactly (B13)
  set c₀ := ξ ⬝ᵥ ξ with hc₀
  have hc₀pos : 0 < c₀ := hξξ
  have hlow : ∀ T, c₀
      ≤ norm₂ (FIESystem.blk₂ (S.stairW *ᵥ S.optInit ξ T)) ^ 2 := by
    intro T
    set x : Fin S.rk2 → ℝ :=
      FIESystem.blk₂ (S.stairW *ᵥ S.optInit ξ T) with hx
    have hx_coord : x = fun i => (S.stairW *ᵥ S.optInit ξ T) (Sum.inr i) := by
      funext i
      rw [hx]
      rfl
    -- pairing + pinning: `⟨w, x⟩ = ⟨ξ, x̂(0|T)⟩ = |ξ|²`
    have hwx : w ⬝ᵥ x = ξ ⬝ᵥ ξ := by
      rw [hx_coord, hpair, hpin]
    have hCS : (w ⬝ᵥ x) ^ 2 ≤ (w ⬝ᵥ w) * (x ⬝ᵥ x) := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w x
      simpa [dotProduct, sq] using this
    rw [hwx, ← hξw] at hCS
    -- Cauchy–Schwarz with `|w| = |ξ|` gives `|ξ|² ≤ |x|²`
    have hξ_le_x : ξ ⬝ᵥ ξ ≤ x ⬝ᵥ x :=
      le_of_mul_le_mul_left (by rw [← sq]; exact hCS) hξξ
    rw [hc₀, norm₂_sq]
    exact hξ_le_x
  -- linear growth of the value along full windows
  -- IOSS data along the optimal trajectories (`eq:iosssum` route)
  obtain ⟨P, a₁, a₂, a₃, c₁, c₂, hPD, ha₁, ha₂, ha₃, hc₁, hc₂,
    hbounds, hdiss⟩ := exists_ioss_lyapunov_euclid S.A S.C (-S.G) hC1
  -- **the paper's constants**: `λ̲(Q⁻¹)`, `λ̲(R⁻¹)`, `λ̄(Σ₀)`, `λ̄(P)`
  set αQ : ℝ := eigMinPos S.hQi
  have hαQ : 0 < αQ := eigMinPos_pos S.hQi
  have hbQ : ∀ w, αQ * (w ⬝ᵥ w) ≤ quadForm S.Qi w :=
    fun w => eigMinPos_mul_dotProduct_le_quadForm S.hQi w
  set αR : ℝ := eigMinPos S.hRi
  have hαR : 0 < αR := eigMinPos_pos S.hRi
  have hbR : ∀ w, αR * (w ⬝ᵥ w) ≤ quadForm S.Ri w :=
    fun w => eigMinPos_mul_dotProduct_le_quadForm S.hRi w
  set cr : ℝ := eigMax S.hSig0.1
  have hcr : 0 ≤ cr := eigMax_nonneg' S.hSig0
  have hbr : ∀ z, (S.Sig0 *ᵥ z) ⬝ᵥ (S.Sig0 *ᵥ z) ≤ cr * quadForm S.Sig0 z :=
    fun z => dotProduct_mulVec_le_eigMax_mul_quadForm S.hSig0 z
  set lP : ℝ := eigMax hPD.1
  have hlP : 0 ≤ lP := eigMax_nonneg' hPD.posSemidef
  have hbP : ∀ x, quadForm P x ≤ lP * (x ⬝ᵥ x) :=
    fun x => quadForm_le_eigMax_dotProduct hPD.1 x
  -- the constants are now opaque to `isDefEq` (their spectral definitions
  -- are recorded in the `set` equations)
  clear_value αQ αR cr lP
  -- `eq:gramian` on the paper's `A₂`, read off the orthonormal staircase (S3.3),
  -- in the paper's Euclidean norm, by the paper's Jordan-form proof (S4.12)
  obtain ⟨cB, hcB, hgram⟩ :=
    gramian_growth_jordan_norm₂ S.stairA.toBlocks₂₂ S.stairA₂_anti
  set eT : ℕ → ℕ → Fin n → ℝ := fun T k =>
    S.glq.traj (S.optInit ξ T) (S.optNoise ξ T) k
    with heT
  have hrec : ∀ T k, eT T (k + 1)
      = S.A *ᵥ eT T k + (-S.G) *ᵥ S.optNoise ξ T k := by
    intro T k
    rw [heT]
    simp only
    rw [LQSystem.traj_succ]
    rfl
  -- `eq:iosssum` along the optimum, in the paper's Euclidean norms
  have hsum : ∀ T, a₃ * ∑ k ∈ Finset.range T, (eT T k ⬝ᵥ eT T k)
      ≤ (1 / 2) * quadForm P (eT T 0)
        + c₁ * ∑ k ∈ Finset.range T,
            (S.optNoise ξ T k ⬝ᵥ S.optNoise ξ T k)
        + c₂ * ∑ k ∈ Finset.range T,
            ((S.C *ᵥ eT T k) ⬝ᵥ (S.C *ᵥ eT T k)) :=
    fun T => sum_dot_bound_of_ioss (V := fun x => (1 / 2) * quadForm P x)
      (fun x => mul_nonneg (by norm_num) (hPD.posSemidef.quadForm_nonneg x)) hdiss
      (eT T) (S.optNoise ξ T) (hrec T) T
  -- `eq:rhs-bound`: the right side is dominated by the optimal cost, with
  -- the paper's `c_ℓ = max{λ̄(P)λ̄(Σ₀), c₁/λ̲(Q⁻¹), c₂/λ̲(R⁻¹)}` (positive
  -- through its second entry)
  set cV : ℝ := max (lP * cr) (max (c₁ / αQ) (c₂ / αR)) with hcV
  have hcV0 : 0 < cV := by
    have hQ_ratio_pos : (0:ℝ) < c₁ / αQ := by positivity
    have hQ_ratio_le_cV := (le_max_left (c₁ / αQ) (c₂ / αR)).trans
      (le_max_right (lP * cr) (max (c₁ / αQ) (c₂ / αR)))
    rw [hcV]
    linarith
  have hrhs : ∀ T, (1 / 2) * quadForm P (eT T 0)
      + c₁ * ∑ k ∈ Finset.range T,
          (S.optNoise ξ T k ⬝ᵥ S.optNoise ξ T k)
      + c₂ * ∑ k ∈ Finset.range T, ((S.C *ᵥ eT T k) ⬝ᵥ (S.C *ᵥ eT T k))
      ≤ lP * (ξ ⬝ᵥ ξ) + 2 * cV * S.value ξ T := fun T =>
    S.rhs_bound_of_C2 ξ hlP hc₁ hc₂ hαQ hαR hbP hbQ hbR hbr hcV eT
      (fun _ _ => rfl) T
  -- `eq:lhs-bound`: the antistable coordinates force linear growth. With
  -- the orthonormal staircase, Parseval gives `|e|₂² ≥ ‖e₂‖∞²` directly
  -- (B13); no intertwiner constant at all.
  have hcoords : ∀ T k, FIESystem.blk₂ (S.stairW *ᵥ eT T k)
      = S.stairA.toBlocks₂₂ ^ k
        *ᵥ FIESystem.blk₂ (S.stairW *ᵥ S.optInit ξ T) := by
    intro T k
    rw [heT]
    simp only
    exact S.stairW_traj_inr _ _ k
  have hlhs : ∀ T : ℕ, 1 ≤ T →
      cB * T * c₀ ≤ ∑ k ∈ Finset.range T, (eT T k ⬝ᵥ eT T k) := by
    intro T hT
    have hgram_bound := hgram (FIESystem.blk₂ (S.stairW *ᵥ S.optInit ξ T)) T hT
    have hpin_bound := hlow T
    -- Parseval: `‖e₂(k)‖² ≤ ⟨e(k), e(k)⟩` for every stage
    have hstage_le : ∀ k, norm₂ (FIESystem.blk₂ (S.stairW *ᵥ eT T k)) ^ 2 ≤ eT T k ⬝ᵥ eT T k := by
      intro k
      rw [norm₂_sq, ← S.stairW_mulVec_dot_self (eT T k)]
      exact S.blk₂_dot_le _
    have hsum_stage_le : ∑ k ∈ Finset.range T,
        norm₂ (S.stairA.toBlocks₂₂ ^ k
          *ᵥ FIESystem.blk₂ (S.stairW *ᵥ S.optInit ξ T)) ^ 2
        ≤ ∑ k ∈ Finset.range T, (eT T k ⬝ᵥ eT T k) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← hcoords T k]
      exact hstage_le k
    -- amplify by the pinned lower bound `c₀ ≤ ‖e₂(0|T)‖²`
    have hamp : cB * T * c₀
        ≤ cB * T * norm₂ (FIESystem.blk₂ (S.stairW *ᵥ S.optInit ξ T)) ^ 2 := by
      have : (0:ℝ) ≤ cB * T := by positivity
      exact mul_le_mul_of_nonneg_left hpin_bound this
    linarith
  -- `eq:Vlinear`: the value grows at least linearly
  set β : ℝ := a₃ * cB * c₀ with hβ
  have hβ0 : 0 < β := by
    rw [hβ]
    positivity
  have hVlin : ∀ T : ℕ, 1 ≤ T →
      β * T ≤ lP * (ξ ⬝ᵥ ξ) + 2 * cV * S.value ξ T := by
    intro T hT
    have hIOSS := hsum T
    have hRHS := hrhs T
    have hLHS := hlhs T hT
    have hamp : a₃ * (cB * T * c₀)
        ≤ a₃ * ∑ k ∈ Finset.range T, (eT T k ⬝ᵥ eT T k) :=
      mul_le_mul_of_nonneg_left hLHS ha₃.le
    have hβT_eq : β * T = a₃ * (cB * T * c₀) := by
      rw [hβ]
      ring
    rw [hβT_eq]
    linarith
  -- `eq:Venergy` cap and the Cesàro contradiction — the paper's `eq:avgerr`
  -- on the Euclidean energies `‖x(k) − x̂(k)‖₂²`, which vanish termwise (GAS)
  obtain ⟨βKL, hβKL⟩ := hgas
  -- the paper's `c_y = ‖C‖²/(2λ̲(R))`, with `R = (R⁻¹)⁻¹` and `‖C‖` the
  -- Euclidean operator norm; positive because C1 ∧ ¬C2 force `C ≠ 0` (the
  -- paper's aside)
  have hC : S.C ≠ 0 := S.C_ne_zero_of_C1_not_C2 hC1 hnc2
  have hp : Nonempty (Fin p) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hC (Matrix.ext fun i _ => (hemp.false i).elim)
  haveI := hp
  set cy : ℝ := opNorm₂ S.C ^ 2 / (2 * eigMin (S.hRi.inv).1) with hcydef
  have hRmin : eigMin (S.hRi.inv).1 = (eigMax S.hRi.1)⁻¹ := eigMin_inv S.hRi
  have hRmax : 0 < eigMax S.hRi.1 := by
    obtain ⟨i⟩ := hp
    exact lt_of_lt_of_le (S.hRi.eigenvalues_pos i) (eigenvalue_le_eigMax S.hRi.1 i)
  have hcy : 0 < cy := by
    rw [hcydef, hRmin]
    exact div_pos (pow_pos (opNorm₂_pos_of_ne_zero hC) 2) (by positivity)
  have hyb : ∀ x, (1 / 2) * quadForm S.glq.Qs x ≤ cy * (x ⬝ᵥ x) := by
    intro x
    rw [S.quadForm_glq_Qs]
    have hR_bound := quadForm_le_eigMax_dotProduct S.hRi.1 (S.C *ᵥ x)
    have hC_bound := dotProduct_mulVec_self_le S.C x
    have hcy_rewrite : cy = (1 / 2) * eigMax S.hRi.1 * opNorm₂ S.C ^ 2 := by
      rw [hcydef, hRmin]
      field_simp
    rw [hcy_rewrite]
    nlinarith [hRmax.le]
  clear_value cy
  set F : ℕ → ℝ := fun k => S.optTerm ξ k ⬝ᵥ S.optTerm ξ k with hF
  have hF0 : Tendsto F atTop (nhds 0) := by
    -- GAS forces the terminal errors to zero in norm, hence in squared norm
    have hnorm_to_zero : Tendsto (fun k => norm₂ (S.optTerm ξ k)) atTop (nhds 0) :=
      squeeze_zero (fun k => norm₂_nonneg _) (fun k => hβKL k ξ)
        (βKL.tendsto_zero' (norm₂ ξ) (norm₂_nonneg _))
    have hsq_to_zero := hnorm_to_zero.pow 2
    simp only [norm₂_sq] at hsq_to_zero
    simpa [hF] using hsq_to_zero
  have hup : ∀ T, S.value ξ T ≤ cy * ∑ k ∈ Finset.range T, F k := by
    intro T
    refine le_trans (S.value_le_sum_optTerm ξ T) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    exact hyb (S.optTerm ξ k)
  have hces := hF0.cesaro
  set δ : ℝ := β / (2 * cV * cy) with hδ
  have hδ0 : 0 < δ := by
    rw [hδ]
    positivity
  have hξξ0 : (0:ℝ) ≤ ξ ⬝ᵥ ξ := dot_self_nonneg ξ
  set cA : ℝ := lP * (ξ ⬝ᵥ ξ) / (2 * cV * cy) with hcA
  have hcA0 : 0 ≤ cA := by
    rw [hcA]
    exact div_nonneg (mul_nonneg hlP hξξ0) (by positivity)
  have hδle : ∀ T : ℕ, 1 ≤ T →
      δ - cA / T ≤ (T:ℝ)⁻¹ • ∑ k ∈ Finset.range T, F k := by
    intro T hT
    have hTpos : (0:ℝ) < (T:ℝ) := by exact_mod_cast hT
    have hVlinT := hVlin T hT
    have hupT := hup T
    have hden : (0:ℝ) < 2 * cV * cy := by positivity
    -- combine `eq:Vlinear` with the measured-energy cap
    have hcombined : β * T ≤ lP * (ξ ⬝ᵥ ξ)
        + 2 * cV * (cy * ∑ k ∈ Finset.range T, F k) := by
      have := mul_le_mul_of_nonneg_left hupT (by positivity : (0:ℝ) ≤ 2 * cV)
      linarith
    rw [smul_eq_mul, hδ, hcA, inv_mul_eq_div, le_div_iff₀ hTpos]
    have hexp : (β / (2 * cV * cy) - lP * (ξ ⬝ᵥ ξ) / (2 * cV * cy) / T) * T
        = (β * T - lP * (ξ ⬝ᵥ ξ)) / (2 * cV * cy) := by
      field_simp
    rw [hexp, div_le_iff₀ hden]
    calc β * T - lP * (ξ ⬝ᵥ ξ)
        ≤ 2 * cV * (cy * ∑ k ∈ Finset.range T, F k) := by
          linarith
      _ = (∑ k ∈ Finset.range T, F k) * (2 * cV * cy) := by
          ring
  -- stage: the Cesàro average sits below `δ/2` while `δ - cA/T` sits above it
  have hces_small := hces.eventually_lt_const (by linarith : (0:ℝ) < δ / 2)
  have hcA_small : ∀ᶠ T : ℕ in atTop, cA / T < δ / 2 := by
    have hcA_to_zero : Tendsto (fun T : ℕ => cA / (T:ℝ)) atTop (nhds 0) :=
      Tendsto.div_atTop tendsto_const_nhds (tendsto_natCast_atTop_atTop (R := ℝ))
    exact hcA_to_zero.eventually_lt_const (by linarith)
  obtain ⟨T, hT⟩ := ((hces_small.and hcA_small).and (eventually_ge_atTop 1)).exists
  obtain ⟨⟨hces_lt, hcA_lt⟩, hT1⟩ := hT
  have hlower := hδle T hT1
  have hgap : δ - cA / T > δ / 2 := by linarith
  have hces_lt' : ((T:ℝ)⁻¹ • ∑ k ∈ Finset.range T, F k) < δ / 2 := hces_lt
  linarith
end GeneralSystem

end Estimation
