import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TVKF.LinearSystems.LQ
import TVKF.LinearSystems.Schur
import TVKF.LinearSystems.Detectability
import TVKF.LinearSystems.LQStability
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
/-!
# Uniform value bounds under stabilizability

The quantitative heart of `fact:lqr`: under stabilizability the Riccati
value iterates admit a uniform quadratic bound. The route is a
**polynomial spectral split**: Bezout projections built from the
stable/antistable factors of the characteristic polynomial separate the
state into a geometrically decaying part (Gelfand, applied to `M·Ps`)
and a part inside the reachable subspace (Hautus pairing), which a
minimum-energy control removes in `n` steps.
-/

namespace LinearSystems

open Matrix Polynomial Filter

open scoped Matrix.Norms.Operator

variable {d : ℕ}

/-- The stable factor of the characteristic polynomial. -/
noncomputable def stabPoly (M : Matrix (Fin d) (Fin d) ℂ) : Polynomial ℂ :=
  ((M.charpoly.roots.filter (fun μ => ‖μ‖ < 1)).map
    (fun μ => Polynomial.X - Polynomial.C μ)).prod

/-- The antistable factor of the characteristic polynomial. -/
noncomputable def antiPoly (M : Matrix (Fin d) (Fin d) ℂ) : Polynomial ℂ :=
  ((M.charpoly.roots.filter (fun μ => ¬ ‖μ‖ < 1)).map
    (fun μ => Polynomial.X - Polynomial.C μ)).prod

lemma stabPoly_mul_antiPoly (M : Matrix (Fin d) (Fin d) ℂ) :
    stabPoly M * antiPoly M = M.charpoly := by
  have hmonic := M.charpoly_monic
  have hsplits : M.charpoly.Splits := IsAlgClosed.splits M.charpoly
  have hcard : Multiset.card M.charpoly.roots = M.charpoly.natDegree :=
    Polynomial.splits_iff_card_roots.mp hsplits
  have hfactorization := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (p := M.charpoly) hcard
  rw [hmonic.leadingCoeff, Polynomial.C_1, one_mul] at hfactorization
  calc stabPoly M * antiPoly M
      = ((M.charpoly.roots.filter (fun μ => ‖μ‖ < 1)).map
          (fun μ => Polynomial.X - Polynomial.C μ)).prod
        * ((M.charpoly.roots.filter (fun μ => ¬ ‖μ‖ < 1)).map
          (fun μ => Polynomial.X - Polynomial.C μ)).prod := rfl
  _ = ((M.charpoly.roots.filter (fun μ => ‖μ‖ < 1)
        + M.charpoly.roots.filter (fun μ => ¬ ‖μ‖ < 1)).map
          (fun μ => Polynomial.X - Polynomial.C μ)).prod := by
      rw [Multiset.map_add, Multiset.prod_add]
  _ = M.charpoly := by
      rw [Multiset.filter_add_not]
      exact hfactorization

private lemma stabPoly_monic (M : Matrix (Fin d) (Fin d) ℂ) :
    (stabPoly M).Monic :=
  Polynomial.monic_multisetProd_X_sub_C _

/-- A root of a product of linear factors filtered by `p` satisfies `p`. -/
private lemma root_of_filtered_prod {p : ℂ → Prop} [DecidablePred p]
    {s : Multiset ℂ} {μ : ℂ}
    (h : (((s.filter p).map
      (fun ν => Polynomial.X - Polynomial.C ν)).prod).IsRoot μ) :
    p μ := by
  rw [Polynomial.IsRoot.def, Polynomial.eval_multiset_prod] at h
  have hprod_zero := Multiset.prod_eq_zero_iff.mp h
  rw [Multiset.map_map, Multiset.mem_map] at hprod_zero
  obtain ⟨ν, hν, heval_zero⟩ := hprod_zero
  have hroot_eq : μ = ν := by
    have hlinear_factor_zero :
        Polynomial.eval μ (Polynomial.X - Polynomial.C ν) = 0 := by
      simpa using heval_zero
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at hlinear_factor_zero
    exact hlinear_factor_zero
  exact hroot_eq ▸ (Multiset.mem_filter.mp hν).2

lemma stabPoly_root_lt {M : Matrix (Fin d) (Fin d) ℂ} {μ : ℂ}
    (h : (stabPoly M).IsRoot μ) : ‖μ‖ < 1 := by
  unfold stabPoly at h
  exact root_of_filtered_prod h

lemma antiPoly_root_ge {M : Matrix (Fin d) (Fin d) ℂ} {μ : ℂ}
    (h : (antiPoly M).IsRoot μ) : ¬ ‖μ‖ < 1 := by
  unfold antiPoly at h
  exact root_of_filtered_prod h

/-- The stable and antistable factors are coprime. -/
lemma isCoprime_stabPoly_antiPoly (M : Matrix (Fin d) (Fin d) ℂ) :
    IsCoprime (stabPoly M) (antiPoly M) := by
  by_contra hnc
  have hgu : ¬ IsUnit (EuclideanDomain.gcd (stabPoly M) (antiPoly M)) :=
    fun h => hnc (EuclideanDomain.gcd_isUnit_iff.mp h)
  set g := EuclideanDomain.gcd (stabPoly M) (antiPoly M)
  have hgs : g ∣ stabPoly M := EuclideanDomain.gcd_dvd_left _ _
  have hga : g ∣ antiPoly M := EuclideanDomain.gcd_dvd_right _ _
  have hg0 : g ≠ 0 := by
    intro h0
    have hstab_zero : stabPoly M = 0 := by
      have hzero_dvd := hgs
      rw [h0] at hzero_dvd
      exact zero_dvd_iff.mp hzero_dvd
    exact (stabPoly_monic M).ne_zero hstab_zero
  have hdeg : 0 < g.degree := by
    rcases le_or_gt g.degree 0 with h | h
    · exfalso
      have hgc : g = Polynomial.C (g.coeff 0) :=
        Polynomial.eq_C_of_degree_le_zero h
      have ha : g.coeff 0 ≠ 0 := by
        intro h0
        exact hg0 (by rw [hgc, h0, Polynomial.C_0])
      refine hgu ?_
      rw [hgc]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha)
    · exact h
  obtain ⟨z, hz⟩ := Complex.exists_root hdeg
  have hz1 : (stabPoly M).IsRoot z := by
    obtain ⟨q, hq⟩ := hgs
    rw [Polynomial.IsRoot.def, hq, Polynomial.eval_mul, hz, zero_mul]
  have hz2 : (antiPoly M).IsRoot z := by
    obtain ⟨q, hq⟩ := hga
    rw [Polynomial.IsRoot.def, hq, Polynomial.eval_mul, hz, zero_mul]
  exact antiPoly_root_ge hz2 (stabPoly_root_lt hz1)

/-- Polynomial calculus on an eigenvector. -/
lemma aeval_mulVec_eigenvector {M : Matrix (Fin d) (Fin d) ℂ} {μ : ℂ}
    {w : Fin d → ℂ} (hw : M *ᵥ w = μ • w) (p : Polynomial ℂ) :
    Polynomial.aeval M p *ᵥ w = Polynomial.eval μ p • w := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Matrix.add_mulVec, hp, hq, Polynomial.eval_add,
      add_smul]
  | monomial n a =>
    have hpow : ∀ k : ℕ, M ^ k *ᵥ w = μ ^ k • w := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
          hw, smul_smul, ← pow_succ]
    have hscalar_matrix_action : (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ)) a *ᵥ w
        = a • w := by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial,
      ← Matrix.mulVec_mulVec, hpow, Matrix.mulVec_smul, hscalar_matrix_action, smul_smul]
    congr 1
    ring

/-- Powers commute with a matrix that commutes with the base. -/
private lemma pow_mul_comm_of_mul_comm {A B : Matrix (Fin d) (Fin d) ℂ}
    (hcomm : A * B = B * A) (k : ℕ) : A ^ k * B = B * A ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc A ^ (k + 1) * B = A * (A ^ k * B) := by
          rw [pow_succ']; simp only [Matrix.mul_assoc]
    _ = A * (B * A ^ k) := by rw [ih]
    _ = (A * B) * A ^ k := by simp only [Matrix.mul_assoc]
    _ = (B * A) * A ^ k := by rw [hcomm]
    _ = B * A ^ (k + 1) := by rw [pow_succ']; simp only [Matrix.mul_assoc]

/-- A scalar acting on a nonzero vector by zero must itself be zero. -/
private lemma eq_zero_of_smul_vec_eq_zero {c : ℂ} {w : Fin d → ℂ}
    (hsmul : c • w = 0) (hne : w ≠ 0) : c = 0 := by
  by_contra hc
  exact hne (by simpa [smul_smul, inv_mul_cancel₀ hc] using congrArg (c⁻¹ • ·) hsmul)

/-- **The Bezout spectral split**: idempotent commuting projections with
a geometrically decaying stable part and a `χₐ`-annihilated antistable
part. -/
private theorem exists_stable_split (M : Matrix (Fin d) (Fin d) ℂ) :
    ∃ (Ps Pa : Matrix (Fin d) (Fin d) ℂ) (c ρ : ℝ),
      0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
      Ps + Pa = 1 ∧
      M * Pa = Pa * M ∧ Pa * Pa = Pa ∧
      Polynomial.aeval M (antiPoly M) * Pa = 0 ∧
      (∀ (k : ℕ) (x : Fin d → ℂ),
        ‖M ^ k *ᵥ (Ps *ᵥ x)‖ ≤ c * ρ ^ k * ‖x‖) := by
  classical
  obtain ⟨u, v, huv⟩ := isCoprime_stabPoly_antiPoly M
  set Ps := Polynomial.aeval M (v * antiPoly M) with hPs
  set Pa := Polynomial.aeval M (u * stabPoly M) with hPa
  -- basic algebra of the projections
  have hsum : Ps + Pa = 1 := by
    rw [hPs, hPa, ← map_add, add_comm (v * antiPoly M) (u * stabPoly M),
      huv, map_one]
  have hcomm : ∀ p : Polynomial ℂ,
      M * Polynomial.aeval M p = Polynomial.aeval M p * M := by
    intro p
    have hM_aeval : M * Polynomial.aeval M p
        = Polynomial.aeval M (Polynomial.X * p) := by
      rw [map_mul, Polynomial.aeval_X]
    have haeval_M : Polynomial.aeval M p * M
        = Polynomial.aeval M (p * Polynomial.X) := by
      rw [map_mul, Polynomial.aeval_X]
    rw [hM_aeval, haeval_M, mul_comm p Polynomial.X]
  have hchar0 : Polynomial.aeval M M.charpoly = 0 :=
    Matrix.aeval_self_charpoly M
  have hPsPa : Ps * Pa = 0 := by
    rw [hPs, hPa, ← map_mul,
      show v * antiPoly M * (u * stabPoly M)
        = v * u * (stabPoly M * antiPoly M) from by ring,
      stabPoly_mul_antiPoly, map_mul, hchar0, mul_zero]
  have hPaPs : Pa * Ps = 0 := by
    rw [hPs, hPa, ← map_mul,
      show u * stabPoly M * (v * antiPoly M)
        = u * v * (stabPoly M * antiPoly M) from by ring,
      stabPoly_mul_antiPoly, map_mul, hchar0, mul_zero]
  have hPa2 : Pa * Pa = Pa := by
    have hprojection_sum : Pa * (Ps + Pa) = Pa := by rw [hsum, Matrix.mul_one]
    rw [Matrix.mul_add, hPaPs, zero_add] at hprojection_sum
    exact hprojection_sum
  have hPaM : M * Pa = Pa * M := hcomm _
  have hPaAnti : Polynomial.aeval M (antiPoly M) * Pa = 0 := by
    rw [hPa, ← map_mul,
      show antiPoly M * (u * stabPoly M)
        = u * (stabPoly M * antiPoly M) from by ring,
      stabPoly_mul_antiPoly, map_mul, hchar0, mul_zero]
  have hPsStab : Polynomial.aeval M (stabPoly M) * Ps = 0 := by
    rw [hPs, ← map_mul,
      show stabPoly M * (v * antiPoly M)
        = v * (stabPoly M * antiPoly M) from by ring,
      stabPoly_mul_antiPoly, map_mul, hchar0, mul_zero]
  -- the stable closed part has spectrum in the open disc
  have hspec : ∀ μ ∈ spectrum ℂ (M * Ps), ‖μ‖ < 1 := by
    intro μ hμ
    rcases eq_or_ne μ 0 with h0 | hne
    · rw [h0, norm_zero]
      norm_num
    have hspec' : μ ∈ spectrum ℂ (Matrix.toLin' (M * Ps)) := by
      rw [Matrix.spectrum_toLin']
      exact hμ
    obtain ⟨w, hw⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr
      hspec').exists_hasEigenvector
    have hMPsw : (M * Ps) *ᵥ w = μ • w := by
      have heigenvector := hw.apply_eq_smul
      rwa [Matrix.toLin'_apply] at heigenvector
    -- the stable factor annihilates `M * Ps`
    have hstabMPs : Polynomial.aeval M (stabPoly M) * (M * Ps) = 0 := by
      calc Polynomial.aeval M (stabPoly M) * (M * Ps)
          = Polynomial.aeval M (stabPoly M) * M * Ps := by
            rw [Matrix.mul_assoc]
      _ = M * Polynomial.aeval M (stabPoly M) * Ps := by
            rw [hcomm]
      _ = M * (Polynomial.aeval M (stabPoly M) * Ps) := by
            rw [Matrix.mul_assoc]
      _ = 0 := by rw [hPsStab, Matrix.mul_zero]
    have hstabw : Polynomial.aeval M (stabPoly M) *ᵥ w = 0 := by
      have hannihilated_eigenvector : Polynomial.aeval M (stabPoly M) *ᵥ ((M * Ps) *ᵥ w)
          = 0 := by
        rw [Matrix.mulVec_mulVec, hstabMPs, Matrix.zero_mulVec]
      rw [hMPsw, Matrix.mulVec_smul] at hannihilated_eigenvector
      have hscaled := congrArg (fun z => μ⁻¹ • z) hannihilated_eigenvector
      simpa [smul_smul, inv_mul_cancel₀ hne] using hscaled
    -- hence the eigenvector is genuinely stable
    have hPaw : Pa *ᵥ w = 0 := by
      rw [hPa, map_mul, ← Matrix.mulVec_mulVec, hstabw,
        Matrix.mulVec_zero]
    have hPsw : Ps *ᵥ w = w := by
      have hsplit_w : (Ps + Pa) *ᵥ w = w := by
        rw [hsum, Matrix.one_mulVec]
      rw [Matrix.add_mulVec, hPaw, add_zero] at hsplit_w
      exact hsplit_w
    have hMw : M *ᵥ w = μ • w := by
      have hclosed_action : (M * Ps) *ᵥ w = M *ᵥ (Ps *ᵥ w) :=
        (Matrix.mulVec_mulVec _ _ _).symm
      rw [hPsw] at hclosed_action
      rw [← hclosed_action, hMPsw]
    have heval_smul_zero : Polynomial.eval μ (stabPoly M) • w = 0 := by
      rw [← aeval_mulVec_eigenvector hMw, hstabw]
    have hzero : Polynomial.eval μ (stabPoly M) = 0 :=
      eq_zero_of_smul_vec_eq_zero heval_smul_zero hw.2
    exact stabPoly_root_lt hzero
  obtain ⟨c, ρ, hc, hρ0, hρ1, hdecay⟩ :=
    exists_pow_norm_le_of_spectrum_lt_one hspec
  -- convert the closed-loop decay to open powers against `Ps`
  have hPs2 : Ps * Ps = Ps := by
    have hprojection_sum : Ps * (Ps + Pa) = Ps := by rw [hsum, Matrix.mul_one]
    rw [Matrix.mul_add, hPsPa, add_zero] at hprojection_sum
    exact hprojection_sum
  have hPsM : M * Ps = Ps * M := hcomm _
  have hMkPs : ∀ k : ℕ, Ps * M ^ k = M ^ k * Ps :=
    fun k => (pow_mul_comm_of_mul_comm hPsM k).symm
  have hpowPs : ∀ k : ℕ, M ^ k * Ps = (M * Ps) ^ k * Ps := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : (M * Ps) ^ (k + 1) * Ps = M ^ (k + 1) * Ps := by
        calc (M * Ps) ^ (k + 1) * Ps
            = (M * Ps) * ((M * Ps) ^ k * Ps) := by
              rw [pow_succ']
              simp only [Matrix.mul_assoc]
        _ = (M * Ps) * (M ^ k * Ps) := by rw [ih]
        _ = M * (Ps * M ^ k) * Ps := by simp only [Matrix.mul_assoc]
        _ = M * (M ^ k * Ps) * Ps := by rw [hMkPs k]
        _ = M ^ (k + 1) * (Ps * Ps) := by
            rw [pow_succ']
            simp only [Matrix.mul_assoc]
        _ = M ^ (k + 1) * Ps := by rw [hPs2]
      exact hstep.symm
  refine ⟨Ps, Pa, c * (‖Ps‖ + 1), ρ, ?_, hρ0, hρ1, hsum, hPaM, hPa2,
    hPaAnti, ?_⟩
  · have := norm_nonneg Ps
    positivity
  intro k x
  have hclosed_power : M ^ k *ᵥ (Ps *ᵥ x) = (M * Ps) ^ k *ᵥ (Ps *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hpowPs k]
  rw [hclosed_power]
  have hmulVec_bound : ‖(M * Ps) ^ k *ᵥ (Ps *ᵥ x)‖
      ≤ ‖(M * Ps) ^ k‖ * ‖Ps *ᵥ x‖ := Matrix.linfty_opNorm_mulVec _ _
  have hprojection_bound : ‖Ps *ᵥ x‖ ≤ ‖Ps‖ * ‖x‖ := Matrix.linfty_opNorm_mulVec _ _
  have hpower_decay := hdecay k
  have hrho_power_nonneg : (0 : ℝ) ≤ ρ ^ k := pow_nonneg hρ0.le k
  have hprojection_norm_nonneg := norm_nonneg Ps
  have hxnorm_nonneg := norm_nonneg x
  have hpower_norm_nonneg := norm_nonneg ((M * Ps) ^ k)
  calc ‖(M * Ps) ^ k *ᵥ (Ps *ᵥ x)‖
      ≤ ‖(M * Ps) ^ k‖ * ‖Ps *ᵥ x‖ := hmulVec_bound
  _ ≤ (c * ρ ^ k) * (‖Ps‖ * ‖x‖) := by
      refine mul_le_mul hpower_decay hprojection_bound (norm_nonneg _) ?_
      positivity
  _ ≤ c * (‖Ps‖ + 1) * ρ ^ k * ‖x‖ := by nlinarith
  
/-! ### The antistable part is reachable (Hautus pairing) -/

lemma aeval_transpose (M : Matrix (Fin d) (Fin d) ℂ) (p : Polynomial ℂ) :
    (Polynomial.aeval M p)ᵀ = Polynomial.aeval Mᵀ p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.transpose_add, hp, hq, map_add]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul,
      Matrix.transpose_smul, Matrix.transpose_pow]

private lemma mulVec_dot {k l : ℕ} (A : Matrix (Fin k) (Fin l) ℂ)
    (x : Fin l → ℂ) (y : Fin k → ℂ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]
  congr 1
  rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]

variable {m' : ℕ}

/-- The `d`-step reachability map. -/
private noncomputable def reachMap (M : Matrix (Fin d) (Fin d) ℂ)
    (Bc : Matrix (Fin d) (Fin m') ℂ) :
    (Fin d → Fin m' → ℂ) →ₗ[ℂ] (Fin d → ℂ) where
  toFun := fun us => ∑ j : Fin d, (M ^ (j : ℕ) * Bc) *ᵥ us j
  map_add' := fun us vs => by
    simp only [Pi.add_apply, Matrix.mulVec_add]
    rw [Finset.sum_add_distrib]
  map_smul' := fun c us => by
    simp only [Pi.smul_apply, Matrix.mulVec_smul, RingHom.id_apply]
    rw [Finset.smul_sum]

/-- **The antistable projection lands in the reachable space** — the
quantitative content of Hautus stabilizability, extracted by duality:
a functional killing the reachable space extends, through the
Cayley–Hamilton closure and the surjectivity of the antistable factor
on the annihilator, to one that must vanish on the antistable range. -/
private theorem antistable_mem_reach {M : Matrix (Fin d) (Fin d) ℂ}
    {Bc : Matrix (Fin d) (Fin m') ℂ}
    (hstab : IsDetectable Mᵀ Bcᵀ)
    {Pa : Matrix (Fin d) (Fin d) ℂ}
    (hPaAnti : Polynomial.aeval M (antiPoly M) * Pa = 0)
    (x : Fin d → ℂ) :
    Pa *ᵥ x ∈ LinearMap.range (reachMap M Bc) := by
  classical
  by_contra hnot
  obtain ⟨f, hfx, hker⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  -- realize the functional as a pairing vector
  set φ : Fin d → ℂ := fun i => f (fun j => if i = j then 1 else 0)
    with hφ
  have hfeq : ∀ y : Fin d → ℂ, f y = y ⬝ᵥ φ := by
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ f y]
    simp only [dotProduct, hφ, smul_eq_mul]
  -- the annihilation of the reachable space, componentwise
  have hann : ∀ j : Fin d, Bcᵀ *ᵥ (Mᵀ ^ (j : ℕ) *ᵥ φ) = 0 := by
    intro j
    funext l
    set us : Fin d → Fin m' → ℂ := Pi.single j (Pi.single l 1)
      with hus
    have hsingle_reach : reachMap M Bc us = (M ^ (j : ℕ) * Bc) *ᵥ Pi.single l 1 := by
      change (∑ i : Fin d, (M ^ (i : ℕ) * Bc) *ᵥ us i) = _
      rw [Finset.sum_eq_single j]
      · rw [hus, Pi.single_eq_same]
      · intro i _ hij
        rw [hus, Pi.single_eq_of_ne hij, Matrix.mulVec_zero]
      · intro h
        exact absurd (Finset.mem_univ j) h
    have hfunctional_zero : f (reachMap M Bc us) = 0 := by
      have hreachable : reachMap M Bc us ∈ LinearMap.range (reachMap M Bc) :=
        LinearMap.mem_range_self _ _
      have himage_zero := hker ▸ Submodule.mem_map_of_mem
        (p := LinearMap.range (reachMap M Bc)) (f := f) hreachable
      simpa using himage_zero
    rw [hsingle_reach, hfeq] at hfunctional_zero
    have hpairing_component : ((M ^ (j : ℕ) * Bc) *ᵥ Pi.single l 1) ⬝ᵥ φ
        = (Bcᵀ *ᵥ (Mᵀ ^ (j : ℕ) *ᵥ φ)) l := by
      rw [mulVec_dot, Matrix.transpose_mul, Matrix.transpose_pow,
        ← Matrix.mulVec_mulVec]
      simp [dotProduct, Pi.single_apply]
    rw [hpairing_component] at hfunctional_zero
    have hzero_component : (0 : Fin m' → ℂ) l = 0 := rfl
    rw [hzero_component]
    exact hfunctional_zero
  -- the Cayley–Hamilton closure: the annihilator is `Mᵀ`-invariant
  set W : Submodule ℂ (Fin d → ℂ) :=
    { carrier := {ψ | ∀ j : Fin d, Bcᵀ *ᵥ (Mᵀ ^ (j : ℕ) *ᵥ ψ) = 0}
      add_mem' := fun ha hb => by
        intro j
        rw [Matrix.mulVec_add, Matrix.mulVec_add, ha j, hb j, add_zero]
      zero_mem' := by
        intro j
        rw [Matrix.mulVec_zero, Matrix.mulVec_zero]
      smul_mem' := fun c ψ hψ => by
        intro j
        rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hψ j, smul_zero] }
    with hW
  have hφW : φ ∈ W := hann
  -- powers beyond `d` stay annihilated, via Cayley–Hamilton
  have hCH : ∀ ψ ∈ W, Bcᵀ *ᵥ (Mᵀ ^ d *ᵥ ψ) = 0 := by
    intro ψ hψ
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · subst hd0
      funext l
      simp [Matrix.mulVec, dotProduct]
    -- `X^d - charpoly` has degree `< d`
    set q : Polynomial ℂ := Polynomial.X ^ d - Mᵀ.charpoly with hq
    have hMd : Mᵀ ^ d = Polynomial.aeval Mᵀ q := by
      rw [hq, map_sub, Matrix.aeval_self_charpoly, sub_zero,
        map_pow, Polynomial.aeval_X]
    have hdegq : q.natDegree < d := by
      have hmon := Mᵀ.charpoly_monic
      have hdeg : Mᵀ.charpoly.natDegree = d := by
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      rcases eq_or_ne q 0 with h0 | h0
      · rw [h0]
        simpa using hd0
      have hdegree_drop : q.degree < (Polynomial.X ^ d : Polynomial ℂ).degree := by
        rw [hq]
        refine Polynomial.degree_sub_lt ?_
          (pow_ne_zero d Polynomial.X_ne_zero) ?_
        · rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree
            hmon.ne_zero, hdeg]
        · rw [Polynomial.leadingCoeff_X_pow, hmon.leadingCoeff]
      have hdegree_lt_d : q.degree < (d : ℕ) := by
        rwa [Polynomial.degree_X_pow] at hdegree_drop
      exact Polynomial.natDegree_lt_iff_degree_lt h0 |>.mpr
        (by exact_mod_cast hdegree_lt_d)
    -- expand `aeval q` into low powers
    have hexp := Polynomial.aeval_eq_sum_range (R := ℂ)
      (S := Matrix (Fin d) (Fin d) ℂ) (x := Mᵀ) (p := q)
    have hsum : Polynomial.aeval Mᵀ q *ᵥ ψ
        = ∑ i ∈ Finset.range (q.natDegree + 1),
          q.coeff i • (Mᵀ ^ i *ᵥ ψ) := by
      rw [hexp, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.smul_mulVec]
    rw [hMd, hsum, Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hid : i < d := by
      have := Finset.mem_range.mp hi
      omega
    rw [Matrix.mulVec_smul, hψ ⟨i, hid⟩, smul_zero]
  have hWinv : ∀ ψ ∈ W, Mᵀ *ᵥ ψ ∈ W := by
    intro ψ hψ j
    have hpower_succ : Mᵀ ^ (j : ℕ) *ᵥ (Mᵀ *ᵥ ψ) = Mᵀ ^ ((j : ℕ) + 1) *ᵥ ψ := by
      rw [Matrix.mulVec_mulVec, ← pow_succ]
    change Bcᵀ *ᵥ (Mᵀ ^ (j : ℕ) *ᵥ (Mᵀ *ᵥ ψ)) = 0
    rw [hpower_succ]
    rcases Nat.lt_or_ge ((j : ℕ) + 1) d with hj | hj
    · exact hψ ⟨(j : ℕ) + 1, hj⟩
    · have hjd : (j : ℕ) + 1 = d := by omega
      rw [hjd]
      exact hCH ψ hψ
  -- the antistable factor acts bijectively on the annihilator
  have hWaeval : ∀ ψ ∈ W, Polynomial.aeval Mᵀ (antiPoly M) *ᵥ ψ ∈ W := by
    intro ψ hψ
    -- polynomial in `Mᵀ` preserves the invariant subspace
    have hgen : ∀ p : Polynomial ℂ, Polynomial.aeval Mᵀ p *ᵥ ψ ∈ W := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add, Matrix.add_mulVec]
        exact W.add_mem hp hq
      | monomial n a =>
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
          Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec]
        refine W.smul_mem a ?_
        induction n with
        | zero =>
          simpa using hψ
        | succ n ihn =>
          rw [pow_succ', ← Matrix.mulVec_mulVec]
          exact hWinv _ ihn
    exact hgen _
  -- injectivity of the antistable factor on the annihilator
  have hinj : ∀ w ∈ W, Polynomial.aeval Mᵀ (antiPoly M) *ᵥ w = 0
      → w = 0 := by
    intro w hwW hw0
    by_contra hwne
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · exact hwne (funext fun l => absurd l.2 (by omega))
    set K : Submodule ℂ (Fin d → ℂ) := W ⊓ LinearMap.ker
      ((Polynomial.aeval Mᵀ (antiPoly M)).mulVecLin) with hK
    have hwK : w ∈ K := by
      refine Submodule.mem_inf.mpr ⟨hwW, LinearMap.mem_ker.mpr ?_⟩
      rw [Matrix.mulVecLin_apply]
      exact hw0
    haveI hKnt : Nontrivial K := by
      refine ⟨⟨⟨w, hwK⟩, 0, ?_⟩⟩
      intro h
      exact hwne (congrArg Subtype.val h)
    have hKinv : ∀ z ∈ K, Mᵀ *ᵥ z ∈ K := by
      intro z hzK
      obtain ⟨hz1, hz2m⟩ := Submodule.mem_inf.mp hzK
      have hz2 : Polynomial.aeval Mᵀ (antiPoly M) *ᵥ z = 0 := by
        have hkernel_eq := LinearMap.mem_ker.mp hz2m
        rwa [Matrix.mulVecLin_apply] at hkernel_eq
      refine Submodule.mem_inf.mpr ⟨hWinv z hz1,
        LinearMap.mem_ker.mpr ?_⟩
      rw [Matrix.mulVecLin_apply]
      have hcommT : Polynomial.aeval Mᵀ (antiPoly M) * Mᵀ
          = Mᵀ * Polynomial.aeval Mᵀ (antiPoly M) := by
        rw [show Polynomial.aeval Mᵀ (antiPoly M) * Mᵀ
            = Polynomial.aeval Mᵀ (antiPoly M * Polynomial.X) from by
          rw [map_mul, Polynomial.aeval_X],
          show Mᵀ * Polynomial.aeval Mᵀ (antiPoly M)
            = Polynomial.aeval Mᵀ (Polynomial.X * antiPoly M) from by
          rw [map_mul, Polynomial.aeval_X],
          mul_comm (antiPoly M) Polynomial.X]
      rw [Matrix.mulVec_mulVec, hcommT, ← Matrix.mulVec_mulVec, hz2,
        Matrix.mulVec_zero]
    set g : K →ₗ[ℂ] K := (Matrix.mulVecLin Mᵀ).restrict
      (fun z hz => by
        rw [Matrix.mulVecLin_apply]
        exact hKinv z hz) with hg
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue g
    obtain ⟨z, hz⟩ := hμ.exists_hasEigenvector
    have hzval : Mᵀ *ᵥ (z : Fin d → ℂ) = μ • (z : Fin d → ℂ) := by
      have heigenvector := hz.apply_eq_smul
      have heigenvector_val := congrArg Subtype.val heigenvector
      rw [hg] at heigenvector_val
      simpa only [LinearMap.restrict_apply, Matrix.mulVecLin_apply,
        SetLike.val_smul] using heigenvector_val
    have hzne : (z : Fin d → ℂ) ≠ 0 := by
      intro h0
      exact hz.2 (Subtype.ext h0)
    have hBz : Bcᵀ *ᵥ (z : Fin d → ℂ) = 0 := by
      obtain ⟨hz1, _⟩ := Submodule.mem_inf.mp z.2
      have hzero_power := hz1 ⟨0, hd0⟩
      simpa using hzero_power
    have hμroot : Polynomial.eval μ (antiPoly M) = 0 := by
      have hannihilated : Polynomial.aeval Mᵀ (antiPoly M)
          *ᵥ (z : Fin d → ℂ) = 0 := by
        obtain ⟨_, hz2m⟩ := Submodule.mem_inf.mp z.2
        have hkernel_eq := LinearMap.mem_ker.mp hz2m
        rwa [Matrix.mulVecLin_apply] at hkernel_eq
      rw [aeval_mulVec_eigenvector hzval] at hannihilated
      exact eq_zero_of_smul_vec_eq_zero hannihilated hzne
    have hμge : (1:ℝ) ≤ ‖μ‖ := not_lt.mp (antiPoly_root_ge hμroot)
    exact hzne (hstab μ (z : Fin d → ℂ) hμge hzval hBz)
  -- surjectivity of the antistable factor on the annihilator
  have hWmap : ∀ ψ ∈ W,
      ((Polynomial.aeval Mᵀ (antiPoly M)).mulVecLin) ψ ∈ W := by
    intro ψ hψ
    rw [Matrix.mulVecLin_apply]
    exact hWaeval ψ hψ
  set gW : W →ₗ[ℂ] W :=
    ((Polynomial.aeval Mᵀ (antiPoly M)).mulVecLin).restrict hWmap
    with hgW
  have hgWinj : Function.Injective gW := by
    intro a b hab
    have hdifference_annihilated : Polynomial.aeval Mᵀ (antiPoly M) *ᵥ ((a : Fin d → ℂ)
        - (b : Fin d → ℂ)) = 0 := by
      have hvalues_equal := congrArg Subtype.val hab
      simp only [hgW, LinearMap.restrict_apply,
        Matrix.mulVecLin_apply] at hvalues_equal
      rw [Matrix.mulVec_sub, hvalues_equal, sub_self]
    have hdifference_zero : (a : Fin d → ℂ) - (b : Fin d → ℂ) = 0 :=
      hinj _ (W.sub_mem a.2 b.2) hdifference_annihilated
    exact Subtype.ext (sub_eq_zero.mp hdifference_zero)
  have hgWsurj : Function.Surjective gW :=
    LinearMap.injective_iff_surjective.mp hgWinj
  obtain ⟨ψ, hψeq⟩ := hgWsurj ⟨φ, hφW⟩
  have hψval : Polynomial.aeval Mᵀ (antiPoly M)
      *ᵥ (ψ : Fin d → ℂ) = φ := by
    have hψvalue := congrArg Subtype.val hψeq
    simpa [hgW, LinearMap.restrict_apply, Matrix.mulVecLin_apply]
      using hψvalue
  -- the pairing kills the functional on the antistable range
  have hpair : (Pa *ᵥ x) ⬝ᵥ φ = 0 := by
    rw [← hψval, ← aeval_transpose,
      ← mulVec_dot (Polynomial.aeval M (antiPoly M)) (Pa *ᵥ x)
        (ψ : Fin d → ℂ)]
    rw [Matrix.mulVec_mulVec, hPaAnti, Matrix.zero_mulVec,
      zero_dotProduct]
  rw [hfeq] at hfx
  exact hfx hpair

/-! ### Minimum-energy steering: a bounded right inverse -/

/-- A linear right inverse for the reachability map, with a uniform
norm bound. -/
private theorem exists_reach_rightInverse (M : Matrix (Fin d) (Fin d) ℂ)
    (Bc : Matrix (Fin d) (Fin m') ℂ) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : Fin d → ℂ,
      y ∈ LinearMap.range (reachMap M Bc) →
      ∃ us : Fin d → Fin m' → ℂ,
        reachMap M Bc us = y ∧ ‖us‖ ≤ c * ‖y‖ := by
  classical
  have hsurj : LinearMap.range ((reachMap M Bc).rangeRestrict) = ⊤ := by
    rw [LinearMap.range_eq_top]
    exact LinearMap.surjective_rangeRestrict _
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective
    ((reachMap M Bc).rangeRestrict) hsurj
  -- the right inverse is bounded (finite dimensions)
  have hcont : Continuous σ := LinearMap.continuous_of_finiteDimensional σ
  obtain ⟨c, hc, hbound⟩ := (LinearMap.toContinuousLinearMap σ).isBoundedLinearMap.bound
  refine ⟨c + 1, by positivity, fun y hy => ?_⟩
  refine ⟨σ ⟨y, hy⟩, ?_, ?_⟩
  · have hright_inverse_at_y := congrArg (fun g => g ⟨y, hy⟩) hσ
    have hrange_value : (reachMap M Bc).rangeRestrict (σ ⟨y, hy⟩) = ⟨y, hy⟩ :=
      hright_inverse_at_y
    have hvalue := congrArg Subtype.val hrange_value
    simpa using hvalue
  · have hσ_bound := hbound ⟨y, hy⟩
    have hrange_norm : ‖(⟨y, hy⟩ : LinearMap.range (reachMap M Bc))‖ = ‖y‖ := rfl
    calc ‖σ ⟨y, hy⟩‖ ≤ c * ‖y‖ := by
          simpa [hrange_norm] using hσ_bound
    _ ≤ (c + 1) * ‖y‖ := by
        have := norm_nonneg y
        nlinarith

/-! ### The uniform value bound under stabilizability -/

/-- The complexified controlled trajectory. -/
private noncomputable def ctraj (M : Matrix (Fin d) (Fin d) ℂ)
    (Bc : Matrix (Fin d) (Fin m') ℂ) (x0 : Fin d → ℂ)
    (u : ℕ → Fin m' → ℂ) : ℕ → Fin d → ℂ
  | 0 => x0
  | k + 1 => M *ᵥ ctraj M Bc x0 u k + Bc *ᵥ u k

/-- Variation of constants for the complexified trajectory. -/
private lemma ctraj_eq (M : Matrix (Fin d) (Fin d) ℂ)
    (Bc : Matrix (Fin d) (Fin m') ℂ) (x0 : Fin d → ℂ)
    (u : ℕ → Fin m' → ℂ) : ∀ T,
    ctraj M Bc x0 u T = M ^ T *ᵥ x0
      + ∑ k ∈ Finset.range T, M ^ (T - 1 - k) *ᵥ (Bc *ᵥ u k)
  | 0 => by simp [ctraj]
  | T + 1 => by
    change M *ᵥ ctraj M Bc x0 u T + Bc *ᵥ u T = _
    rw [ctraj_eq M Bc x0 u T, Matrix.mulVec_add, Matrix.mulVec_sum,
      Finset.sum_range_succ]
    have hpropagate_sum : ∀ k ∈ Finset.range T,
        M *ᵥ (M ^ (T - 1 - k) *ᵥ (Bc *ᵥ u k))
          = M ^ (T + 1 - 1 - k) *ᵥ (Bc *ᵥ u k) := by
      intro k hk
      rw [Matrix.mulVec_mulVec,
        show T + 1 - 1 - k = (T - 1 - k) + 1 from by
          have := Finset.mem_range.mp hk; omega,
        pow_succ']
    rw [Finset.sum_congr rfl hpropagate_sum, Matrix.mulVec_mulVec, ← pow_succ']
    have hlast_input : M ^ (T + 1 - 1 - T) *ᵥ (Bc *ᵥ u T) = Bc *ᵥ u T := by
      rw [show T + 1 - 1 - T = 0 from by omega, pow_zero,
        Matrix.one_mulVec]
    rw [hlast_input]
    abel

/-- The real part of the complexified trajectory is the real trajectory
of the real parts. -/
private lemma traj_eq_ctraj_re (S : LQSystem (Fin d) (Fin m')) (x : Fin d → ℝ)
    (u : ℕ → Fin m' → ℂ) : ∀ k,
    S.traj x (fun j i => (u j i).re) k
      = fun i => (ctraj (complexify S.A) (complexify S.B)
          (complexifyVec x) u k i).re
  | 0 => by
    funext i
    change x i = (complexifyVec x i).re
    simp [complexifyVec]
  | k + 1 => by
    rw [LQSystem.traj_succ, traj_eq_ctraj_re S x u k]
    funext i
    change (S.A *ᵥ (fun i => (ctraj (complexify S.A) (complexify S.B)
          (complexifyVec x) u k i).re)) i
        + (S.B *ᵥ (fun i => (u k i).re)) i
      = ((complexify S.A *ᵥ ctraj (complexify S.A) (complexify S.B)
          (complexifyVec x) u k + complexify S.B *ᵥ u k) i).re
    rw [Pi.add_apply, Complex.add_re, complexify_mulVec_re,
      complexify_mulVec_re]

set_option maxHeartbeats 1000000 in
-- a long assembly of steering, decay, and per-stage bounds
/-- **The uniform value bound** (`fact:lqr`, quantitative half): under
stabilizability the Riccati value iterates are uniformly quadratically
bounded — steer the antistable projection out in `d` steps, then coast
on the geometrically decaying stable part. -/
theorem exists_ric_bound_of_stabilizable
    (S : LQSystem (Fin d) (Fin m')) (hstab : S.Stabilizable) :
    ∃ c : ℝ, 0 < c ∧ ∀ (T : ℕ) (x : Fin d → ℝ),
      quadForm (S.ric T) x ≤ c * ‖x‖ ^ 2 := by
  classical
  set M : Matrix (Fin d) (Fin d) ℂ := complexify S.A
  set Bc : Matrix (Fin d) (Fin m') ℂ := complexify S.B
  obtain ⟨Ps, Pa, cs, ρ, hcs, hρ0, hρ1, hsum, hPaM, hPa2, hPaAnti,
    hdec⟩ := exists_stable_split M
  obtain ⟨cr, hcr, hreach⟩ := exists_reach_rightInverse M Bc
  obtain ⟨cQ, hcQ, hQb⟩ := exists_quadForm_le S.Qs
  obtain ⟨cR, hcR, hRb⟩ := exists_quadForm_le S.Ru
  have hdet : IsDetectable Mᵀ Bcᵀ := hstab
  -- master constants
  set cu : ℝ := cr * ‖M ^ d‖ * ‖Pa‖ + 1 with hcu
  have hcu0 : 0 < cu := by
    have := norm_nonneg (M ^ d)
    have := norm_nonneg Pa
    positivity
  set q : ℝ := 1 + ‖M‖ + ‖Bc‖ * cu with hq
  have hq1 : 1 ≤ q := by
    rw [hq]
    have hMnorm_nonneg := norm_nonneg M
    have hinput_term_nonneg : (0 : ℝ) ≤ ‖Bc‖ * cu :=
      mul_nonneg (norm_nonneg _) hcu0.le
    linarith
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  have hρinv : 0 < (1 - ρ ^ 2)⁻¹ := by
    rw [inv_pos]
    linarith
  refine ⟨(d : ℝ) * (cQ * q ^ (2 * d) + cR * cu ^ 2)
      + cQ * cs ^ 2 * (1 - ρ ^ 2)⁻¹ + 1, by positivity, ?_⟩
  intro T x
  set xc : Fin d → ℂ := complexifyVec x
  have hxcn : ‖xc‖ = ‖x‖ := norm_complexifyVec x
  -- the steering target
  set y : Fin d → ℂ := -(M ^ d *ᵥ (Pa *ᵥ xc)) with hy
  have hymem : y ∈ LinearMap.range (reachMap M Bc) := by
    have hcommPow : ∀ k : ℕ, M ^ k * Pa = Pa * M ^ k :=
      fun k => pow_mul_comm_of_mul_comm hPaM k
    have hcommute_at_d : M ^ d *ᵥ (Pa *ᵥ xc) = Pa *ᵥ (M ^ d *ᵥ xc) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcommPow d]
    rw [hy, hcommute_at_d]
    exact Submodule.neg_mem _ (antistable_mem_reach hdet hPaAnti _)
  obtain ⟨us, husy, husb⟩ := hreach y hymem
  have hyn : ‖y‖ ≤ ‖M ^ d‖ * ‖Pa‖ * ‖x‖ := by
    rw [hy, norm_neg]
    refine (Matrix.linfty_opNorm_mulVec _ _).trans ?_
    calc ‖M ^ d‖ * ‖Pa *ᵥ xc‖ ≤ ‖M ^ d‖ * (‖Pa‖ * ‖xc‖) :=
          mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec _ _)
            (norm_nonneg _)
    _ = ‖M ^ d‖ * ‖Pa‖ * ‖x‖ := by rw [hxcn]; ring
  -- the control plan and its bound
  set uc : ℕ → Fin m' → ℂ := fun k =>
    if h : k < d then us ⟨d - 1 - k, by omega⟩ else 0 with huc
  have hucb : ∀ k, ‖uc k‖ ≤ cu * ‖x‖ := by
    intro k
    by_cases h : k < d
    · have huck : uc k = us ⟨d - 1 - k, by omega⟩ := by
        simp only [huc]
        rw [dif_pos h]
      rw [huck]
      have hcoordinate_le : ‖us ⟨d - 1 - k, by omega⟩‖ ≤ ‖us‖ :=
        norm_le_pi_norm us _
      have hright_inverse_bound : ‖us‖ ≤ cr * ‖y‖ := husb
      have htarget_bound : cr * ‖y‖ ≤ cr * (‖M ^ d‖ * ‖Pa‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left hyn hcr.le
      have hmaster_control_bound : cr * (‖M ^ d‖ * ‖Pa‖ * ‖x‖) ≤ cu * ‖x‖ := by
        rw [hcu]
        have hxnorm_nonneg := norm_nonneg x
        nlinarith
      linarith
    · have huck : uc k = 0 := by
        simp only [huc]
        rw [dif_neg h]
      rw [huck]
      have hxnorm_nonneg := norm_nonneg x
      have hzero_norm : ‖(0 : Fin m' → ℂ)‖ = 0 := norm_zero
      rw [hzero_norm]
      positivity
  set zc : ℕ → Fin d → ℂ := ctraj M Bc xc uc with hzc
  -- after `d` steps only the stable part remains
  have hzd : zc d = M ^ d *ᵥ (Ps *ᵥ xc) := by
    rw [hzc, ctraj_eq]
    set f : ℕ → (Fin d → ℂ) := fun j =>
      if h : j < d then (M ^ j * Bc) *ᵥ us ⟨j, h⟩ else 0 with hf
    have hsteering_terms : ∀ k ∈ Finset.range d,
        M ^ (d - 1 - k) *ᵥ (Bc *ᵥ uc k) = f (d - 1 - k) := by
      intro k hk
      have hkd := Finset.mem_range.mp hk
      have hjd : d - 1 - k < d := by omega
      simp only [hf, dif_pos hjd, huc, dif_pos hkd]
      rw [Matrix.mulVec_mulVec]
    have hreach_as_sum : reachMap M Bc us = ∑ j ∈ Finset.range d, f j := by
      change (∑ i : Fin d, (M ^ (i : ℕ) * Bc) *ᵥ us i) = _
      rw [show (∑ i : Fin d, (M ^ (i : ℕ) * Bc) *ᵥ us i)
          = ∑ i : Fin d, f (i : ℕ) from
        Finset.sum_congr rfl fun i _ => by
          rw [hf]
          simp only [dif_pos i.2, Fin.eta]]
      exact Fin.sum_univ_eq_sum_range f d
    rw [Finset.sum_congr rfl hsteering_terms, Finset.sum_range_reflect f d, ← hreach_as_sum,
      husy, hy]
    have hstable_projection : Ps = 1 - Pa := eq_sub_of_add_eq hsum
    rw [hstable_projection, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub]
    abel
  -- the tail is autonomous and stable
  have hzt : ∀ j : ℕ, zc (d + j) = M ^ (d + j) *ᵥ (Ps *ᵥ xc) := by
    intro j
    induction j with
    | zero =>
      rw [Nat.add_zero]
      exact hzd
    | succ j ih =>
      have htrajectory_step : zc (d + (j + 1)) = M *ᵥ zc (d + j) + Bc *ᵥ uc (d + j) := by
        rw [hzc]
        change ctraj M Bc xc uc ((d + j) + 1) = _
        rfl
      rw [htrajectory_step, ih]
      have htail_input_zero : uc (d + j) = 0 := by
        simp only [huc]
        rw [dif_neg (by omega : ¬ d + j < d)]
      rw [htail_input_zero, Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, ← pow_succ']
      have htime_succ : d + (j + 1) = (d + j) + 1 := rfl
      rw [htime_succ, ← Matrix.mulVec_mulVec]
  have hztb : ∀ k : ℕ, d ≤ k → ‖zc k‖ ≤ cs * ρ ^ k * ‖x‖ := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = d + j := ⟨k - d, by omega⟩
    rw [hzt j]
    have hdecay_at_k := hdec (d + j) xc
    rwa [hxcn] at hdecay_at_k
  -- head states are boundedly amplified
  have hzh : ∀ k : ℕ, ‖zc k‖ ≤ q ^ k * ‖x‖ := by
    intro k
    induction k with
    | zero =>
      have hinitial_state : zc 0 = xc := rfl
      rw [hinitial_state, hxcn, pow_zero, one_mul]
    | succ k ih =>
      have htrajectory_step : zc (k + 1) = M *ᵥ zc k + Bc *ᵥ uc k := rfl
      rw [htrajectory_step]
      have hdynamics_bound : ‖M *ᵥ zc k‖ ≤ ‖M‖ * (q ^ k * ‖x‖) :=
        (Matrix.linfty_opNorm_mulVec _ _).trans
          (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
      have hinput_bound : ‖Bc *ᵥ uc k‖ ≤ ‖Bc‖ * (cu * ‖x‖) :=
        (Matrix.linfty_opNorm_mulVec _ _).trans
          (mul_le_mul_of_nonneg_left (hucb k) (norm_nonneg _))
      have hq_power_ge_one : (1 : ℝ) ≤ q ^ k := one_le_pow₀ hq1
      have hxnorm_nonneg := norm_nonneg x
      have hMnorm_nonneg := norm_nonneg M
      have hinput_factor_nonneg : (0 : ℝ) ≤ ‖Bc‖ * cu :=
        mul_nonneg (norm_nonneg _) hcu0.le
      calc ‖M *ᵥ zc k + Bc *ᵥ uc k‖
          ≤ ‖M *ᵥ zc k‖ + ‖Bc *ᵥ uc k‖ := norm_add_le _ _
      _ ≤ ‖M‖ * (q ^ k * ‖x‖) + ‖Bc‖ * (cu * ‖x‖) :=
        add_le_add hdynamics_bound hinput_bound
      _ ≤ q ^ (k + 1) * ‖x‖ := by
          have hqe : q = 1 + ‖M‖ + ‖Bc‖ * cu := hq
          have hq_succ : q ^ (k + 1) = q ^ k * q := pow_succ q k
          rw [hq_succ]
          nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hq_power_ge_one)
            (by linarith : (0 : ℝ) ≤ 1 + ‖Bc‖ * cu)) hxnorm_nonneg,
            hxnorm_nonneg, hinput_factor_nonneg]
  -- the real control and the trajectory bridge
  set ur : ℕ → Fin m' → ℝ := fun k i => (uc k i).re
  have hbridge : ∀ k, S.traj x ur k
      = fun i => (zc k i).re := by
    intro k
    exact traj_eq_ctraj_re S x uc k
  have hre_le : ∀ (l : ℕ) (w : Fin l → ℂ),
      ‖(fun i => (w i).re)‖ ≤ ‖w‖ := by
    intro l w
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun i => ?_
    calc ‖(w i).re‖ ≤ ‖w i‖ := by
          rw [Real.norm_eq_abs]
          exact Complex.abs_re_le_norm _
    _ ≤ ‖w‖ := norm_le_pi_norm w i
  -- per-stage bound and summation
  have hric_le_candidate_cost := S.quadForm_ric_le_cost x ur T
  refine hric_le_candidate_cost.trans ?_
  have hstage : ∀ k ∈ Finset.range T,
      quadForm S.Qs (S.traj x ur k) + quadForm S.Ru (ur k)
        ≤ (if k < d then (cQ * q ^ (2 * d) + cR * cu ^ 2) * ‖x‖ ^ 2
            else 0)
          + cQ * cs ^ 2 * (ρ ^ 2) ^ k * ‖x‖ ^ 2 := by
    intro k _
    have htr : ‖S.traj x ur k‖ ≤ ‖zc k‖ := by
      rw [hbridge k]
      exact hre_le d (zc k)
    have hqQ : quadForm S.Qs (S.traj x ur k) ≤ cQ * ‖zc k‖ ^ 2 := by
      refine (hQb _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hcQ.le
      exact pow_le_pow_left₀ (norm_nonneg _) htr 2
    have hqR : quadForm S.Ru (ur k) ≤ cR * ‖uc k‖ ^ 2 := by
      refine (hRb _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hcR.le
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      exact hre_le m' (uc k)
    by_cases hkd : k < d
    · rw [if_pos hkd]
      -- head: amplification and control bounds
      have hhead_state_bound : ‖zc k‖ ≤ q ^ d * ‖x‖ := by
        refine (hzh k).trans ?_
        have hpower_mono : q ^ k ≤ q ^ d :=
          pow_le_pow_right₀ hq1 (by omega)
        exact mul_le_mul_of_nonneg_right hpower_mono (norm_nonneg x)
      have hhead_state_sq : ‖zc k‖ ^ 2 ≤ q ^ (2 * d) * ‖x‖ ^ 2 := by
        have hsquared := pow_le_pow_left₀ (norm_nonneg _) hhead_state_bound 2
        calc ‖zc k‖ ^ 2 ≤ (q ^ d * ‖x‖) ^ 2 := hsquared
        _ = q ^ (2 * d) * ‖x‖ ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm d 2]
      have hhead_input_sq : ‖uc k‖ ^ 2 ≤ cu ^ 2 * ‖x‖ ^ 2 := by
        have hsquared := pow_le_pow_left₀ (norm_nonneg _) (hucb k) 2
        calc ‖uc k‖ ^ 2 ≤ (cu * ‖x‖) ^ 2 := hsquared
        _ = cu ^ 2 * ‖x‖ ^ 2 := by ring
      have htail_allowance_nonneg : (0 : ℝ) ≤ cQ * cs ^ 2 * (ρ ^ 2) ^ k * ‖x‖ ^ 2 := by
        positivity
      nlinarith [mul_le_mul_of_nonneg_left hhead_state_sq hcQ.le,
        mul_le_mul_of_nonneg_left hhead_input_sq hcR.le]
    · rw [if_neg hkd]
      -- tail: geometric decay, zero control
      have htail_input_zero : uc k = 0 := by
        simp only [huc]
        rw [dif_neg hkd]
      have htail_state_sq : ‖zc k‖ ^ 2 ≤ cs ^ 2 * (ρ ^ 2) ^ k * ‖x‖ ^ 2 := by
        have hsquared := pow_le_pow_left₀ (norm_nonneg _)
          (hztb k (not_lt.mp hkd)) 2
        calc ‖zc k‖ ^ 2 ≤ (cs * ρ ^ k * ‖x‖) ^ 2 := hsquared
        _ = cs ^ 2 * (ρ ^ 2) ^ k * ‖x‖ ^ 2 := by
            rw [← pow_mul, mul_comm 2 k, pow_mul]
            ring
      have htail_input_cost_zero : quadForm S.Ru (ur k) = 0 := by
        have hreal_input_zero : ur k = 0 := by
          funext i
          change (uc k i).re = 0
          rw [htail_input_zero]
          simp
        rw [hreal_input_zero]
        simp [quadForm]
      rw [htail_input_cost_zero]
      calc quadForm S.Qs (S.traj x ur k) + 0
          = quadForm S.Qs (S.traj x ur k) := add_zero _
      _ ≤ cQ * ‖zc k‖ ^ 2 := hqQ
      _ ≤ cQ * (cs ^ 2 * (ρ ^ 2) ^ k * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left htail_state_sq hcQ.le
      _ = 0 + cQ * cs ^ 2 * (ρ ^ 2) ^ k * ‖x‖ ^ 2 := by ring
  -- sum the stage bounds
  calc S.cost x ur T
      = ∑ k ∈ Finset.range T,
        (quadForm S.Qs (S.traj x ur k) + quadForm S.Ru (ur k)) := rfl
  _ ≤ ∑ k ∈ Finset.range T,
      ((if k < d then (cQ * q ^ (2 * d) + cR * cu ^ 2) * ‖x‖ ^ 2
          else 0)
        + cQ * cs ^ 2 * (ρ ^ 2) ^ k * ‖x‖ ^ 2) :=
      Finset.sum_le_sum hstage
  _ = (∑ k ∈ Finset.range T,
        if k < d then (cQ * q ^ (2 * d) + cR * cu ^ 2) * ‖x‖ ^ 2
          else 0)
      + ∑ k ∈ Finset.range T,
        cQ * cs ^ 2 * (ρ ^ 2) ^ k * ‖x‖ ^ 2 :=
      Finset.sum_add_distrib
  _ ≤ (d : ℝ) * ((cQ * q ^ (2 * d) + cR * cu ^ 2) * ‖x‖ ^ 2)
      + cQ * cs ^ 2 * (1 - ρ ^ 2)⁻¹ * ‖x‖ ^ 2 := by
      refine add_le_add ?_ ?_
      · rw [← Finset.sum_filter]
        rw [Finset.sum_const, nsmul_eq_mul]
        have hsub : (Finset.range T).filter (· < d)
            ⊆ Finset.range d := fun k hk =>
          Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
        have hhead_card_bound : ((((Finset.range T).filter (· < d)).card : ℕ) : ℝ)
            ≤ (d : ℝ) := by
          have hcard_bound := Finset.card_le_card hsub
          rw [Finset.card_range] at hcard_bound
          exact_mod_cast hcard_bound
        refine mul_le_mul_of_nonneg_right hhead_card_bound ?_
        positivity
      · have hfactor_geometric_sum : ∑ k ∈ Finset.range T,
            cQ * cs ^ 2 * (ρ ^ 2) ^ k * ‖x‖ ^ 2
            = cQ * cs ^ 2 * ‖x‖ ^ 2
              * ∑ k ∈ Finset.range T, (ρ ^ 2) ^ k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [hfactor_geometric_sum]
        have hgeometric_sum_bound : ∑ k ∈ Finset.range T, (ρ ^ 2) ^ k
            ≤ (1 - ρ ^ 2)⁻¹ := by
          have hpos : 0 < 1 - ρ ^ 2 := by linarith
          have hgs := geom_sum_eq (ne_of_lt hρ2) T
          have heq : ((ρ ^ 2) ^ T - 1) / (ρ ^ 2 - 1)
              = (1 - (ρ ^ 2) ^ T) / (1 - ρ ^ 2) := by
            rw [show (1 - (ρ ^ 2) ^ T) = -((ρ ^ 2) ^ T - 1) from by
              ring, show (1 - ρ ^ 2) = -(ρ ^ 2 - 1) from by ring,
              neg_div_neg_eq]
          rw [hgs, heq, div_le_iff₀ hpos,
            inv_mul_cancel₀ (ne_of_gt hpos)]
          nlinarith [pow_pos (pow_pos hρ0 2) T]
        calc cQ * cs ^ 2 * ‖x‖ ^ 2 * ∑ k ∈ Finset.range T, (ρ ^ 2) ^ k
            ≤ cQ * cs ^ 2 * ‖x‖ ^ 2 * (1 - ρ ^ 2)⁻¹ := by
              refine mul_le_mul_of_nonneg_left hgeometric_sum_bound ?_
              positivity
        _ = cQ * cs ^ 2 * (1 - ρ ^ 2)⁻¹ * ‖x‖ ^ 2 := by ring
  _ ≤ ((d : ℝ) * (cQ * q ^ (2 * d) + cR * cu ^ 2)
        + cQ * cs ^ 2 * (1 - ρ ^ 2)⁻¹ + 1) * ‖x‖ ^ 2 := by
      have hx_sq_nonneg : (0 : ℝ) ≤ ‖x‖ ^ 2 := sq_nonneg _
      nlinarith

end LinearSystems
