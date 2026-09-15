import TVKF.LinearSystems.StabilizableBound
/-!
# The real spectral split

Real stable/antistable Bezout projections for a real matrix `A`. The
complex projections built from the modulus-split factors of the
characteristic polynomial are invariant under entrywise conjugation,
because the root multiset is conjugation-invariant and the projection
does not depend on the Bezout certificate (a Cayley–Hamilton
divisibility argument); hence they have real entries. The file exports
what the staircase construction needs: idempotence, commutation, the sum
`Ps + Pa = 1`, and the factor annihilations over `ℂ`.
-/

namespace LinearSystems

open Matrix Polynomial

variable {d : ℕ}

/-- The characteristic polynomial of a complexified matrix is
conjugation-invariant. -/
private lemma charpoly_complexify_conj (A : Matrix (Fin d) (Fin d) ℝ) :
    (complexify A).charpoly.map (starRingEnd ℂ)
      = (complexify A).charpoly := by
  -- The characteristic polynomial has real coefficients, and conjugation
  -- fixes real numbers.
  have hreal : (complexify A).charpoly = A.charpoly.map Complex.ofRealHom := by
    rw [← Matrix.charpoly_map A Complex.ofRealHom]
    rfl
  rw [hreal, Polynomial.map_map]
  congr 1
  ext x
  simp [Complex.conj_ofReal]

/-- The root multiset of a complexified characteristic polynomial is
conjugation-invariant. -/
private lemma roots_charpoly_complexify_conj (A : Matrix (Fin d) (Fin d) ℝ) :
    ((complexify A).charpoly.roots).map (starRingEnd ℂ)
      = (complexify A).charpoly.roots := by
  -- Over `ℂ` the characteristic polynomial splits, so its root count is its
  -- degree; for such a polynomial the roots of its image are the image of
  -- its roots, and the polynomial itself is conjugation-invariant.
  have hsplits : (complexify A).charpoly.Splits :=
    IsAlgClosed.splits (complexify A).charpoly
  have hcard : Multiset.card (complexify A).charpoly.roots
      = (complexify A).charpoly.natDegree :=
    Polynomial.splits_iff_card_roots.mp hsplits
  have hroots_map := Polynomial.roots_map_of_injective_of_card_eq_natDegree
    (p := (complexify A).charpoly) (f := starRingEnd ℂ)
    (RingHom.injective _) hcard
  rwa [charpoly_complexify_conj] at hroots_map

/-- The product of the linear factors `X - μ` over the roots selected by a
conjugation-invariant test is conjugation-invariant: conjugation permutes the
root multiset and preserves the selection. -/
private lemma prod_filter_roots_conj (A : Matrix (Fin d) (Fin d) ℝ)
    (p : ℂ → Prop) [DecidablePred p] (hp : ∀ μ, p ((starRingEnd ℂ) μ) ↔ p μ) :
    ((((complexify A).charpoly.roots.filter p).map (fun μ => X - C μ)).prod).map
        (starRingEnd ℂ)
      = (((complexify A).charpoly.roots.filter p).map (fun μ => X - C μ)).prod := by
  -- Conjugation is a ring homomorphism: it sends the product of the factors
  -- `X - μ` to the product of the factors `X - μ̄`.
  have hprod := map_multiset_prod (Polynomial.mapRingHom (starRingEnd ℂ))
    (((complexify A).charpoly.roots.filter p).map (fun μ => X - C μ))
  simp only [Polynomial.coe_mapRingHom] at hprod
  rw [hprod, Multiset.map_map]
  congr 1
  have hfactor : ((fun x => Polynomial.map (starRingEnd ℂ) x) ∘ fun μ => X - C μ)
      = (fun μ => X - C μ) ∘ (starRingEnd ℂ) := by
    funext μ
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C]
  rw [hfactor, ← Multiset.map_map]
  congr 1
  -- The selection commutes with conjugation, and the root multiset is
  -- conjugation-invariant.
  have hfilter : ((complexify A).charpoly.roots.filter p).map (starRingEnd ℂ)
      = ((complexify A).charpoly.roots.map (starRingEnd ℂ)).filter p := by
    rw [Multiset.filter_map]
    congr 1
    exact Multiset.filter_congr fun μ _ => (hp μ).symm
  rw [hfilter, roots_charpoly_complexify_conj]

/-- The stable factor is conjugation-invariant. -/
private lemma stabPoly_complexify_conj (A : Matrix (Fin d) (Fin d) ℝ) :
    (stabPoly (complexify A)).map (starRingEnd ℂ)
      = stabPoly (complexify A) :=
  prod_filter_roots_conj A (fun μ => ‖μ‖ < 1) (fun μ => by simp)

/-- The antistable factor is conjugation-invariant. -/
private lemma antiPoly_complexify_conj (A : Matrix (Fin d) (Fin d) ℝ) :
    (antiPoly (complexify A)).map (starRingEnd ℂ)
      = antiPoly (complexify A) :=
  prod_filter_roots_conj A (fun μ => ¬ ‖μ‖ < 1) (fun μ => by simp)

/-- The spectral projection does not depend on the Bezout certificate
(a Cayley–Hamilton divisibility argument). -/
private lemma bezout_proj_indep (M : Matrix (Fin d) (Fin d) ℂ)
    {u v u' v' : Polynomial ℂ}
    (h : u * stabPoly M + v * antiPoly M = 1)
    (h' : u' * stabPoly M + v' * antiPoly M = 1) :
    Polynomial.aeval M (v * antiPoly M)
      = Polynomial.aeval M (v' * antiPoly M) := by
  -- Two certificates differ by a multiple of the factors.
  have hdiff : (v - v') * antiPoly M = (u' - u) * stabPoly M := by
    linear_combination h - h'
  -- The factors are coprime, so the stable factor divides `v - v'`.
  have hstab_dvd : stabPoly M ∣ v - v' :=
    (isCoprime_stabPoly_antiPoly M).dvd_of_dvd_mul_right
      ⟨u' - u, by rw [hdiff]; ring⟩
  obtain ⟨w, hw⟩ := hstab_dvd
  -- Hence the two projections differ by a multiple of `stab · anti`, the
  -- characteristic polynomial, which Cayley–Hamilton annihilates.
  have hcharpoly : v * antiPoly M - v' * antiPoly M = w * M.charpoly := by
    rw [← stabPoly_mul_antiPoly M]
    linear_combination antiPoly M * hw
  have hzero : Polynomial.aeval M (v * antiPoly M)
      - Polynomial.aeval M (v' * antiPoly M) = 0 := by
    rw [← map_sub, hcharpoly, map_mul, Matrix.aeval_self_charpoly, mul_zero]
  exact sub_eq_zero.mp hzero

/-- Entrywise conjugation of a polynomial in a matrix: evaluate the
conjugated polynomial at the conjugated matrix. -/
private lemma map_conj_aeval (M : Matrix (Fin d) (Fin d) ℂ) (p : Polynomial ℂ) :
    (Polynomial.aeval M p).map (starRingEnd ℂ)
      = Polynomial.aeval (M.map (starRingEnd ℂ))
          (p.map (starRingEnd ℂ)) := by
  -- Entrywise conjugation is a ring homomorphism of matrices, and a ring
  -- homomorphism commutes with polynomial evaluation: it lands at the
  -- conjugated matrix along the conjugated scalar embedding, which is the
  -- scalar embedding of the conjugated coefficients.
  change (starRingEnd ℂ).mapMatrix (Polynomial.aeval M p) = _
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂,
    Polynomial.eval₂_map]
  congr 1
  refine RingHom.ext fun c => ?_
  change (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) c).map (starRingEnd ℂ)
    = algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) ((starRingEnd ℂ) c)
  rw [Matrix.algebraMap_eq_diagonal, Matrix.algebraMap_eq_diagonal,
    Matrix.diagonal_map (map_zero _)]
  rfl

/-- **The real spectral split**: real Bezout projections
separating the open-disc and closed-exterior spectra of a real
matrix. -/
theorem exists_real_split (A : Matrix (Fin d) (Fin d) ℝ) :
    ∃ Ps Pa : Matrix (Fin d) (Fin d) ℝ,
      Ps + Pa = 1 ∧
      A * Ps = Ps * A ∧ A * Pa = Pa * A ∧
      Ps * Ps = Ps ∧ Pa * Pa = Pa ∧
      Polynomial.aeval (complexify A) (stabPoly (complexify A))
        * complexify Ps = 0 ∧
      Polynomial.aeval (complexify A) (antiPoly (complexify A))
        * complexify Pa = 0 := by
  classical
  -- (1) Over `ℂ`, a Bezout certificate `u·stab + v·anti = 1` for the coprime
  -- factors gives the stable projection `Psc = (v·anti)(M)`.
  set M : Matrix (Fin d) (Fin d) ℂ := complexify A with hM
  obtain ⟨u, v, huv⟩ := isCoprime_stabPoly_antiPoly M
  set Psc : Matrix (Fin d) (Fin d) ℂ :=
    Polynomial.aeval M (v * antiPoly M) with hPsc
  -- (2) Conjugating the certificate gives another certificate, because the
  -- factors are real; the projection does not depend on the certificate, so
  -- it is conjugation-invariant.
  have hMconj : M.map (starRingEnd ℂ) = M := by
    funext i j
    simp [hM, Matrix.map_apply, complexify_apply, Complex.conj_ofReal]
  have hmap_v_anti : (v.map (starRingEnd ℂ)) * antiPoly M
      = ((v * antiPoly M).map (starRingEnd ℂ)) := by
    rw [Polynomial.map_mul, antiPoly_complexify_conj]
  have hconjBezoutPair :
      (u.map (starRingEnd ℂ)) * stabPoly M
        + (v.map (starRingEnd ℂ)) * antiPoly M = 1 := by
    have hconj_cert := congrArg (Polynomial.map (starRingEnd ℂ)) huv
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_one] at hconj_cert
    rw [← stabPoly_complexify_conj A, ← antiPoly_complexify_conj A]
    exact hconj_cert
  have hconj : Psc.map (starRingEnd ℂ) = Psc := by
    rw [hPsc, map_conj_aeval, hMconj, ← hmap_v_anti]
    exact bezout_proj_indep M hconjBezoutPair huv
  -- (3) A conjugation-invariant matrix has real entries: its real part
  -- complexifies back to it.
  set Ps : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => (Psc i j).re
  have hPsC : complexify Ps = Psc := by
    funext i j
    have hfixed : (starRingEnd ℂ) (Psc i j) = Psc i j := by
      have := congrFun (congrFun hconj i) j
      simpa [Matrix.map_apply] using this
    have him_zero : (Psc i j).im = 0 := Complex.conj_eq_iff_im.mp hfixed
    change ((Psc i j).re : ℂ) = Psc i j
    rw [← Complex.re_add_im (Psc i j), him_zero]
    simp
  -- (4) The identities over `ℂ`: `Psc` is a polynomial in `M`, so it commutes
  -- with `M`; idempotence and the two factor annihilations each reduce to a
  -- multiple of `stab · anti`, the characteristic polynomial.
  have hcommP : ∀ p : Polynomial ℂ,
      M * Polynomial.aeval M p = Polynomial.aeval M p * M := by
    intro p
    have hleft : M * Polynomial.aeval M p
        = Polynomial.aeval M (Polynomial.X * p) := by
      rw [map_mul, Polynomial.aeval_X]
    have hright : Polynomial.aeval M p * M
        = Polynomial.aeval M (p * Polynomial.X) := by
      rw [map_mul, Polynomial.aeval_X]
    rw [hleft, hright, mul_comm p Polynomial.X]
  have hchar0 : Polynomial.aeval M M.charpoly = 0 :=
    Matrix.aeval_self_charpoly M
  have hfactors_zero : Polynomial.aeval M (stabPoly M * antiPoly M)
      = (0 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [stabPoly_mul_antiPoly]
    exact hchar0
  have hPsc2 : Psc * Psc = Psc := by
    have hidem_poly : (v * antiPoly M) * (v * antiPoly M) - v * antiPoly M
        = -(v * u) * (stabPoly M * antiPoly M) := by
      have hcert : v * antiPoly M - 1 = -(u * stabPoly M) := by
        linear_combination huv
      calc (v * antiPoly M) * (v * antiPoly M) - v * antiPoly M
          = (v * antiPoly M) * (v * antiPoly M - 1) := by ring
      _ = (v * antiPoly M) * (-(u * stabPoly M)) := by rw [hcert]
      _ = -(v * u) * (stabPoly M * antiPoly M) := by ring
    have hidem_sub : Psc * Psc - Psc = 0 := by
      change Polynomial.aeval M (v * antiPoly M)
          * Polynomial.aeval M (v * antiPoly M)
          - Polynomial.aeval M (v * antiPoly M) = 0
      rw [← map_mul, ← map_sub, hidem_poly, map_mul, hfactors_zero, mul_zero]
    exact sub_eq_zero.mp hidem_sub
  have hMPsc : M * Psc = Psc * M := hcommP _
  have hstabPsc : Polynomial.aeval M (stabPoly M) * Psc = 0 := by
    rw [hPsc, ← map_mul,
      show stabPoly M * (v * antiPoly M)
        = v * (stabPoly M * antiPoly M) from by ring,
      stabPoly_mul_antiPoly, map_mul, hchar0, mul_zero]
  have hantiPac : Polynomial.aeval M (antiPoly M) * (1 - Psc) = 0 := by
    -- the complementary projection is `(u·stab)(M)`
    have hcompl : (1 : Matrix (Fin d) (Fin d) ℂ) - Psc
        = Polynomial.aeval M (u * stabPoly M) := by
      have hsum : Polynomial.aeval M (u * stabPoly M) + Psc = 1 := by
        rw [hPsc, ← map_add, huv, map_one]
      rw [← hsum]
      abel
    rw [hcompl, ← map_mul,
      show antiPoly M * (u * stabPoly M)
        = u * (stabPoly M * antiPoly M) from by ring,
      stabPoly_mul_antiPoly, map_mul, hchar0, mul_zero]
  -- (5) Descend to `ℝ` through the injective complexification, with
  -- `Pa = 1 - Ps`.
  have hcplxSub : complexify (1 - Ps) = 1 - complexify Ps := by
    funext i j
    simp [complexify_apply, Matrix.sub_apply, Matrix.one_apply,
      apply_ite]
  refine ⟨Ps, 1 - Ps, by abel, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply complexify_injective
    rw [complexify_mul, complexify_mul, hPsC]
    exact hMPsc
  · apply complexify_injective
    rw [complexify_mul, complexify_mul, hcplxSub, hPsC,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      hMPsc]
  · apply complexify_injective
    rw [complexify_mul, hPsC]
    exact hPsc2
  · apply complexify_injective
    rw [complexify_mul, hcplxSub, hPsC]
    have hcompl_sq : (1 - Psc) * (1 - Psc)
        = 1 - Psc - (Psc - Psc * Psc) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one]
    rw [hcompl_sq, hPsc2, sub_self, sub_zero]
  · rw [hPsC]
    exact hstabPsc
  · rw [hcplxSub, hPsC]
    exact hantiPac

/-! ### The projections as definitions -/

/-- The real stable spectral projection (chosen). -/
noncomputable def stabProj (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (exists_real_split A).choose

/-- The real antistable spectral projection (chosen). -/
noncomputable def antiProj (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (exists_real_split A).choose_spec.choose

lemma stabProj_add_antiProj (A : Matrix (Fin d) (Fin d) ℝ) :
    stabProj A + antiProj A = 1 :=
  (exists_real_split A).choose_spec.choose_spec.1

lemma stabProj_comm (A : Matrix (Fin d) (Fin d) ℝ) :
    A * stabProj A = stabProj A * A :=
  (exists_real_split A).choose_spec.choose_spec.2.1

lemma antiProj_comm (A : Matrix (Fin d) (Fin d) ℝ) :
    A * antiProj A = antiProj A * A :=
  (exists_real_split A).choose_spec.choose_spec.2.2.1

lemma stabProj_mul_self (A : Matrix (Fin d) (Fin d) ℝ) :
    stabProj A * stabProj A = stabProj A :=
  (exists_real_split A).choose_spec.choose_spec.2.2.2.1

lemma antiProj_mul_self (A : Matrix (Fin d) (Fin d) ℝ) :
    antiProj A * antiProj A = antiProj A :=
  (exists_real_split A).choose_spec.choose_spec.2.2.2.2.1

lemma stabPoly_mul_stabProj (A : Matrix (Fin d) (Fin d) ℝ) :
    Polynomial.aeval (complexify A) (stabPoly (complexify A))
      * complexify (stabProj A) = 0 :=
  (exists_real_split A).choose_spec.choose_spec.2.2.2.2.2.1

lemma antiPoly_mul_antiProj (A : Matrix (Fin d) (Fin d) ℝ) :
    Polynomial.aeval (complexify A) (antiPoly (complexify A))
      * complexify (antiProj A) = 0 :=
  (exists_real_split A).choose_spec.choose_spec.2.2.2.2.2.2

/-- The real stable subspace. -/
noncomputable def stableSub (A : Matrix (Fin d) (Fin d) ℝ) :
    Submodule ℝ (Fin d → ℝ) :=
  LinearMap.range ((stabProj A).mulVecLin)

end LinearSystems
