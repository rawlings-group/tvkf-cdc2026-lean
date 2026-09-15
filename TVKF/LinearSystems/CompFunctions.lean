import Mathlib
import Architect

/-!
# Comparison functions: class K, K∞, and KL (B4)

The comparison-function classes of the estimation literature, scoped to
what `def:modQ`/`def:GAS`/`prop:modQgas` consume: the structures
`ClassKFun`, `KinfFun`, and `KLFun`. Every class-K∞ function has an
inverse `KinfFun.inv` on `[0, ∞)` — itself class K∞, together with
`apply_inv`, `inv_apply`, `inv_zero`, `inv_strictMonoOn`, `inv_mono`,
`le_inv_of_apply_le`, and `inv_continuousOn` — so the paper's `μ₃⁻¹` and
`μ₁⁻¹ ∘ μ₀` steps are written as the paper writes them. The lemma
`exists_antitone_rate` monotonizes a null sequence into a positive,
antitone null rate (the paper's `α(k) = sup_{j≥k}‖M(j)‖` step, made
strictly positive by a geometric cushion).
-/

namespace LinearSystems

open Filter Topology

/-- A class-K function: continuous on `[0, ∞)`, strictly increasing
there, and zero at zero. (Values off `[0, ∞)` are junk.) -/
structure ClassKFun where
  toFun : ℝ → ℝ
  map_zero' : toFun 0 = 0
  strictMonoOn' : StrictMonoOn toFun (Set.Ici 0)
  continuousOn' : ContinuousOn toFun (Set.Ici 0)

instance : CoeFun ClassKFun (fun _ => ℝ → ℝ) := ⟨ClassKFun.toFun⟩

/-- A class-K∞ function: class K and unbounded. -/
@[blueprint "def:Kinf"
  (title := /-- Class-$\mc{K}_\infty$ functions -/)
  (latexEnv := "definition")
  (statement := /-- A class-$\mc{K}_\infty$ function: continuous and strictly increasing on $[0,
    \infty)$, zero at zero, and unbounded. -/)]
structure KinfFun extends ClassKFun where
  unbounded' : ∀ M : ℝ, ∃ r : ℝ, 0 ≤ r ∧ M ≤ toFun r

instance : CoeFun KinfFun (fun _ => ℝ → ℝ) := ⟨fun μ => μ.toFun⟩

namespace ClassKFun

variable (μ : ClassKFun)

lemma nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ μ r := by
  rcases eq_or_lt_of_le hr with h | h
  · rw [← h, μ.map_zero']
  · rw [← μ.map_zero']
    exact (μ.strictMonoOn' Set.self_mem_Ici (le_of_lt h) h).le

lemma pos {r : ℝ} (hr : 0 < r) : 0 < μ r := by
  rw [← μ.map_zero']
  exact μ.strictMonoOn' Set.self_mem_Ici hr.le hr

lemma mono {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) : μ r ≤ μ s := by
  rcases eq_or_lt_of_le hrs with h | h
  · rw [h]
  · exact (μ.strictMonoOn' hr (le_trans hr hrs) h).le

/-- The quadratic class-K∞ function `r ↦ c·r²` (`c > 0`) — the form
`prop:tvkfQuns` supplies. -/
noncomputable def quadratic (c : ℝ) (hc : 0 < c) : KinfFun where
  toFun := fun r => c * r ^ 2
  map_zero' := by ring
  strictMonoOn' := by
    intro r hr s hs hrs
    simp only [Set.mem_Ici] at hr hs
    have hsq_lt : r ^ 2 < s ^ 2 := by nlinarith
    exact mul_lt_mul_of_pos_left hsq_lt hc
  continuousOn' := (continuous_const.mul (continuous_pow 2)).continuousOn
  unbounded' := by
    intro M
    set r : ℝ := max 1 (|M| / c)
    have hr1 : (1:ℝ) ≤ r := le_max_left _ _
    have hr2 : |M| / c ≤ r := le_max_right _ _
    refine ⟨r, by linarith, ?_⟩
    have habs_le_linear : |M| ≤ c * r := (div_le_iff₀' hc).mp hr2
    have hlinear_le_quadratic : c * r ≤ c * r ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg hc.le
        (by linarith : (0:ℝ) ≤ r)) (by linarith : (0:ℝ) ≤ r - 1)]
    have hM_le_abs : M ≤ |M| := le_abs_self M
    linarith

end ClassKFun

namespace KinfFun

variable (μ : KinfFun)

-- Re-export the three most-used ClassKFun lemmas in the KinfFun namespace
-- so that consumers can write `μ.nonneg` instead of `μ.toClassKFun.nonneg`.

lemma nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ μ r := ClassKFun.nonneg μ.toClassKFun hr
lemma pos {r : ℝ} (hr : 0 < r) : 0 < μ r := ClassKFun.pos μ.toClassKFun hr
lemma mono {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) : μ r ≤ μ s :=
  ClassKFun.mono μ.toClassKFun hr hrs

/-- The quadratic K∞ function `r ↦ c·r²` — `ClassKFun.quadratic` in the
K∞ namespace for discoverability. -/
noncomputable abbrev quadratic (c : ℝ) (hc : 0 < c) : KinfFun := ClassKFun.quadratic c hc

/-- A class-K∞ function maps `[0, ∞)` onto `[0, ∞)` (unboundedness and
the intermediate value theorem). -/
private lemma exists_apply_eq {y : ℝ} (hy : 0 ≤ y) : ∃ r : ℝ, 0 ≤ r ∧ μ r = y := by
  obtain ⟨R, hR0, hRy⟩ := μ.unbounded' y
  have hcont : ContinuousOn μ.toFun (Set.Icc 0 R) :=
    μ.continuousOn'.mono Set.Icc_subset_Ici_self
  have hmem : y ∈ Set.Icc (μ.toFun 0) (μ.toFun R) :=
    ⟨by rw [μ.map_zero']; exact hy, hRy⟩
  obtain ⟨r, hr, hry⟩ := intermediate_value_Icc hR0 hcont hmem
  exact ⟨r, hr.1, hry⟩

/-- `μ` as a map of `[0, ∞)` to itself. -/
private def restrict (y : Set.Ici (0 : ℝ)) : Set.Ici (0 : ℝ) :=
  ⟨μ y, Set.mem_Ici.mpr (μ.nonneg (Set.mem_Ici.mp y.2))⟩

private lemma restrict_strictMono : StrictMono μ.restrict := by
  intro y z hyz
  exact μ.toClassKFun.strictMonoOn' y.2 z.2 (Subtype.coe_lt_coe.mpr hyz)

private lemma restrict_surjective : Function.Surjective μ.restrict := by
  intro y
  obtain ⟨r, hr, hry⟩ := μ.exists_apply_eq (Set.mem_Ici.mp y.2)
  exact ⟨⟨r, Set.mem_Ici.mpr hr⟩, Subtype.ext hry⟩

/-- The order isomorphism of `[0, ∞)` that `μ` is. -/
private noncomputable def orderIso : Set.Ici (0:ℝ) ≃o Set.Ici (0:ℝ) :=
  StrictMono.orderIsoOfSurjective μ.restrict μ.restrict_strictMono μ.restrict_surjective

/-- **The inverse `μ⁻¹` of a class-K∞ function** on `[0, ∞)` (junk `0`
off it). -/
noncomputable def inv (y : ℝ) : ℝ :=
  open Classical in if h : 0 ≤ y then (μ.orderIso.symm ⟨y, Set.mem_Ici.mpr h⟩ : ℝ) else 0

private lemma inv_of_nonneg {y : ℝ} (hy : 0 ≤ y) :
    μ.inv y = (μ.orderIso.symm ⟨y, Set.mem_Ici.mpr hy⟩ : ℝ) := by
  unfold inv
  rw [dif_pos hy]

lemma inv_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ μ.inv y := by
  rw [μ.inv_of_nonneg hy]
  exact Set.mem_Ici.mp (μ.orderIso.symm _).2

/-- `μ(μ⁻¹(y)) = y` for `y ≥ 0`. -/
lemma apply_inv {y : ℝ} (hy : 0 ≤ y) : μ (μ.inv y) = y := by
  rw [μ.inv_of_nonneg hy]
  have hinverse := μ.orderIso.apply_symm_apply ⟨y, Set.mem_Ici.mpr hy⟩
  have hrestrict : (μ.orderIso (μ.orderIso.symm ⟨y, Set.mem_Ici.mpr hy⟩) : ℝ)
      = μ (μ.orderIso.symm ⟨y, Set.mem_Ici.mpr hy⟩ : ℝ) := rfl
  rw [← hrestrict, hinverse]

/-- `μ⁻¹(μ(r)) = r` for `r ≥ 0`. -/
lemma inv_apply {r : ℝ} (hr : 0 ≤ r) : μ.inv (μ r) = r := by
  have hleft_inverse := μ.apply_inv (μ.nonneg hr)
  exact μ.toClassKFun.strictMonoOn'.injOn
    (Set.mem_Ici.mpr (μ.inv_nonneg (μ.nonneg hr))) (Set.mem_Ici.mpr hr)
    hleft_inverse

lemma inv_zero : μ.inv 0 = 0 := by
  have hinv_zero := μ.inv_apply le_rfl
  rw [show μ 0 = 0 from μ.map_zero'] at hinv_zero
  exact hinv_zero

lemma inv_strictMonoOn : StrictMonoOn μ.inv (Set.Ici 0) := by
  intro y hy z hz hyz
  by_contra hinv_not_lt
  push Not at hinv_not_lt
  have himage_le :=
    μ.mono (μ.inv_nonneg (Set.mem_Ici.mp hz)) hinv_not_lt
  rw [μ.apply_inv (Set.mem_Ici.mp hz), μ.apply_inv (Set.mem_Ici.mp hy)] at himage_le
  exact absurd hyz (not_lt.mpr himage_le)

lemma inv_mono {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) : μ.inv y ≤ μ.inv z :=
  μ.inv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hy) (Set.mem_Ici.mpr (hy.trans hyz)) hyz

/-- "Apply `μ⁻¹` to both sides": `μ(r) ≤ y` gives `r ≤ μ⁻¹(y)`. -/
lemma le_inv_of_apply_le {r y : ℝ} (hr : 0 ≤ r) (h : μ r ≤ y) : r ≤ μ.inv y := by
  have hy : 0 ≤ y := (μ.nonneg hr).trans h
  have hinv_le := μ.inv_mono (μ.nonneg hr) h
  rwa [μ.inv_apply hr] at hinv_le

lemma inv_continuousOn : ContinuousOn μ.inv (Set.Ici 0) := by
  rw [continuousOn_iff_continuous_restrict]
  have hrestricted_inv :
      (Set.Ici (0:ℝ)).restrict μ.inv = fun y => (μ.orderIso.symm y : ℝ) := by
    funext y
    simp only [Set.restrict_apply]
    rw [μ.inv_of_nonneg (Set.mem_Ici.mp y.2)]
  rw [hrestricted_inv]
  exact continuous_subtype_val.comp μ.orderIso.symm.continuous

end KinfFun

/-- A class-KL function `β(r, k)`: class K in `r` for each `k`,
nonincreasing in `k` and vanishing as `k → ∞` for each `r ≥ 0` —
`def:GAS`'s comparison function, on discrete time. -/
structure KLFun where
  toK : ℕ → ClassKFun
  antitone' : ∀ r : ℝ, 0 ≤ r → Antitone (fun k => toK k r)
  tendsto_zero' : ∀ r : ℝ, 0 ≤ r →
    Tendsto (fun k => toK k r) atTop (nhds 0)

namespace KLFun

/-- Application: `β r k`. -/
def apply (β : KLFun) (r : ℝ) (k : ℕ) : ℝ := β.toK k r

instance : CoeFun KLFun (fun _ => ℝ → ℕ → ℝ) := ⟨KLFun.apply⟩

/-- The product form `β(r, k) = α(k)·r` from a positive antitone null
rate — how linearity turns a rate into a KL function (the paper's
`β(r,k) = rα(k)`). -/
noncomputable def ofRate (α : ℕ → ℝ) (hpos : ∀ k, 0 < α k)
    (hanti : Antitone α) (h0 : Tendsto α atTop (nhds 0)) : KLFun where
  toK := fun k =>
    { toFun := fun r => α k * r
      map_zero' := by ring
      strictMonoOn' := by
        intro r _ s _ hrs
        exact mul_lt_mul_of_pos_left hrs (hpos k)
      continuousOn' := (continuous_const.mul continuous_id).continuousOn }
  antitone' := by
    intro r hr j k hjk
    exact mul_le_mul_of_nonneg_right (hanti hjk) hr
  tendsto_zero' := by
    intro r _
    simpa using h0.mul_const r

@[simp] lemma ofRate_apply (α : ℕ → ℝ) (hpos hanti h0) (r : ℝ) (k : ℕ) :
    (ofRate α hpos hanti h0 : ℝ → ℕ → ℝ) r k = α k * r := rfl

end KLFun

/-- **Monotonize a null rate**: every sequence tending to zero is
dominated by a positive, antitone null rate — the tail-supremum plus a
geometric cushion (the paper's `α(k) = sup_{j≥k}‖M(j)‖` step, made
positive). -/
lemma exists_antitone_rate {σ : ℕ → ℝ}
    (h0 : Tendsto σ atTop (nhds 0)) :
    ∃ α : ℕ → ℝ, (∀ k, 0 < α k) ∧ Antitone α ∧
      Tendsto α atTop (nhds 0) ∧ ∀ k, σ k ≤ α k := by
  classical
  set σ' : ℕ → ℝ := fun k => max (σ k) 0
  have hσ'0 : Tendsto σ' atTop (nhds 0) := by
    simpa using h0.max (tendsto_const_nhds (x := (0:ℝ))
      (f := atTop (α := ℕ)))
  have hσ'nn : ∀ k, 0 ≤ σ' k := fun k => le_max_right _ _
  obtain ⟨M, hM⟩ := hσ'0.bddAbove_range
  have hbdd : ∀ k, BddAbove (Set.range fun j => σ' (k + j)) := by
    intro k
    refine ⟨M, ?_⟩
    rintro x ⟨j, rfl⟩
    exact hM ⟨k + j, rfl⟩
  set α₀ : ℕ → ℝ := fun k => ⨆ j, σ' (k + j)
  have hα₀nn : ∀ k, 0 ≤ α₀ k := by
    intro k
    have hcurrent_le : σ' (k + 0) ≤ α₀ k := le_ciSup (hbdd k) 0
    have hcurrent_nonneg := hσ'nn (k + 0)
    linarith
  have hα₀anti : Antitone α₀ := by
    refine antitone_nat_of_succ_le fun k => ?_
    refine ciSup_le fun j => ?_
    rw [show k + 1 + j = k + (1 + j) from by omega]
    exact le_ciSup (hbdd k) (1 + j)
  have hα₀le : ∀ k, σ k ≤ α₀ k := by
    intro k
    have hle_clamped : σ k ≤ σ' k := le_max_left _ _
    have hcurrent_le : σ' (k + 0) ≤ α₀ k := le_ciSup (hbdd k) 0
    rw [add_zero] at hcurrent_le
    linarith
  have hα₀0 : Tendsto α₀ atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hσ'0) (ε / 2)
      (by linarith)
    refine ⟨N, fun k hk => ?_⟩
    have htail_le : α₀ k ≤ ε / 2 := by
      refine ciSup_le fun j => ?_
      have hterm_lt := hN (k + j) (by omega)
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (hσ'nn (k + j))] at hterm_lt
      exact hterm_lt.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hα₀nn k)]
    linarith
  refine ⟨fun k => α₀ k + (2⁻¹ : ℝ) ^ k, fun k => ?_, ?_, ?_, ?_⟩
  · have htail_nonneg := hα₀nn k
    have hcushion_pos : (0:ℝ) < (2⁻¹ : ℝ) ^ k := by positivity
    linarith
  · intro j k hjk
    have htail_anti := hα₀anti hjk
    have hcushion_anti : ((2:ℝ)⁻¹) ^ k ≤ (2⁻¹ : ℝ) ^ j :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk
    show α₀ k + (2⁻¹ : ℝ) ^ k ≤ α₀ j + (2⁻¹ : ℝ) ^ j
    linarith
  · have hcushion_zero : Tendsto (fun k => ((2:ℝ)⁻¹) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using hα₀0.add hcushion_zero
  · intro k
    have hdominated := hα₀le k
    have hcushion_pos : (0:ℝ) < (2⁻¹ : ℝ) ^ k := by positivity
    show σ k ≤ α₀ k + (2⁻¹ : ℝ) ^ k
    linarith

end LinearSystems
