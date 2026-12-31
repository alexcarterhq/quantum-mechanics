/-
The strongly continuous free Schrödinger group in frequency space.
-/
module

public import QM.Wave
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The free unitary group on L²

Pointwise multiplication by the free phase descends to equivalence classes.
We prove strong continuity for all states, then strong differentiability for
states whose energy times amplitude is square integrable. Dominated convergence
is applied to explicit representatives, allowing the exceptional null sets of
the L² representatives to depend on time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace QM.Wave

/-- The L² class of the flat frequency packet. -/
def bandVector (K : ℝ) : Hilbert := (band_memLp K).toLp (band K)

theorem bandVector_ae (K : ℝ) : bandVector K =ᵐ[volume] band K :=
  (band_memLp K).coeFn_toLp

@[simp] theorem norm_bandVector {K : ℝ} (hK : 0 < K) : ‖bandVector K‖ = 1 := by
  have h := isProbabilityMeasure_iff_real.mp (band_probability hK)
  rw [← born_congr (bandVector_ae K), born_mass] at h
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] using congrArg Real.sqrt h

/-- The finite band belongs to the maximal domain of multiplication by any
continuous function, including the energy and momentum polynomials. -/
theorem bandVector_mul_memLp (K : ℝ) {g : ℝ → ℂ} (hg : Continuous g) :
    MemLp (fun k => g k * bandVector K k) 2 volume := by
  let f : ℝ → ℂ := fun k => g k * (Real.sqrt K : ℂ)⁻¹
  have hf : Continuous f := hg.mul continuous_const
  have h : MemLp ((Icc 0 K).indicator f) 2 volume := by
    rw [memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet,
      memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
    exact (hf.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  refine h.ae_eq ?_
  filter_upwards [bandVector_ae K] with k hk
  by_cases hx : k ∈ Icc 0 K <;> simp [hk, f, band, hx]

/-- A dominated convergence criterion for L²-valued families. The representatives
`g i` can be chosen separately for each index. -/
theorem tendsto_of_dominated {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {v : ι → Hilbert} {v₀ : Hilbert} (g : ι → ℝ → ℂ) {bound : ℝ → ℂ}
    (hbound : MemLp bound 2 volume)
    (hrep : ∀ᶠ i in l, v i =ᵐ[volume] g i)
    (hle : ∀ᶠ i in l, ∀ᵐ k ∂volume, ‖g i k‖ ≤ ‖bound k‖)
    (hlim : ∀ᵐ k ∂volume, Tendsto (fun i => g i k) l (𝓝 (v₀ k))) :
    Tendsto v l (𝓝 v₀) := by
  have hd : Tendsto (fun i => ∫ k, ‖g i k - v₀ k‖ ^ 2) l
      (𝓝 (∫ _k : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun k => (‖bound k‖ + ‖v₀ k‖) ^ 2) ?_ ?_
      ((hbound.norm.add (Lp.memLp v₀).norm).integrable_sq) ?_
    · filter_upwards [hrep] with i hi
      have hgi : MemLp (g i) 2 volume := (Lp.memLp _).ae_eq hi
      exact ((hgi.sub (Lp.memLp v₀)).norm.integrable_sq).1
    · filter_upwards [hle] with i hi
      filter_upwards [hi] with k hk
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add hk le_rfl)) _
    · filter_upwards [hlim] with k hk
      simpa using ((hk.sub (tendsto_const_nhds (x := v₀ k))).norm.pow 2)
  rw [integral_zero] at hd
  have hsq : Tendsto (fun i => ‖v i - v₀‖ ^ 2) l (𝓝 0) := by
    refine hd.congr' ?_
    filter_upwards [hrep] with i hi
    rw [← born_mass, born_real (Lp.memLp _) MeasurableSet.univ, setIntegral_univ]
    apply integral_congr_ae
    filter_upwards [hi, Lp.coeFn_sub (v i) v₀] with k hk hs
    simp only [hs, Pi.sub_apply, hk]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

namespace FreeParticle

variable (P : FreeParticle)

/-- Evolution in frequency space as an operation on L² classes. -/
def evolveL2 (t : ℝ) (ψ : Hilbert) : Hilbert :=
  (P.evolve_memLp t (Lp.memLp ψ)).toLp (P.evolve t ψ)

theorem evolveL2_ae (t : ℝ) (ψ : Hilbert) :
    P.evolveL2 t ψ =ᵐ[volume] P.evolve t ψ :=
  (P.evolve_memLp t (Lp.memLp ψ)).coeFn_toLp

@[simp] theorem evolveL2_zero (ψ : Hilbert) : P.evolveL2 0 ψ = ψ := by
  apply Lp.ext
  simpa only [evolve_zero] using P.evolveL2_ae 0 ψ

theorem evolveL2_add (t u : ℝ) (ψ : Hilbert) :
    P.evolveL2 (t + u) ψ = P.evolveL2 t (P.evolveL2 u ψ) := by
  apply Lp.ext
  refine (P.evolveL2_ae _ _).trans ?_
  rw [P.evolve_add]
  exact ((P.evolveL2_ae _ _).trans (P.evolve_congr t (P.evolveL2_ae u ψ))).symm

@[simp] theorem norm_evolveL2 (t : ℝ) (ψ : Hilbert) : ‖P.evolveL2 t ψ‖ = ‖ψ‖ := by
  apply Lp.norm_eq_norm_of_ae_eq
  filter_upwards [P.evolveL2_ae t ψ] with k hk
  rw [hk, norm_evolve]

theorem evolveL2_add_state (t : ℝ) (ψ φ : Hilbert) :
    P.evolveL2 t (ψ + φ) = P.evolveL2 t ψ + P.evolveL2 t φ := by
  apply Lp.ext
  filter_upwards [P.evolveL2_ae t (ψ + φ), Lp.coeFn_add ψ φ,
    Lp.coeFn_add (P.evolveL2 t ψ) (P.evolveL2 t φ), P.evolveL2_ae t ψ, P.evolveL2_ae t φ]
    with k h₁ h₂ h₃ h₄ h₅
  simp only [h₁, h₃, Pi.add_apply, h₄, h₅, evolve, h₂, mul_add]

theorem evolveL2_smul (t : ℝ) (c : ℂ) (ψ : Hilbert) :
    P.evolveL2 t (c • ψ) = c • P.evolveL2 t ψ := by
  apply Lp.ext
  filter_upwards [P.evolveL2_ae t (c • ψ), Lp.coeFn_smul c ψ,
    Lp.coeFn_smul c (P.evolveL2 t ψ), P.evolveL2_ae t ψ] with k h₁ h₂ h₃ h₄
  simp only [h₁, h₃, Pi.smul_apply, h₄, evolve, h₂, smul_eq_mul, mul_left_comm]

/-- Free evolution is complex linear, norm-preserving and invertible by time reversal. -/
def frequencyFlow (t : ℝ) : Hilbert ≃ₗᵢ[ℂ] Hilbert where
  toFun := P.evolveL2 t
  invFun := P.evolveL2 (-t)
  left_inv ψ := by rw [← P.evolveL2_add, neg_add_cancel, evolveL2_zero]
  right_inv ψ := by rw [← P.evolveL2_add, add_neg_cancel, evolveL2_zero]
  map_add' := P.evolveL2_add_state t
  map_smul' := P.evolveL2_smul t
  norm_map' := P.norm_evolveL2 t

theorem frequencyFlow_ae (t : ℝ) (ψ : Hilbert) :
    P.frequencyFlow t ψ =ᵐ[volume] P.evolve t ψ :=
  P.evolveL2_ae t ψ

@[simp] theorem frequencyFlow_zero (ψ : Hilbert) : P.frequencyFlow 0 ψ = ψ :=
  P.evolveL2_zero ψ

theorem frequencyFlow_add (t u : ℝ) (ψ : Hilbert) :
    P.frequencyFlow (t + u) ψ = P.frequencyFlow t (P.frequencyFlow u ψ) :=
  P.evolveL2_add t u ψ

/-- The multiplier for the time derivative at zero in the Schrödinger convention. -/
def velocity (ψ : ℝ → ℂ) : ℝ → ℂ :=
  fun k => (-Complex.I / P.hbar) * (P.energy k * ψ k)

/-- Each mode solves the scalar Schrödinger equation. -/
theorem evolve_hasDerivAt (ψ : ℝ → ℂ) (t k : ℝ) :
    HasDerivAt (fun u => P.evolve u ψ k) (P.evolve t (P.velocity ψ) k) t := by
  have hd := ((((hasDerivAt_id' t).neg.mul_const (P.energy k)).div_const P.hbar
    ).ofReal_comp.mul_const Complex.I).cexp.mul_const (ψ k)
  have he : P.evolve t (P.velocity ψ) k =
      P.phase t k * (((-1 * P.energy k / P.hbar : ℝ) : ℂ) * Complex.I) * ψ k := by
    simp only [evolve, velocity, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_one]
    ring
  rw [he]
  exact hd

/-- Strong continuity on the whole Hilbert space has no finite-energy prerequisite. -/
theorem frequencyFlow_continuous (ψ : Hilbert) :
    Continuous fun t => P.frequencyFlow t ψ := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  refine tendsto_of_dominated (fun u => P.evolve u ψ) (Lp.memLp ψ)
    (Eventually.of_forall fun u => P.frequencyFlow_ae u ψ)
    (Eventually.of_forall fun u => Eventually.of_forall fun k => (P.norm_evolve u ψ k).le) ?_
  filter_upwards [P.frequencyFlow_ae t ψ] with k hk
  rw [hk]
  exact (P.evolve_hasDerivAt ψ t k).continuousAt

/-- The difference quotient of a mode is bounded by its initial speed.
This bound stays valid at arbitrarily high frequencies. -/
theorem evolve_slope_le (ψ : ℝ → ℂ) (t u k : ℝ) (hu : u ≠ t) :
    ‖slope (fun v => P.evolve v ψ k) t u‖ ≤ ‖P.velocity ψ k‖ := by
  have h : ‖P.evolve u ψ k - P.evolve t ψ k‖ ≤ ‖P.velocity ψ k‖ * ‖u - t‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun v => P.evolve v ψ k) (f' := fun v => P.evolve v (P.velocity ψ) k)
      (fun v _ => (P.evolve_hasDerivAt ψ v k).hasDerivWithinAt)
      (fun v _ => (P.norm_evolve v _ k).le)
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (mem_univ t) (mem_univ u)
  rw [slope_def_module, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hu))]
  exact h.trans_eq (mul_comm _ _)

theorem frequencyFlow_slope_ae (ψ : Hilbert) (t u : ℝ) :
    slope (fun v => P.frequencyFlow v ψ) t u =ᵐ[volume]
      fun k => slope (fun v => P.evolve v ψ k) t u := by
  rw [slope_def_module]
  filter_upwards [Lp.coeFn_smul (u - t)⁻¹ (P.frequencyFlow u ψ - P.frequencyFlow t ψ),
    Lp.coeFn_sub (P.frequencyFlow u ψ) (P.frequencyFlow t ψ),
    P.frequencyFlow_ae u ψ, P.frequencyFlow_ae t ψ] with k h₁ h₂ h₃ h₄
  simp only [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃, h₄, slope_def_module]

/-- On the generator domain the derivative exists in Hilbert norm. -/
theorem frequencyFlow_hasDerivAt (ψ : Hilbert)
    (hψ : MemLp (P.velocity ψ) 2 volume) (t : ℝ) :
    HasDerivAt (fun u => P.frequencyFlow u ψ)
      (P.frequencyFlow t (hψ.toLp (P.velocity ψ))) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine tendsto_of_dominated (fun u k => slope (fun v => P.evolve v ψ k) t u)
    hψ (Eventually.of_forall (P.frequencyFlow_slope_ae ψ t)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact Eventually.of_forall fun k => P.evolve_slope_le ψ t u k hu
  · have he := (P.frequencyFlow_ae t _).trans (P.evolve_congr t hψ.coeFn_toLp)
    filter_upwards [he] with k hk
    rw [hk]
    exact (P.evolve_hasDerivAt ψ t k).tendsto_slope

end FreeParticle
end QM.Wave

end
