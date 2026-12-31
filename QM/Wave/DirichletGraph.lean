module

public import QM.Wave.Dirichlet
public import QM.Wave.Spectrum

/-!
# Exact differential domain of the infinite well

For states ψ and χ, Hψ = χ is equivalent to a continuously differentiable
representative f of ψ, zero at both walls, whose derivative is a primitive
of the L² function −(2m/ℏ²)χ. The primitive identity ensures absolute
continuity on the interval and does not require a pointwise second derivative.

For the forward direction, test the sine expansion of χ against the
indicator of (0,x] and sum the integrated mode equations. For the converse,
zero belongs to the resolvent. Comparing with the preimage of χ reduces the
question to uniqueness for the homogeneous two-point boundary value problem.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ComplexInnerProductSpace ENNReal

namespace QM.Wave.Well

variable (Q : Well)

/-- The coefficient of the second spatial derivative in the Hamiltonian. -/
def kineticFactor : ℂ := -(Q.hbar : ℂ) ^ 2 / (2 * Q.mass)

theorem kineticFactor_ne_zero : Q.kineticFactor ≠ 0 := by
  have hh := Complex.ofReal_ne_zero.mpr Q.hbar_pos.ne'
  have hm := Complex.ofReal_ne_zero.mpr Q.mass_pos.ne'
  unfold kineticFactor
  exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hh)) (mul_ne_zero two_ne_zero hm)

private theorem mode_deriv_differentiable (n : ℕ) : Differentiable ℝ (deriv (Q.mode n)) := by
  let k := (Q.waveNumber (n + 1) : ℂ)
  have hd : deriv (Q.mode n) =
      fun x : ℝ => (Q.amplitude : ℂ) * (Complex.cos (k * x) * k) := by
    funext x
    have hk : HasDerivAt (fun z : ℂ => k * z) k (x : ℂ) := hasDerivAt_const_mul k
    exact (hk.csin.comp_ofReal.const_mul (Q.amplitude : ℂ)).deriv
  rw [hd]
  fun_prop

/-- Integrating the mode equation once. -/
theorem mode_primitive (n : ℕ) (x : ℝ) :
    Q.kineticFactor * (deriv (Q.mode n) x - deriv (Q.mode n) 0) =
      (Q.energy n : ℂ) * ∫ y in (0 : ℝ)..x, Q.mode n y := by
  have hd (y : ℝ) : HasDerivAt (fun t => Q.kineticFactor * deriv (Q.mode n) t)
      ((Q.energy n : ℂ) * Q.mode n y) y := by
    rw [← Q.differential_mode]
    exact ((Q.mode_deriv_differentiable n y).hasDerivAt).const_mul _
  have hi : IntervalIntegrable (fun y => (Q.energy n : ℂ) * Q.mode n y) volume 0 x :=
    (continuous_const.mul (Q.mode_continuous n) :
      Continuous fun y => (Q.energy n : ℂ) * Q.mode n y).intervalIntegrable 0 x
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y) hi, mul_sub]

private theorem interval_finite (x : ℝ) : Q.measure (Ioc 0 x) ≠ ⊤ := by
  apply ne_of_lt
  exact lt_of_le_of_lt (Measure.restrict_le_self _) measure_Ioc_lt_top

/-- Integration on (0,x] is a continuous linear form on the well state space. -/
private def intervalTest (x : ℝ) : Q.State :=
  indicatorConstLp 2 measurableSet_Ioc (Q.interval_finite x) (1 : ℂ)

private theorem interval_pair {x : ℝ} (hx : x ∈ Icc 0 Q.length) (ψ : Q.State) :
    ⟪Q.intervalTest x, ψ⟫ = ∫ y in (0 : ℝ)..x, ψ y := by
  rw [intervalTest, L2.inner_indicatorConstLp_one, intervalIntegral.integral_of_le hx.1]
  exact congrArg (fun μ => ∫ y, ψ y ∂μ)
    (Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right hx.2))

private theorem interval_pair_mode {x : ℝ} (hx : x ∈ Icc 0 Q.length) (n : ℕ) :
    ⟪Q.intervalTest x, Q.vector n⟫ = ∫ y in (0 : ℝ)..x, Q.mode n y := by
  rw [Q.interval_pair hx, intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
  exact integral_congr_ae ((Q.vector_ae n).filter_mono (ae_mono
    (Measure.restrict_mono (Ioc_subset_Ioc_right hx.2) le_rfl)))

/-- On the full closed operator domain, the derivative of the chosen
representative is an indefinite integral of the L² Hamiltonian image. -/
theorem representative_primitive (ψ : Q.hamiltonian.op.domain) {x : ℝ}
    (hx : x ∈ Icc 0 Q.length) :
    Q.kineticFactor * (deriv (Q.representative ψ) x - deriv (Q.representative ψ) 0) =
      ∫ y in (0 : ℝ)..x, Q.hamiltonian.op ψ y := by
  have h₁ := ((Q.representative_deriv_hasSum ψ x).sub
    (Q.representative_deriv_hasSum ψ 0)).mul_left Q.kineticFactor
  have h₂ := Q.system.modes.hasSum_inner_mul_inner (Q.intervalTest x) (Q.hamiltonian.op ψ)
  rw [Q.interval_pair hx] at h₂
  apply h₁.unique
  refine h₂.congr_fun ?_
  intro n
  rw [← HilbertBasis.repr_apply_apply Q.system.modes (Q.hamiltonian.op ψ),
    Q.system.coefficient, Q.system_level, Q.system_mode, Q.interval_pair_mode hx]
  rw [← mul_sub, mul_left_comm, Q.mode_primitive]
  ring

/-- The Dirichlet differential equation in integrated form. Requiring a C¹
extension to the line only fixes behavior on the closed interval. -/
def DifferentialPair (ψ χ : Q.State) : Prop :=
  ∃ f : ℝ → ℂ, ContDiff ℝ 1 f ∧ ⇑ψ =ᵐ[Q.measure] f ∧ f 0 = 0 ∧ f Q.length = 0 ∧
    ∀ x ∈ Icc 0 Q.length,
      Q.kineticFactor * (deriv f x - deriv f 0) = ∫ y in (0 : ℝ)..x, χ y

theorem differential_pair (ψ : Q.hamiltonian.op.domain) :
    Q.DifferentialPair (ψ : Q.State) (Q.hamiltonian.op ψ) :=
  ⟨Q.representative ψ, Q.representative_C1 ψ, Q.representative_ae ψ,
    Q.representative_left ψ, Q.representative_right ψ,
    fun _ hx => Q.representative_primitive ψ hx⟩


private theorem surjective_of_resolvent_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →ₗ.[ℂ] H) (hz : (0 : ℂ) ∉ T.spectrum) :
    Function.Surjective T.toFun := by
  have h₀ : (0 : ℂ) ∈ T.resolventSet' := by
    simpa only [LinearPMap.spectrum_eq, mem_compl_iff, not_not] using hz
  have hs := LinearMap.range_eq_top.mp (LinearPMap.mem_resolventSet'_iff.mp h₀).2.1
  intro χ
  obtain ⟨v, hv⟩ := hs χ
  let u : T.domain := ⟨v.val, v.property.1⟩
  refine ⟨u, ?_⟩
  change T u - (0 : ℂ) • (u : H) = χ at hv
  rwa [zero_smul, sub_zero] at hv

/-- The positive ground energy excludes zero from the spectrum. Hence
the inhomogeneous Dirichlet problem has a solution for every L² source. -/
theorem hamiltonian_surjective : Function.Surjective Q.hamiltonian.op.toFun := by
  apply surjective_of_resolvent_zero
  rw [Q.spectrum]
  rintro ⟨n, hn⟩
  exact Complex.ofReal_ne_zero.mpr (Q.energy_pos n).ne' hn

private theorem homogeneous_unique {f g : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0) (hfL : f Q.length = 0) (hgL : g Q.length = 0)
    (h : ∀ x ∈ Icc 0 Q.length, deriv f x - deriv f 0 = deriv g x - deriv g 0) :
    EqOn f g (Icc 0 Q.length) := by
  let c := deriv f 0 - deriv g 0
  have hd (x : ℝ) (hx : x ∈ Icc 0 Q.length) : HasDerivAt (f - g) c x := by
    have he : deriv f x - deriv g x = c := by
      dsimp only [c]
      exact sub_eq_sub_iff_sub_eq_sub.mp (h x hx)
    rw [← he]
    exact ((hf.differentiable one_ne_zero x).hasDerivAt).sub
      ((hg.differentiable one_ne_zero x).hasDerivAt)
  have ha (x : ℝ) (hx : x ∈ Icc 0 Q.length) : (x : ℂ) * c = f x - g x := by
    have hi : IntervalIntegrable (fun _ : ℝ => c) volume 0 x := intervalIntegrable_const
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f - g)
      (fun y hy => hd y (by
        rw [uIcc_of_le hx.1] at hy
        exact ⟨hy.1, hy.2.trans hx.2⟩)) hi
    simpa only [intervalIntegral.integral_const, sub_zero, Complex.real_smul, Pi.sub_apply,
      hf₀, hg₀] using he
  have hc : c = 0 := by
    have hl := ha Q.length (right_mem_Icc.mpr Q.length_pos.le)
    rw [hfL, hgL, sub_zero] at hl
    exact (mul_eq_zero.mp hl).resolve_left (Complex.ofReal_ne_zero.mpr Q.length_pos.ne')
  intro x hx
  apply sub_eq_zero.mp
  rw [← ha x hx, hc, mul_zero]

/-- There is at most one solution with the prescribed boundary values, as
an L² class. The proof uses pointwise uniqueness on the entire interval. -/
theorem differential_pair_unique {ψ η χ : Q.State}
    (hψ : Q.DifferentialPair ψ χ) (hη : Q.DifferentialPair η χ) : ψ = η := by
  obtain ⟨f, hf, h₁, hf₀, hfL, hfc⟩ := hψ
  obtain ⟨g, hg, h₂, hg₀, hgL, hgc⟩ := hη
  have he := Q.homogeneous_unique hf hg hf₀ hg₀ hfL hgL
    (fun x hx => mul_left_cancel₀ Q.kineticFactor_ne_zero ((hfc x hx).trans (hgc x hx).symm))
  apply Lp.ext
  refine h₁.trans (EventuallyEq.trans ?_ h₂.symm)
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 Q.length) measurableSet_Ioc] with x hx
  exact he (Ioc_subset_Icc_self hx)

/-- Exact graph equality. No smoothness or domain hypothesis is imposed on
either input L² class. -/
theorem graph_iff_differential_pair (ψ χ : Q.State) :
    (ψ, χ) ∈ Q.hamiltonian.op.graph ↔ Q.DifferentialPair ψ χ := by
  constructor
  · intro hg
    have hψ := LinearPMap.mem_domain_of_mem_graph hg
    have he := (LinearPMap.image_iff hψ).mpr hg
    rw [he]
    exact Q.differential_pair ⟨ψ, hψ⟩
  · intro h
    obtain ⟨v, hv⟩ := Q.hamiltonian_surjective χ
    change Q.hamiltonian.op v = χ at hv
    have he : ψ = (v : Q.State) := Q.differential_pair_unique h (hv ▸ Q.differential_pair v)
    rw [he, ← hv]
    exact Q.hamiltonian.op.mem_graph v

/-- Membership in the maximal Hamiltonian domain is equivalent to the
integrated second derivative condition with a square-integrable source. -/
theorem domain_iff_differential_pair (ψ : Q.State) :
    ψ ∈ Q.hamiltonian.op.domain ↔ ∃ χ : Q.State, Q.DifferentialPair ψ χ := by
  rw [LinearPMap.mem_domain_iff]
  exact exists_congr (Q.graph_iff_differential_pair ψ)

end QM.Wave.Well
