module

public import QM.WaveOperators.Differential
public import QM.WaveOperators.WeakEvolution
public import QM.WaveOperators.ShortRange

/-!
# Schrödinger evolution and scattering boundary data in distributions

Every square-integrable initial state, including a state of infinite
kinetic energy, determines a unique norm-continuous solution of the
Schrödinger equation tested on Schwartz functions. Prescribing an
incoming or outgoing free asymptote also determines a unique solution.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter QuantumMechanics SpaceDHilbertSpace
open scoped SchwartzMap Laplacian InnerProductSpace Topology

namespace QM.WaveOperators.Particle

variable (P : Particle) (V : Potential)

private def zeroPotential : Potential := ⟨0, MemLp.zero⟩

private theorem zero_product (u : SpaceDHilbertSpace 3) :
    zeroPotential.product u = 0 := by
  ext1 f
  rw [Potential.product_apply]
  simp [zeroPotential]

/-- The free and interacting domains are exactly the `L²` vectors with
a square-integrable distributional Laplacian. -/
theorem laplacian_domain (u : SpaceDHilbertSpace 3) :
    (∃ y : SpaceDHilbertSpace 3, Lp.toTemperedDistribution y =
      Δ (Lp.toTemperedDistribution u)) ↔ u ∈ (P.free 3).domain := by
  let c : ℂ := ((-(P.h.val ^ 2 / (2 * P.mass)) : ℝ) : ℂ)
  have hc : c ≠ 0 := by
    have := P.h.2
    have := P.mass_pos
    exact Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (by positivity))
  have hs (z : ℂ) (x : SpaceDHilbertSpace 3) :
      Lp.toTemperedDistribution (z • x) = z • Lp.toTemperedDistribution x :=
    (Lp.toTemperedDistributionCLM ℂ volume 2).map_smul z x
  rw [← P.distributional_domain zeroPotential]
  simp only [expression, zero_product, add_zero]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨c • y, by rw [hs, hy]⟩
  · rintro ⟨y, hy⟩
    exact ⟨c⁻¹ • y, by rw [hs, hy, inv_smul_smul₀ hc]⟩

/-- A distributional solution is continuous in Hilbert norm. The
Schrödinger equation holds at every time against every Schwartz test.
No differentiability in Hilbert norm is assumed. -/
structure DistributionSolution (ψ : ℝ → SpaceDHilbertSpace 3) : Prop where
  continuous : Continuous ψ
  derivative : ∀ (f : 𝓢(Space 3, ℂ)) (t : ℝ),
    HasDerivAt (fun s => Lp.toTemperedDistribution (ψ s) f)
      ((-Complex.I / (P.h.val : ℂ)) * P.expression V (ψ t) f) t

variable {ψ : ℝ → SpaceDHilbertSpace 3}

theorem distributionSolution_iff :
    P.DistributionSolution V ψ ↔ WeakSolution P.h (P.totalCore V) ψ := by
  constructor
  · intro hd
    refine ⟨hd.continuous, fun x t => ?_⟩
    have hx : (x : SpaceDHilbertSpace 3) ∈ SchwartzSubmodule 3 := by
      rw [← P.totalCore_domain V]
      exact x.2
    obtain ⟨f, hf⟩ := hx
    have hx' : x = ⟨_, P.mem_totalCore_test V f⟩ := Subtype.ext hf.symm
    rw [hx']
    simpa only [pairing, expression_pairing] using! hd.derivative (conjugate f) t
  · intro hw
    refine ⟨hw.continuous, fun f t => ?_⟩
    rw [← conjugate_involution f]
    simp only [pairing, expression_pairing]
    exact hw.derivative ⟨_, P.mem_totalCore_test V (conjugate f)⟩ t

theorem distribution_evolve (x : SpaceDHilbertSpace 3) :
    P.DistributionSolution V (fun t => (P.interacting V).U t x) :=
  (P.distributionSolution_iff V).mpr
    (WeakSolution.evolve P.h (P.total_selfAdjoint V) (P.totalCore_le V) x)

/-- Every norm-continuous distributional trajectory is the unitary
orbit of its initial state. -/
theorem distribution_eq (hψ : P.DistributionSolution V ψ) :
    ψ = fun t => (P.interacting V).U t (ψ 0) :=
  WeakSolution.unique (P.totalCore_essential V) ((P.distributionSolution_iff V).mp hψ)
    ((P.distributionSolution_iff V).mp (P.distribution_evolve V (ψ 0)))
    ((P.interacting V).zero _).symm

theorem distribution_existsUnique (x : SpaceDHilbertSpace 3) :
    ∃! ψ, P.DistributionSolution V ψ ∧ ψ 0 = x := by
  refine ⟨_, ⟨P.distribution_evolve V x, (P.interacting V).zero x⟩, ?_⟩
  intro φ hφ
  simpa only [hφ.2] using P.distribution_eq V hφ.1

/-- The time primitive is in the full interacting operator domain. -/
theorem distribution_integrated (hψ : P.DistributionSolution V ψ) (t : ℝ) :
    ∃ ht : (∫ s in (0 : ℝ)..t, ψ s) ∈ (P.total V).domain,
      P.total V ⟨_, ht⟩ = (Complex.I * (P.h.val : ℂ)) • (ψ t - ψ 0) := by
  rw [← P.total_adjoint V]
  exact ((P.distributionSolution_iff V).mp hψ).integrated
    (P.totalCore_essential V).hasDenseDomain t

/-- The physical scattering state is uniquely characterized by the
distributional PDE and its free asymptote at one end of time. -/
theorem asymptotic_solution_iff (d : Direction) (x : SpaceDHilbertSpace 3) :
    P.DistributionSolution V ψ ∧
      Tendsto (fun t => ‖ψ (d.time t) - (P.reference 3).U (d.time t) x‖) atTop (𝓝 0) ↔
    ψ = fun t => (P.interacting V).U t ((P.wave V d).W x) := by
  constructor
  · rintro ⟨hψ, hlim⟩
    have he := P.distribution_eq V hψ
    rw [he] at hlim
    have h₀ := ((P.wave V d).asymptote_iff x (ψ 0)).mp hlim
    rw [h₀]
    exact he
  · rintro rfl
    exact ⟨P.distribution_evolve V _, P.wave_asymptotic V d x⟩

theorem asymptotic_existsUnique (d : Direction) (x : SpaceDHilbertSpace 3) :
    ∃! ψ, P.DistributionSolution V ψ ∧
      Tendsto (fun t => ‖ψ (d.time t) - (P.reference 3).U (d.time t) x‖) atTop (𝓝 0) :=
  ⟨_, (P.asymptotic_solution_iff V d x).mpr rfl,
    fun _ hψ => (P.asymptotic_solution_iff V d x).mp hψ⟩

end QM.WaveOperators.Particle
