module

public import QM.Coulomb.Compact.Symbol
public import QM.WaveOperators.Core
public import QM.WaveOperators.SmallSpectrum

/-!
# The same closed kinetic operator for the atomic and scattering models
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics SpaceDHilbertSpace MeasureTheory Filter Constants
open scoped InnerProductSpace Topology

open scoped SchwartzMap FourierTransform

variable (Q : SpaceDQuantumSystem 3)

/-- Free comparison particle with the physical constants of the atomic model. -/
def comparison : WaveOperators.Particle := ⟨ℏ, Q.m, Q.hm⟩

theorem comparison_energy (p : Space 3) :
    (comparison Q).energy p = kineticValue Q p := by
  rw [Compact.kinetic_radial, Compact.radialConst, WaveOperators.Particle.energy,
    WaveOperators.Particle.scale, comparison, div_eq_inv_mul]

theorem kinetic_test (f : 𝓢(Space 3, ℂ)) :
    Q.kineticOperator ⟨_,schwartz_kinetic Q f⟩ =
      schwartzIncl volume ((comparison Q).kineticTest f) := by
  obtain ⟨g,hg,he⟩ := kinetic_symbol Q f
  rw [hg]
  apply congrArg (schwartzIncl volume)
  have h : 𝓕 g = 𝓕 ((comparison Q).kineticTest f) := by
    ext ξ
    rw [he, WaveOperators.Particle.fourier_kineticTest, comparison_energy]
  simpa using congrArg (fun f : 𝓢(Space 3, ℂ) => 𝓕⁻ f) h

theorem kinetic_le_free : Q.kineticOperator ≤ (comparison Q).free 3 := by
  have hd : Q.kineticOperator.domain ≤ ((comparison Q).free 3).domain := by
    rw [kinetic_domain]
    rintro _ ⟨f,rfl⟩
    exact (comparison Q).mem_free_test f
  refine ⟨hd,?_⟩
  rintro ⟨x,hx⟩ ⟨y,hy⟩ he
  change x = y at he
  subst y
  obtain ⟨f,rfl⟩ : x ∈ SchwartzSubmodule 3 := kinetic_domain Q ▸ hx
  exact (kinetic_test Q f).trans ((comparison Q).free_test f).symm

theorem kinetic_eq_free : Q.kineticOperator.closure = (comparison Q).free 3 :=
  ((kinetic_essential Q).unique_self_adjoint_extension
    (kinetic_le_free Q) ((comparison Q).free_selfAdjoint 3)).symm

theorem kinetic_no_eigenvalues : Q.kineticOperator.closure.pointSpectrum = ∅ := by
  rw [kinetic_eq_free]
  exact (comparison Q).free_pointSpectrum 3

theorem kinetic_continuous_spectrum :
    Q.kineticOperator.closure.continuousSpectrum = Complex.ofReal '' Set.Ici (0:ℝ) := by
  rw [kinetic_eq_free]
  exact (comparison Q).free_continuousSpectrum 3

end QM.Coulomb
