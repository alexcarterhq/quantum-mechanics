module

public import QM.WaveOperators.Potential
public import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Tactic.Ring

/-!
# The physical differential expression and its Schwartz core

The Fourier kinetic energy acts as `−ℏ² Δ/(2m)` on Schwartz functions.
The restrictions of both free and interacting operators to this common
test domain are essentially self-adjoint. Thus the adjoint of the formal
test operator is exactly the self-adjoint Hamiltonian used for scattering.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter QuantumMechanics SpaceDHilbertSpace Real
open scoped SchwartzMap FourierTransform Laplacian ContDiff

namespace QM.WaveOperators.Particle

variable (P : Particle) {n : ℕ}

/-- The kinetic differential expression on Schwartz test functions. -/
def kineticTest (f : 𝓢(Space n, ℂ)) : 𝓢(Space n, ℂ) :=
  ((-(P.h.val ^ 2 / (2 * P.mass)) : ℝ) : ℂ) • Δ f

theorem fourier_kineticTest (f : 𝓢(Space n, ℂ)) (ξ : Space n) :
    𝓕 (P.kineticTest f) ξ = (P.energy ξ : ℂ) * 𝓕 f ξ := by
  have ht : (fun x : Space n => ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
  rw [kineticTest, FourierTransform.fourier_smul,
    SchwartzMap.laplacian_eq_fourierMultiplierCLM, FourierTransform.fourier_smul,
    SchwartzMap.fourierMultiplierCLM_apply, FourierInvPair.fourier_fourierInv_eq,
    _root_.smul_apply, _root_.smul_apply, SchwartzMap.smulLeftCLM_apply_apply ht]
  simp only [Complex.real_smul, smul_eq_mul, energy, scale]
  push_cast
  ring

private theorem test_symbol (f : 𝓢(Space n, ℂ)) :
    fourierUnitary n (schwartzIncl volume (P.kineticTest f)) =ᵐ[volume]
      fun ξ => (P.energy ξ : ℂ) * fourierUnitary n (schwartzIncl volume f) ξ := by
  rw [fourierUnitary_apply, fourierUnitary_apply, schwartzIncl_fourier_eq,
    schwartzIncl_fourier_eq]
  filter_upwards [SchwartzSubmodule.schwartzEquiv_coe_ae (μ := volume) (𝓕 (P.kineticTest f)),
    SchwartzSubmodule.schwartzEquiv_coe_ae (μ := volume) (𝓕 f)] with ξ h₁ h₂
  exact h₁.trans ((P.fourier_kineticTest f ξ).trans (congrArg ((P.energy ξ : ℂ) * ·) h₂.symm))

theorem mem_free_test (f : 𝓢(Space n, ℂ)) :
    schwartzIncl volume f ∈ (P.free n).domain :=
  (P.mem_free _).mpr ((Lp.memLp _).ae_eq (P.test_symbol f))

theorem free_test (f : 𝓢(Space n, ℂ)) :
    P.free n ⟨_, P.mem_free_test f⟩ = schwartzIncl volume (P.kineticTest f) := by
  apply (fourierUnitary n).injective
  apply Lp.ext
  exact (P.fourier_free ⟨_, P.mem_free_test f⟩).trans (P.test_symbol f).symm

/-- The restriction of `K` to Schwartz functions. -/
def freeCore (n : ℕ) := (P.free n).domRestrict (SchwartzSubmodule n)

theorem mem_freeCore_test (f : 𝓢(Space n, ℂ)) :
    schwartzIncl volume f ∈ (P.freeCore n).domain :=
  ⟨(schwartzEquiv volume f).2, P.mem_free_test f⟩

theorem freeCore_domain (n : ℕ) : (P.freeCore n).domain = SchwartzSubmodule n := by
  rw [freeCore, LinearPMap.domRestrict_domain]
  apply inf_eq_left.mpr
  rintro _ ⟨f, rfl⟩
  exact P.mem_free_test f

theorem freeCore_essential (n : ℕ) : (P.freeCore n).IsEssentiallySelfAdjoint := by
  apply Coulomb.essential_of_fourier _
    ((LinearPMap.IsSelfAdjoint.isSymmetric (P.free_selfAdjoint n)).of_le
      LinearPMap.domRestrict_le)
    P.mem_freeCore_test P.energy (contDiff_const.mul (contDiff_norm_sq ℝ))
  intro f
  exact ⟨_, P.free_test f, P.fourier_kineticTest f⟩

theorem free_closure (n : ℕ) : (P.freeCore n).closure = P.free n :=
  ((P.freeCore_essential n).unique_self_adjoint_extension
    LinearPMap.domRestrict_le (P.free_selfAdjoint n)).symm

variable (V : Potential)

def totalCore := P.freeCore 3 + V.op

theorem mem_totalCore_test (f : 𝓢(Space 3, ℂ)) :
    schwartzIncl volume f ∈ (P.totalCore V).domain :=
  ⟨P.mem_freeCore_test f, V.domain_le P (P.mem_free_test f)⟩

theorem totalCore_domain : (P.totalCore V).domain = SchwartzSubmodule 3 := by
  have hd : (P.freeCore 3).domain ≤ V.op.domain :=
    le_trans LinearPMap.domRestrict_le.1 (V.domain_le P)
  rw [totalCore, LinearPMap.add_domain, inf_eq_left.mpr hd, P.freeCore_domain]

theorem totalCore_essential : (P.totalCore V).IsEssentiallySelfAdjoint := by
  obtain ⟨a, b, ha, hrel⟩ := (V.perturbation P).bound
  have hd : (P.freeCore 3).domain ≤ V.op.domain :=
    le_trans LinearPMap.domRestrict_le.1 (V.domain_le P)
  exact (P.freeCore_essential 3).add_of_relBound (V.perturbation P).symmetric hd
    (b := b) ha (fun x hx => hrel x hx.2)

theorem totalCore_le : P.totalCore V ≤ P.total V := by
  refine ⟨fun _ hx => ⟨hx.1.2, hx.2⟩, ?_⟩
  rintro ⟨x,hx⟩ ⟨y,hy⟩ h
  change x = y at h
  subst y
  rfl

theorem total_closure : (P.totalCore V).closure = P.total V :=
  ((P.totalCore_essential V).unique_self_adjoint_extension (P.totalCore_le V)
    (P.total_selfAdjoint V)).symm

theorem total_adjoint : (P.totalCore V).adjoint = P.total V := by
  rw [← (P.totalCore_essential V).isUnbounded.adjoint_closure_eq_adjoint, P.total_closure]
  exact LinearPMap.isSelfAdjoint_def.mp (P.total_selfAdjoint V)

/-- The test action of the interacting Hamiltonian, a.e. in position. -/
theorem total_test (f : 𝓢(Space 3, ℂ)) :
    P.totalCore V ⟨_, P.mem_totalCore_test V f⟩ =ᵐ[volume] fun x =>
      ((-(P.h.val ^ 2 / (2 * P.mass)) : ℝ) : ℂ) * Δ (⇑f) x + (V.val x : ℂ) * f x := by
  let v : V.op.domain := ⟨_, V.domain_le P (P.mem_free_test f)⟩
  change P.free 3 ⟨_, P.mem_free_test f⟩ + V.op v =ᵐ[volume] _
  rw [P.free_test]
  filter_upwards [Lp.coeFn_add (schwartzIncl volume (P.kineticTest f)) (V.op v),
    SchwartzSubmodule.schwartzEquiv_coe_ae (μ := volume) (P.kineticTest f),
    multiplier_apply v, SchwartzSubmodule.schwartzEquiv_coe_ae (μ := volume) f]
    with x h₁ h₂ h₃ h₄
  have hv : (v : SpaceDHilbertSpace 3) x = f x := h₄
  have hk : schwartzIncl volume (P.kineticTest f) x = P.kineticTest f x := h₂
  rw [h₁, Pi.add_apply, hk, h₃, hv, kineticTest, _root_.smul_apply, smul_eq_mul,
    SchwartzMap.laplacian_apply]

end QM.WaveOperators.Particle
