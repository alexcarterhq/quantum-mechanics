module

public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Physlib.QuantumMechanics.HilbertSpaces.SpaceD.Fourier
public import Physlib.QuantumMechanics.Operators.SpectralTheory.KatoRellich
public import PhyslibAlpha.QuantumMechanics.Hydrogen.BoundStatesAdjoint
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Essential self-adjointness on a Schwartz core

For a smooth real Fourier symbol, the shifted operators have dense range.
Indeed, each compactly supported smooth Fourier profile can be divided by
the symbol minus a nonreal number, without losing compact support or smoothness.
This argument applies to the free kinetic operator in any finite dimension.
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics SpaceDHilbertSpace Space MeasureTheory Constants
open scoped SchwartzMap FourierTransform LineDeriv InnerProductSpace ContDiff

variable {d : ℕ}

private theorem quotient_profile (a : Space d → ℝ) (ha : ContDiff ℝ ∞ a)
    (z : ℂ) (hz : z.im ≠ 0) (f : 𝓢(Space d, ℂ)) (hf : HasCompactSupport (f : Space d → ℂ)) :
    ∃ g : 𝓢(Space d, ℂ), ∀ ξ, ((a ξ : ℂ) - z) * g ξ = f ξ := by
  let b := fun ξ => (a ξ : ℂ) - z
  have hb : ∀ ξ, b ξ ≠ 0 := by
    intro ξ he
    have heq : (a ξ : ℂ) = z := sub_eq_zero.mp he
    exact hz (by rw [← heq, Complex.ofReal_im])
  have hs : ContDiff ℝ ∞ b := (Complex.ofRealCLM.contDiff.comp ha).sub contDiff_const
  have hd : ContDiff ℝ ∞ (fun ξ => f ξ * (b ξ)⁻¹) :=
    (f.smooth ⊤).mul (hs.inv hb)
  have hc : HasCompactSupport (fun ξ => f ξ * (b ξ)⁻¹) := hf.mul_right
  refine ⟨hc.toSchwartzMap hd, fun ξ => ?_⟩
  change b ξ * (f ξ * (b ξ)⁻¹) = f ξ
  rw [mul_left_comm, mul_inv_cancel₀ (hb ξ), mul_one]

/-- A criterion for a constant-coefficient differential operator to be
essentially self-adjoint. All hypotheses concern its action on test functions. -/
theorem essential_of_fourier (T : SpaceDHilbertSpace d →ₗ.[ℂ] SpaceDHilbertSpace d)
    (hs : T.IsSymmetric)
    (hdom : ∀ f, schwartzIncl volume f ∈ T.domain)
    (a : Space d → ℝ) (ha : ContDiff ℝ ∞ a)
    (action : ∀ f, ∃ g : 𝓢(Space d, ℂ),
      T ⟨schwartzIncl volume f, hdom f⟩ = schwartzIncl volume g ∧
        ∀ ξ, 𝓕 g ξ = (a ξ : ℂ) * 𝓕 f ξ) :
    T.IsEssentiallySelfAdjoint := by
  have hinc : DenseRange (schwartzIncl (d := d) volume) := SchwartzSubmodule.dense d volume
  have hd : T.HasDenseDomain :=
    hinc.mono (Set.range_subset_iff.mpr hdom)
  have hdef (z : ℂ) (hz : z.im ≠ 0) : T.defectNumber z = 0 := by
    apply LinearPMap.defectNumber_eq_zero_iff_dense.mpr
    have hc := hinc.dense_image (schwartzIncl volume).continuous
      (SchwartzMap.dense_hasCompactSupport (E := Space d) (F := ℂ))
    have hv := (fourierUnitary d).symm.surjective.denseRange.dense_image
      (fourierUnitary d).symm.continuous hc
    apply hv.mono
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    obtain ⟨g, hg⟩ := quotient_profile a ha z hz f hf
    let u : 𝓢(Space d, ℂ) := 𝓕⁻ g
    have hu : 𝓕 u = g := FourierInvPair.fourier_fourierInv_eq g
    obtain ⟨v, hv, hsymbol⟩ := action u
    have hx : schwartzIncl volume u ∈ (T - z • 1).domain :=
      ⟨hdom u, Submodule.mem_top⟩
    refine ⟨⟨_, hx⟩, ?_⟩
    change T ⟨schwartzIncl volume u, hdom u⟩ - z • schwartzIncl volume u =
      (fourierUnitary d).symm (schwartzIncl volume f)
    rw [hv]
    apply (fourierUnitary d).injective
    rw [LinearIsometryEquiv.apply_symm_apply, map_sub, map_smul, fourierUnitary_apply,
      fourierUnitary_apply, schwartzIncl_fourier_eq, schwartzIncl_fourier_eq,
      ← map_smul, ← map_sub]
    apply congrArg (schwartzIncl volume)
    ext ξ
    rw [_root_.sub_apply, _root_.smul_apply, smul_eq_mul,
      hsymbol, hu, ← sub_mul, hg]
  exact hs.isEssentiallySelfAdjoint_of_defectNumber_eq_zero hd
    (hdef _ (by simp)) (hdef _ (by simp))

/-- In the Fourier convention with phase −2πi x·ξ, a momentum component
is multiplication by 2πħ times the corresponding frequency coordinate. -/
def momentumValue (i : Fin d) (ξ : Space d) : ℝ :=
  2 * Real.pi * (ℏ : ℝ) * ⟪ξ, basis i⟫_ℝ

theorem fourier_momentum (i : Fin d) (f : 𝓢(Space d, ℂ)) (ξ : Space d) :
    𝓕 (𝐩 i f) ξ = (momentumValue i ξ : ℂ) * 𝓕 f ξ := by
  have hop : 𝐩 i f = (-Complex.I * ((ℏ : ℝ) : ℂ)) • (∂_{basis i} f) := rfl
  have ht : (inner ℝ · (basis i)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (basis i)).hasTemperateGrowth
  rw [hop, FourierTransform.fourier_smul, SchwartzMap.fourier_lineDerivOp_eq,
    _root_.smul_apply, _root_.smul_apply, SchwartzMap.smulLeftCLM_apply_apply ht,
    Complex.real_smul, smul_eq_mul, smul_eq_mul, momentumValue]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem momentum_essential (i : Fin d) : (𝓟 i).IsEssentiallySelfAdjoint := by
  apply essential_of_fourier _ (momentumOperator_isSymmetric i)
    (fun f => (schwartzEquiv volume f).2) (momentumValue i)
  · unfold momentumValue
    fun_prop
  · intro f
    exact ⟨𝐩 i f, PhyslibAlpha.Hydrogen.momentumOperator_apply_schwartzEquiv i f,
      fourier_momentum i f⟩

theorem momentum_sq_symmetric :
    (momentumSqOperator (d := d)).IsSymmetric := by
  rw [momentumSqOperator_eq]
  apply LinearPMap.IsSymmetric.sum
  intro i x y
  have hi := momentumOperator_isSymmetric i
  exact (hi ⟨𝓟 i x, momentumOperator_range i x⟩ y).trans
    (hi x ⟨𝓟 i y, momentumOperator_range i y⟩)

variable (Q : SpaceDQuantumSystem d)

theorem kinetic_domain : Q.kineticOperator.domain = SchwartzSubmodule d := by
  rw [SpaceDQuantumSystem.kineticOperator_eq, LinearPMap.smul_domain, momentumSqOperator_domain_eq]

theorem kinetic_action (f : 𝓢(Space d, ℂ)) (hf : schwartzIncl volume f ∈ Q.kineticOperator.domain) :
    Q.kineticOperator ⟨_, hf⟩ =
      schwartzIncl volume ((((2 * Q.m : ℝ)⁻¹ : ℝ) : ℂ) • (∑ i, 𝐩 i (𝐩 i f))) := by
  rw [map_smul]
  have hm : schwartzIncl volume f ∈ (momentumSqOperator (d := d)).domain := by
    rw [momentumSqOperator_domain_eq]
    exact (schwartzEquiv volume f).2
  change (((2 * Q.m : ℝ)⁻¹ : ℝ) : ℂ) • momentumSqOperator ⟨_, hm⟩ = _
  exact congrArg (fun u : SpaceDHilbertSpace d => (((2 * Q.m : ℝ)⁻¹ : ℝ) : ℂ) • u)
    (PhyslibAlpha.Hydrogen.momentumSqOperator_apply_schwartzEquiv f hm)

def kineticValue (ξ : Space d) : ℝ :=
  (2 * Q.m)⁻¹ * ∑ i, momentumValue i ξ ^ 2

theorem schwartz_kinetic (f : 𝓢(Space d, ℂ)) :
    schwartzIncl volume f ∈ Q.kineticOperator.domain := by
  rw [kinetic_domain]
  exact (schwartzEquiv volume f).2

theorem kinetic_symbol (f : 𝓢(Space d, ℂ)) :
    ∃ g : 𝓢(Space d, ℂ),
      Q.kineticOperator ⟨_, schwartz_kinetic Q f⟩ = schwartzIncl volume g ∧
      ∀ ξ, 𝓕 g ξ = (kineticValue Q ξ : ℂ) * 𝓕 f ξ := by
  refine ⟨_, kinetic_action Q f (schwartz_kinetic Q f), fun ξ => ?_⟩
  rw [FourierTransform.fourier_smul, FourierTransform.fourier_sum, _root_.smul_apply,
    smul_eq_mul, kineticValue, Complex.ofReal_mul, Complex.ofReal_sum, mul_assoc]
  congr 1
  rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [fourier_momentum, fourier_momentum, Complex.ofReal_pow, sq, mul_assoc]

theorem kinetic_essential : Q.kineticOperator.IsEssentiallySelfAdjoint := by
  have hs : Q.kineticOperator.IsSymmetric :=
    momentum_sq_symmetric.smul (Complex.conj_ofReal _)
  refine essential_of_fourier _ hs (schwartz_kinetic Q) (kineticValue Q) ?_ (kinetic_symbol Q)
  unfold kineticValue momentumValue
  fun_prop

end QM.Coulomb
