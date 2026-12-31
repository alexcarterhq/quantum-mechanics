module

public import QM.Coulomb.FreeBridge
public import QM.Coulomb.Domain
public import QM.WaveOperators.VelocityProjection
import Mathlib.Tactic.Ring

/-!
# Coulomb comparison with a logarithmic phase

Let `V(q) = −k/‖q‖` and `v(ξ) = 2πℏξ/m`. At signed time `s=±t`,
`t>0`, use in frequency space the unitary multiplier
`exp(∓i log(t) V(v(ξ))/ℏ)`. The signed screen pullback intertwines
`V(v)` with exactly `t V(q)`. This cancels the long-range contribution
in the derivative of a modified comparison trajectory.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants
open scoped Topology InnerProductSpace FourierTransform SchwartzMap ContDiff

namespace QM.WaveOperators.Dollard

local notation "H" => SpaceDHilbertSpace 3
variable (A : HydrogenAtom 3) (d : Direction)

abbrev particle (A : HydrogenAtom 3) : Particle :=
  Coulomb.comparison A.toSpaceDQuantumSystem

abbrev atom (A : HydrogenAtom 3) : Dynamics H :=
  Dynamics.ofHamiltonian ℏ (Coulomb.hamiltonian A) (Coulomb.closure_self_adjoint A)

local notation "P" => particle A
local notation "F" => fourierUnitary 3

/-- The Coulomb energy evaluated along a free velocity ray at unit time. -/
def symbol (ξ : Space 3) : ℝ := A.potential ((P).velocity ξ)

theorem symbol_eq (ξ : Space 3) :
    symbol A ξ = -A.k * ‖(P).velocity ξ‖⁻¹ :=
  congrFun (HydrogenAtom.potential_eq A) _

theorem symbol_measurable : AEStronglyMeasurable (symbol A) volume := by
  have hm := (P).velocity_measurable 3
  simp_rw [show symbol A = (fun ξ => -A.k * ‖(P).velocity ξ‖⁻¹) from funext (symbol_eq A)]
  exact (measurable_const.mul hm.norm.inv).aestronglyMeasurable

theorem symbol_smooth {ξ : Space 3} (hξ : ξ ≠ 0) : ContDiffAt ℝ ∞ (symbol A) ξ := by
  have hn : (P).velocity ξ ≠ 0 := smul_ne_zero (P).velocityScale_pos.ne' hξ
  have hc : ContDiffAt ℝ ∞ ((P).velocity (n := 3)) ξ := by
    unfold Particle.velocity
    fun_prop
  rw [show symbol A = (fun ξ => -A.k * ‖(P).velocity ξ‖⁻¹) from funext (symbol_eq A)]
  exact contDiffAt_const.mul ((hc.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn))

/-- Unit-parameter phase group on frequency space. -/
abbrev modifier : Dynamics H :=
  Dynamics.ofHamiltonian ℏ (multiplier (symbol A))
    (multiplier_selfAdjoint (symbol_measurable A))

theorem modifier_ae (r : ℝ) (u : H) :
    (modifier A).U r u =ᵐ[volume] fun ξ => phase ℏ r (symbol A ξ) * u ξ :=
  multiplier_evolve ℏ (symbol_measurable A) r u

/-- The input here is a frequency amplitude. -/
def profile (u : H) (t : ℝ) : H := (modifier A).U (d.time (Real.log t)) u

/-- The modified free comparison on position states. -/
def reference (t : ℝ) (x : H) : H :=
  ((P).reference 3).U (d.time t) ((F).symm (profile A d (F x) t))

theorem reference_norm (t : ℝ) (x : H) : ‖reference A d t x‖ = ‖x‖ := by
  simp only [reference, profile, Dynamics.norm, LinearIsometryEquiv.norm_map]

theorem reference_frequency (t : ℝ) (x : H) :
    F (reference A d t x) =ᵐ[volume] fun ξ =>
      phase ℏ (d.time t) ((P).energy ξ) *
        (phase ℏ (d.time (Real.log t)) (symbol A ξ) * F x ξ) := by
  rw [reference]
  refine ((P).free_frequency _ _).trans ?_
  rw [LinearIsometryEquiv.apply_symm_apply]
  filter_upwards [modifier_ae A (d.time (Real.log t)) (F x)] with ξ hξ
  rw [profile, hξ]
  rfl

/-- The initial position-space vector whose free evolution coincides
with the directly dilated and rephased frequency amplitude. -/
def prepare (t : ℝ) (u : H) : H :=
  (chirp 3).U (-(P).flight (d.time t)) ((F).symm u)

theorem prepare_screen {t : ℝ} (ht : 0 < t) (u : H) :
    ((P).reference 3).U (d.time t) (prepare A d t u) =
      (P).screen 3 (d.time_ne ht) u := by
  rw [(P).fresnel (d.time_ne ht), prepare, Dynamics.cancel',
    LinearIsometryEquiv.apply_symm_apply]

theorem symbol_screen {t : ℝ} (ht : 0 < t) (q : Space 3) :
    symbol A ((P).flight (d.time t) • q) = t * A.potential q := by
  rw [symbol_eq, Particle.velocity_flight, norm_smul, Real.norm_eq_abs, abs_inv,
    Direction.abs_time, abs_of_pos ht, mul_inv, inv_inv, HydrogenAtom.potential_eq]
  ring

/-- The multiplier on the comparison state is exactly the physical
Coulomb potential, up to the positive radial time factor. -/
theorem potential_screen {t : ℝ} (ht : 0 < t) (u : (multiplier (symbol A)).domain)
    (hu : (P).screen 3 (d.time_ne ht) (u : H) ∈ A.potentialOperator.domain) :
    (P).screen 3 (d.time_ne ht) (multiplier (symbol A) u) =
      (t : ℂ) • A.potentialOperator ⟨_, hu⟩ := by
  apply Lp.ext
  filter_upwards [(P).screen_ae (d.time_ne ht) (multiplier (symbol A) u),
    Lp.coeFn_smul (t : ℂ) (A.potentialOperator ⟨_,hu⟩),
    PhyslibAlpha.Hydrogen.potentialOperator_apply_ae A ⟨_,hu⟩,
    (P).screen_ae (d.time_ne ht) (u : H),
    (Measure.quasiMeasurePreserving_smul volume ((P).flight_ne (d.time_ne ht))).ae_eq_comp
      (multiplier_apply u)] with q h₁ h₂ h₃ h₄ h₅
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  change A.potentialOperator ⟨_,hu⟩ q = (A.potential q : ℂ) *
    (P).screen 3 (d.time_ne ht) (u : H) q at h₃
  change multiplier (symbol A) u ((P).flight (d.time t) • q) =
    (symbol A ((P).flight (d.time t) • q) : ℂ) *
      (u : H) ((P).flight (d.time t) • q) at h₅
  rw [Pi.smul_apply, smul_eq_mul, h₃, h₄, h₅, symbol_screen A d ht, Complex.ofReal_mul]
  ring

end QM.WaveOperators.Dollard
