module

public import QM.WaveOperators.DollardDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact cancellation in the Dollard comparison

The physical potential at the screen is exactly the generator of the
logarithmic phase divided by the positive time parameter. The sum of
these two terms is zero before any norm estimate or limit is taken.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants
open scoped Topology InnerProductSpace

namespace QM.WaveOperators.Dollard

/-- Strong product rule for a comparison family on moving vectors. -/
theorem moving_comparison {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] (V V₀ : Dynamics X) (d : Direction)
    {f : ℝ → X} {v w : X} {t : ℝ} (hf : HasDerivAt f v t)
    (hg : HasDerivAt (fun s => comparison V V₀ (d.time s) (f t)) w t) :
    HasDerivAt (fun s => comparison V V₀ (d.time s) (f s))
      (comparison V V₀ (d.time t) v + w) t := by
  have ht : Tendsto d.time (𝓝[≠] t) (𝓝 (d.time t)) :=
    tendsto_nhdsWithin_of_tendsto_nhds d.continuous.continuousAt
  have h := V.action_tendsto ht.neg (V₀.action_tendsto ht hf.tendsto_slope)
  rw [hasDerivAt_iff_tendsto_slope]
  refine (h.add hg.tendsto_slope).congr' (Eventually.of_forall fun s => ?_)
  change comparison V V₀ (d.time s) (_root_.slope f t s) +
    _root_.slope (fun r => comparison V V₀ (d.time r) (f t)) t s =
      _root_.slope (fun r => comparison V V₀ (d.time r) (f r)) t s
  simp only [slope_def_module]
  rw [ContinuousLinearMap.map_smul_of_tower, map_sub, ← smul_add, sub_add_sub_cancel]

local notation "H" => SpaceDHilbertSpace 3
variable (A : HydrogenAtom 3) (d : Direction)
local notation "P" => particle A
local notation "V" => atom A
local notation "U₀" => Particle.reference (particle A) 3

theorem atom_sum : Coulomb.hamiltonian A = (P).free 3 + A.potentialOperator := by
  rw [Coulomb.hamiltonian_eq_sum, Coulomb.kinetic_eq_free]

theorem atom_domain : (Coulomb.hamiltonian A).domain = ((P).free 3).domain := by
  rw [Coulomb.domain_eq_kinetic, Coulomb.kinetic_eq_free]

private theorem sum_sub {B C T : H →ₗ.[ℂ] H} (he : T = B + C) (x : H)
    (hx : x ∈ T.domain) (hb : x ∈ B.domain) :
    ∃ hc : x ∈ C.domain, T ⟨_,hx⟩ - B ⟨_,hb⟩ = C ⟨_,hc⟩ := by
  subst T
  refine ⟨hx.2, ?_⟩
  change B ⟨_,hb⟩ + C ⟨_,hx.2⟩ - B ⟨_,hb⟩ = _
  rw [add_sub_cancel_left]

theorem frozen_derivative {x : H} (hx : x ∈ ((P).free 3).domain) (t : ℝ) :
    ∃ hv : (U₀).U (d.time t) x ∈ A.potentialOperator.domain,
      HasDerivAt (fun s => comparison V U₀ (d.time s) x)
        (beta d • (V).U (-(d.time t)) (A.potentialOperator ⟨_,hv⟩)) t := by
  have h₀ : (U₀).U (d.time t) x ∈ ((P).free 3).domain :=
    Spectral.preserves_domain _ ((P).free_selfAdjoint 3) (P).h ⟨_,hx⟩ _
  have h₁ : (U₀).U (d.time t) x ∈ (Coulomb.hamiltonian A).domain := by
    rw [atom_domain]; exact h₀
  obtain ⟨hv, he⟩ := sum_sub (atom_sum A) _ h₁ h₀
  refine ⟨hv, ?_⟩
  rw [← he, beta, mul_smul, Complex.coe_smul]
  exact (compareAt_derivative ℏ (Coulomb.closure_self_adjoint A)
    ((P).free_selfAdjoint 3) ⟨_,hx⟩ (d.time t) h₁).scomp t (d.derivative t)

theorem potential_prepare {t : ℝ} (ht : 0 < t) (u : (multiplier (symbol A)).domain)
    (hu : (U₀).U (d.time t) (prepare A d t u) ∈ A.potentialOperator.domain) :
    (U₀).U (d.time t) (prepare A d t (multiplier (symbol A) u)) =
      (t : ℂ) • A.potentialOperator ⟨_,hu⟩ := by
  simp only [prepare_screen A d ht] at hu ⊢
  exact potential_screen A d ht u hu

namespace Test

variable (u : Test)

/-- Apply inverse Coulomb evolution to the screened modified profile. -/
def trajectory (t : ℝ) : H :=
  comparison V U₀ (d.time t) (u.prepared A d t)

theorem trajectory_derivative {t : ℝ} (ht : 0 < t) :
    HasDerivAt (u.trajectory A d)
      (comparison V U₀ (d.time t) (u.residual A d t)) t := by
  have hm : u.prepared A d t ∈ ((P).free 3).domain :=
    u.prepare_core A d ht (d.time (Real.log t))
  obtain ⟨hv, hf⟩ := frozen_derivative A d hm t
  have hd := moving_comparison V U₀ d (u.prepared_derivative A d ht) hf
  have he := potential_prepare A d ht ⟨_, u.mem_profile A d t⟩ hv
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [map_add, map_smul, comparison_apply, he, map_smul, smul_smul,
    div_mul_cancel₀ _ ht', neg_smul, add_comm] at hd
  erw [add_neg_cancel_left] at hd
  exact hd

theorem trajectory_speed {t : ℝ} (ht : 0 < t) :
    ‖deriv (u.trajectory A d) t‖ ≤ ((P).velocityScale⁻¹ * u.momentBound A) *
      ((1 + Real.log t ^ 2) / t ^ 2) := by
  rw [(u.trajectory_derivative A d ht).deriv, norm_comparison]
  exact u.residual_bound A d t

end Test
end QM.WaveOperators.Dollard
