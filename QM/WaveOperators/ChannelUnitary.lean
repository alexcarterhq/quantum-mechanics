module

public import QM.WaveOperators.CyclicMultiplier
public import QM.WaveOperators.DollardPrediction

/-!
# Unitary scattering in a single angular channel

A unitary preserving a cyclic subspace and commuting with all energy
events acts there by one unimodular Borel function of energy. The
harmonic channels reduce the Coulomb wave maps, so this statement
applies to the physical Dollard scattering operator.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QM.Spectral QM.Symmetry
open PhyslibAlpha.ProbabilisticTheory.QuantumMechanics WOTSpectralMeasure
open scoped Topology InnerProductSpace

namespace QM.WaveOperators

namespace Channel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T)
local notation "D" => resolution T sa

theorem BorelMultiplier.commutes (f : BorelMultiplier) {B : Set ℝ} (hb : MeasurableSet B)
    (x : H) : f.operator T sa (event T sa B x) = event T sa B (f.operator T sa x) := by
  let g := B.indicator (fun _ : ℝ => (1 : ℂ))
  have hg : Measurable g := measurable_const.indicator hb
  have bg : ∃ C : ℝ, ∀ r, ‖g r‖ ≤ C :=
    ⟨1, fun r => by by_cases hr : r ∈ B <;> simp [g, hr]⟩
  have h := boundedIntegral_mul D f.measurable hg f.bounded bg
  have h' := boundedIntegral_mul D hg f.measurable bg f.bounded
  have he : (D).boundedIntegral f.val f.measurable f.bounded * (D).boundedIntegral g hg bg =
      (D).boundedIntegral g hg bg * (D).boundedIntegral f.val f.measurable f.bounded := by
    rw [← h, ← h']
    congr 1
    exact mul_comm _ _
  rw [boundedIntegral_indicator D hb] at he
  exact DFunLike.congr_fun he x

theorem phase_on_cyclic (U : H →L[ℂ] H) (hu : U ∈ unitary (H →L[ℂ] H))
    (hc : ∀ B : Set ℝ, MeasurableSet B → ∀ x, U (event T sa B x) = event T sa B (U x))
    (v : H) (hv : U v ∈ eventSpan T sa v) :
    ∃ p : BorelMultiplier, (∀ r, ‖p.val r‖ = 1) ∧
      ∀ x ∈ eventSpan T sa v, U x = p.operator T sa x := by
  have he (B : Set ℝ) (hb : MeasurableSet B) : ‖event T sa B (U v)‖ = ‖event T sa B v‖ := by
    rw [← hc B hb]
    exact ContinuousLinearMap.norm_map_of_mem_unitary hu _
  obtain ⟨p,hp,hpv⟩ := BorelMultiplier.exists_phase_on_vector T sa v _ hv he
  have hle : eventSpan T sa v ≤ (U - p.operator T sa).ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (U - p.operator T sa).isClosed_ker
    rintro _ ⟨B,hb,rfl⟩
    change U (event T sa B v) - p.operator T sa (event T sa B v) = 0
    rw [hc B hb, p.commutes T sa hb, hpv, sub_self]
  exact ⟨p,hp,fun _ hx => sub_eq_zero.mp (hle hx)⟩

include sa in
theorem orthogonal_invariant {L : Submodule ℂ H} {E : ℝ} (he : (E : ℂ) ∈ T.resolventSet)
    (hr : ∀ x ∈ L, T.resolventLM (E : ℂ) x ∈ L) (x : H) (hx : x ∈ Lᗮ) :
    T.resolventLM (E : ℂ) x ∈ Lᗮ := by
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro y hy
  rw [← resolvent_symmetric T sa he]
  exact hx _ (hr _ hy)

end Channel

open QuantumMechanics SpaceDHilbertSpace PhyslibAlpha.Hydrogen QM.Coulomb

namespace Dollard.PartialWave

local notation "H" => SpaceDHilbertSpace 3
variable (A : HydrogenAtom 3) {l : ℕ} (P : harmonicSubmodule 3 l)
local notation "T" => Coulomb.hamiltonian A
local notation "K" => Particle.free (particle A) 3
local notation "hK" => Particle.free_selfAdjoint (particle A) 3

theorem wave_orthogonal (d : Direction) {x : H} (hx : x ∈ (space A P)ᗮ) :
    wave A d x ∈ (space A P)ᗮ :=
  wave_preserves A d (anchor_resolvent A) (anchor_free A) (space A P).isClosed_orthogonal
    (Channel.orthogonal_invariant T (closure_self_adjoint A) (anchor_resolvent A) (invariant A P))
    (Channel.orthogonal_invariant K hK (anchor_free A) (free_invariant A P)) hx

theorem back_mem (d : Direction) {x : H} (hx : x ∈ space A P) :
    back A d x ∈ space A P := by
  let : CompleteSpace (space A P) := (closed A P).completeSpace_coe
  have h : back A d x ∈ (space A P)ᗮᗮ := by
    rw [Submodule.mem_orthogonal']
    intro y hy
    rw [back_inner]
    exact (Submodule.mem_orthogonal _ _).mp (wave_orthogonal A P d hy) _ hx
  rwa [Submodule.orthogonal_orthogonal] at h

theorem S_mem {x : H} (hx : x ∈ space A P) : S A x ∈ space A P :=
  back_mem A P .outgoing (wave_mem A P .incoming hx)

/-- One phase function works for the entire radial packet space of
a given harmonic polynomial, independently of the radial profile. -/
theorem phase_exists :
    ∃ p : Channel.BorelMultiplier, (∀ r, ‖p.val r‖ = 1) ∧
      ∀ x ∈ space A P, S A x = p.operator K hK x := by
  let v := weighted A P 0
  have hle : space A P ≤ eventSpan K hK v :=
    (free_cyclic A P).trans (resolventSpan_le_eventSpan K hK (anchor_free A) v)
  obtain ⟨p,hp,he⟩ := Channel.phase_on_cyclic K hK (S A) (S_unitary A)
    (fun _ hb => S_event A hb) v (hle (S_mem A P (weighted_mem A P 0)))
  exact ⟨p,hp,fun x hx => he x (hle hx)⟩

end Dollard.PartialWave
end QM.WaveOperators
