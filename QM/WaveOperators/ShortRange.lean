module

public import QM.WaveOperators.Potential
public import QM.WaveOperators.Dispersion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Ring

/-!
# Time-dependent scattering for real L² potentials in three dimensions

Both wave operators exist on the whole free Hilbert space. The estimate
on translated Gaussians also gives an explicit finite-time error. We make
no hypothesis or claim that their two ranges coincide.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace
open scoped Topology

namespace QM.WaveOperators.Particle

open Gaussian

variable (P : Particle) (V : Potential) (d : Direction) {ρ : ℝ}

/-- The integrable majorant for `‖V U₀(±t) ψ‖` on Gaussian test states. -/
def majorant (t : ℝ) : ℝ :=
  (P.dispersionConst 3 * ‖V.profile‖) * t ^ (-(3 / 2 : ℝ))

theorem majorant_integrable {a : ℝ} (ha : 0 < a) :
    IntegrableOn (P.majorant V) (Ioi a) :=
  (integrableOn_Ioi_rpow_of_lt (a := -(3 / 2 : ℝ)) (by norm_num) ha).const_mul _

theorem majorant_integral {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi a, P.majorant V t) =
    2 * P.dispersionConst 3 * ‖V.profile‖ * a ^ (-(1 / 2 : ℝ)) := by
  unfold majorant
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ha,
    show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num]
  ring

theorem packet_cookBound (hρ : 0 < ρ) (p : Space 3) {a : ℝ} (ha : 0 < a) :
    CookBound (A := P.total V) P.h (P.free_selfAdjoint 3) d
      ⟨packet hρ p, packet_mem_free hρ P p⟩ a (P.majorant V) := by
  apply (V.perturbation P).cookBound P.h _ d _ (P.majorant_integrable V ha)
  intro t ht
  have ht₀ : 0 < t := ha.trans ht
  have hs : d.time t ≠ 0 := abs_pos.mp (by rw [d.abs_time]; exact abs_pos.mpr ht₀.ne')
  have hdisp := P.dispersion hρ p (d.time t) hs
  rw [d.abs_time, abs_of_pos ht₀] at hdisp
  let u : (P.free 3).domain := ⟨packet hρ p, packet_mem_free hρ P p⟩
  let w : V.op.domain :=
    ⟨_, V.domain_le P (Spectral.preserves_domain (P.free 3) (P.free_selfAdjoint 3) P.h
      u (d.time t))⟩
  refine (V.norm_le w hdisp).trans_eq ?_
  norm_num [majorant]
  ring

/-- Both Møller wave operators exist as strong limits for every real
Lebesgue-square-integrable potential on three-dimensional space. -/
theorem exists_wave :
    Nonempty (WaveOperator (P.interacting V) (P.reference 3) d) := by
  apply cook P.h (P.total_selfAdjoint V) (P.free_selfAdjoint 3) d
    (Set.range (packet (n := 3) (half_pos Real.pi_pos)))
    (packet_span (half_pos Real.pi_pos) 3)
  rintro _ ⟨p, rfl⟩
  exact ⟨packet_mem_free _ P p, 1, _, P.packet_cookBound V d _ p zero_lt_one⟩

/-- The choice is unique by uniqueness of strong limits. -/
def wave : WaveOperator (P.interacting V) (P.reference 3) d :=
  Classical.choice (P.exists_wave V d)

/-- The physical trajectory of the scattering state converges in norm
to the chosen free trajectory. No generator domain restriction is needed. -/
theorem wave_asymptotic (x : SpaceDHilbertSpace 3) :
    Tendsto (fun t => ‖(P.interacting V).U (d.time t) ((P.wave V d).W x) -
      (P.reference 3).U (d.time t) x‖) atTop (𝓝 0) := (P.wave V d).asymptotic x

/-- A quantitative estimate of the wave operator by a finite comparison
on the dense family of packets. The rate is `O(b^(-1/2))`. -/
theorem wave_error (hρ : 0 < ρ) (p : Space 3) {b : ℝ} (hb : 0 < b) :
    ‖(P.wave V d).W (packet hρ p) -
      comparison (P.interacting V) (P.reference 3) (d.time b) (packet hρ p)‖ ≤
      2 * P.dispersionConst 3 * ‖V.profile‖ / P.h.val * b ^ (-(1 / 2 : ℝ)) := by
  have hc := P.packet_cookBound V d hρ p hb
  refine (hc.error_le (ha := P.total_selfAdjoint V)
    ((P.wave V d).converges (packet hρ p)) le_rfl).trans_eq ?_
  rw [P.majorant_integral V hb]
  ring

/-- The same error estimate in the directly observable time evolution. -/
theorem packet_asymptote_error (hρ : 0 < ρ) (p : Space 3) {b : ℝ} (hb : 0 < b) :
    ‖(P.interacting V).U (d.time b) ((P.wave V d).W (packet hρ p)) -
      (P.reference 3).U (d.time b) (packet hρ p)‖ ≤
      2 * P.dispersionConst 3 * ‖V.profile‖ / P.h.val * b ^ (-(1 / 2 : ℝ)) := by
  rw [← dist_eq_norm, ← (P.interacting V).dist_map (-(d.time b)), Dynamics.cancel, dist_eq_norm]
  exact P.wave_error V d hρ p hb

/-- The scattering operator on the free Hilbert space. -/
abbrev S := scattering (P.wave V .outgoing) (P.wave V .incoming)

theorem S_unitary_iff : P.S V ∈ unitary (SpaceDHilbertSpace 3 →L[ℂ] SpaceDHilbertSpace 3) ↔
    (P.wave V .outgoing).range = (P.wave V .incoming).range :=
  scattering_unitary_iff _ _

theorem S_energy (x : SpaceDHilbertSpace 3) {s : Set ℝ} (hs : MeasurableSet s) :
    P.S V (Spectral.event (P.free 3) (P.free_selfAdjoint 3) s x) =
      Spectral.event (P.free 3) (P.free_selfAdjoint 3) s (P.S V x) :=
  scattering_commutes_event _ _ hs _

end QM.WaveOperators.Particle
