module

public import QM.WaveOperators.DollardVelocityLaw
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Weak convergence of the unfiltered Coulomb flight experiment

The bound part appears as a Dirac mass at zero. The full distribution
converges against bounded continuous test functions, including when
the initial state contains a superposition of bound and continuum parts.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants QM.Coulomb
open scoped Topology InnerProductSpace

namespace QM.WaveOperators.Dollard

local notation "H" => SpaceDHilbertSpace 3
variable (A : HydrogenAtom 3) (d : Direction) (x : H) (hx : ‖x‖ = 1)

/-- Readout of `q/s` at signed time `s`. -/
def flightLaw (hx : ‖x‖ = 1) (t : ℝ) : ProbabilityMeasure (Space 3) :=
  ⟨flightMeasure A d x t, isProbabilityMeasure_iff_real.mpr
    (by rw [flightMeasure_mass, hx, one_pow])⟩

/-- The velocity law including the zero-velocity atom. -/
def velocityLimit (hx : ‖x‖ = 1) : ProbabilityMeasure (Space 3) :=
  ⟨terminalMeasure A d x, isProbabilityMeasure_iff_real.mpr
    (by rw [terminalMeasure_mass, hx, one_pow])⟩

theorem weak_flight :
    Tendsto (flightLaw A d x hx) atTop (𝓝 (velocityLimit A d x hx)) :=
  tendsto_of_forall_isClosed_limsup_real_le' fun _ h => flight_limsup A d x h

theorem velocityLimit_zero :
    (velocityLimit A d x hx : Measure (Space 3)).real {0} = ‖boundFilter A x‖ ^ 2 :=
  terminalMeasure_zero A d x

end QM.WaveOperators.Dollard
