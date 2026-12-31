module

public import QM.WaveOperators.BornMatrix
import Mathlib.Tactic.Ring

/-!
# The first two time-ordered scattering terms

With `Vᵢ(t) = U₀(−t) V U₀(t)` the second term has one integral on each
time triangle and one on the rectangle straddling zero. All three multiply
the same factor `−1/ℏ²`. We first expose the two half-line wave terms.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace
open scoped Topology InnerProductSpace ComplexConjugate

namespace QM.WaveOperators.Localizer

local notation "H" => SpaceDHilbertSpace 3
variable (L : Localizer) (P : Particle) (d : Direction)
variable {M N : Localizer} {x y : H}
local notation "U₀" => P.reference 3

/-- The free interaction picture of the potential. -/
def interaction (t : ℝ) (x : H) : H := (U₀).U (-t) (L.action ((U₀).U t x))

theorem interaction_continuous (x : H) : Continuous (fun t => L.interaction P (d.time t) x) :=
  (U₀).action_continuous d.continuous.neg (L.contact_continuous P d x)

theorem interaction_inner (x y : H) (t : ℝ) :
    ⟪x, L.interaction P t y⟫_ℂ = ⟪L.interaction P t x, y⟫_ℂ := by
  rw [interaction, interaction, ← (U₀).inner t x, Dynamics.cancel',
    ← (U₀).inner t ((U₀).U (-t) _), Dynamics.cancel']
  exact (L.action_symmetric _ _).symm

theorem interaction_integrable (hx : L.Probe P x) :
    IntegrableOn (fun t => L.interaction P (d.time t) x) (Ioi 0) := by
  refine (hx.finite d).mono' (L.interaction_continuous P d x).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [interaction, Dynamics.norm, contact]

/-- Half-line time integral, omitting its scalar coefficient. -/
def halfLine (x : H) : H := ∫ t in Ioi (0 : ℝ), L.interaction P (d.time t) x

theorem bornVector_one (x : H) :
    L.bornVector P d x 1 = coefficient P d • L.halfLine P d x := by
  simp only [bornVector, waveCoefficient, waveIntegrand, iterate, halfLine, interaction, contact]

theorem bornVector_one_inner (x : H) (hy : L.Probe P y) :
    ⟪x, L.bornVector P d y 1⟫_ℂ = L.halfBorn P d x y := by
  rw [bornVector_one, inner_smul_right, halfLine, ← integral_inner
    (L.interaction_integrable P d hy), halfBorn]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [interaction, ← (U₀).inner (d.time t), Dynamics.cancel']
  rfl

theorem matrixCoefficient_zero (x y : H) : L.matrixCoefficient P x y 0 = ⟪x, y⟫_ℂ := by
  simp [matrixCoefficient, pairTerms, bornVector]

theorem matrixCoefficient_one (hx : L.Probe P x) (hy : L.Probe P y) :
    L.matrixCoefficient P x y 1 = L.firstBorn P x y := by
  rw [matrixCoefficient, pairTerms, Finset.sum_range_one, Nat.sub_zero,
    show L.bornVector P .incoming y 0 = y by rfl,
    show L.bornVector P .outgoing x 0 = x by rfl,
    ← inner_conj_symm, L.bornVector_one_inner P .outgoing y hx,
    L.bornVector_one_inner P .incoming x hy, firstBorn]

/-- Apply the interaction at directed time `t`, then at directed times
between `t` and zero. The precise order matters for a noncommuting family. -/
def triangleSlice (x : H) (t : ℝ) : H :=
  ∫ r in (0 : ℝ)..t, L.interaction P (d.time r) (L.interaction P (d.time t) x)

theorem waveIntegrand_one (x : H) (t : ℝ) :
    L.waveIntegrand P d U₀ 1 x t = coefficient P d • L.triangleSlice P d x t := by
  have ht := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t)
    (fun r => L.interaction P (d.time r) (L.interaction P (d.time t) x)) t
  rw [sub_self, sub_zero] at ht
  rw [waveIntegrand, triangleSlice, ← ht, iterate]
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  simp only [iterate, backward, interaction, contact, Dynamics.compose]
  rw [show d.time (t-r) + -(d.time t) = -(d.time r) by
    cases d <;> simp only [Direction.time] <;> ring]

theorem triangleSlice_integrable (h : L.Product M N) (hx : M.Probe P x) :
    IntegrableOn (L.triangleSlice P d x) (Ioi 0) := by
  have hc : coefficient P d ≠ 0 := norm_pos_iff.mp (by
    rw [coefficient_norm]
    exact one_div_pos.mpr P.h.2)
  refine ((L.waveIntegrand_integrable P d U₀ M N h 1 hx).smul (coefficient P d)⁻¹).congr ?_
  filter_upwards with t
  rw [Pi.smul_apply, L.waveIntegrand_one, inv_smul_smul₀ hc]

/-- The time triangle on one half-line. -/
def triangle (x : H) : H := ∫ t in Ioi (0 : ℝ), L.triangleSlice P d x t

theorem bornVector_two (x : H) :
    L.bornVector P d x 2 = coefficient P d ^ 2 • L.triangle P d x := by
  rw [bornVector, waveCoefficient, triangle]
  simp only [L.waveIntegrand_one, integral_smul, smul_smul, sq]

theorem triangle_inner (h : L.Product M N) (x : H) (hy : M.Probe P y) :
    ⟪x, L.triangle P d y⟫_ℂ =
      ∫ t in Ioi (0 : ℝ), ∫ r in Ioc 0 t,
        ⟪L.interaction P (d.time r) x, L.interaction P (d.time t) y⟫_ℂ := by
  rw [triangle, ← integral_inner (L.triangleSlice_integrable P d h hy)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hi : IntegrableOn (fun r =>
      L.interaction P (d.time r) (L.interaction P (d.time t) y)) (Ioc 0 t) :=
    (L.interaction_continuous P d _).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [triangleSlice, intervalIntegral.integral_of_le (le_of_lt ht), ← integral_inner hi]
  exact integral_congr_ae (Eventually.of_forall fun r => L.interaction_inner P _ _ _)

end QM.WaveOperators.Localizer
