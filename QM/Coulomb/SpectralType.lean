module

public import QM.Coulomb.AC.Continuity
public import QM.Coulomb.Expansion
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# The spectral type of hydrogen

The negative part is the discrete Balmer series. The nonnegative part
has a Lebesgue density. This excludes a singular continuous component
of every scalar spectral measure, including for arbitrary L² inputs.
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics MeasureTheory Set PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped ENNReal

variable (H : HydrogenAtom 3) (hk : 0 < H.k) (x : SpaceDHilbertSpace 3)

include hk in
theorem continuum_absolute_continuity :
    (energyMeasure H x).restrict (Ici 0) ≪ (volume : Measure ℝ) := by
  rw [← Measure.restrict_congr_set (Ioi_ae_eq_Ici' (singleton_zero H hk x le_rfl))]
  exact AC.positive_absolute_continuity H x

include hk in
theorem continuum_law :
    energyMeasure H (continuumFilter H x) ≪ (volume : Measure ℝ) := by
  rw [continuumFilter, energyFilter, energyMeasure,
    Spectral.diagonal_event _ _ measurableSet_Ici]
  exact continuum_absolute_continuity H hk x

/-- A measure with one Dirac term at each bound energy. -/
def lines : Measure ℝ :=
  Measure.sum fun n =>
    ENNReal.ofReal (‖levelFilter H n x‖ ^ 2) • Measure.dirac (H.energyLevel n)

include hk in
theorem discrete_law :
    (energyMeasure H x).restrict (Iio 0) = lines H x := by
  rw [Measure.restrict_congr_set (bound_ae H hk x), ← iUnion_singleton_eq_range,
    Measure.restrict_iUnion (level_disjoint H hk) (fun _ => measurableSet_singleton _)]
  apply congrArg Measure.sum
  funext n
  rw [Measure.restrict_singleton, energyMeasure,
    WOTSpectralMeasure.diagonalMeasure_apply_eq_norm_sq _ _ _ (measurableSet_singleton _)]
  rfl

/-- Density with respect to physical energy on the continuum part. -/
def continuumDensity : ℝ → ℝ≥0∞ :=
  ((energyMeasure H x).restrict (Ici 0)).rnDeriv volume

include hk in
theorem density_law :
    volume.withDensity (continuumDensity H x) = (energyMeasure H x).restrict (Ici 0) :=
  Measure.withDensity_rnDeriv_eq _ _ (continuum_absolute_continuity H hk x)

include hk in
theorem spectral_decomposition :
    energyMeasure H x = lines H x + volume.withDensity (continuumDensity H x) := by
  rw [density_law H hk, ← discrete_law H hk, ← compl_Iio,
    Measure.restrict_add_restrict_compl measurableSet_Iio]

include hk in
theorem null_energy_law {s : Set ℝ} (hs : volume s = 0) :
    energyMeasure H x s = lines H x s := by
  rw [spectral_decomposition H hk, add_apply, density_law H hk,
    continuum_absolute_continuity H hk x hs, add_zero]

include hk in
theorem full_ac_iff :
    energyMeasure H x ≪ (volume : Measure ℝ) ↔ boundFilter H x = 0 := by
  constructor
  · intro hx
    rw [bound_filter_eq H hk]
    apply (Spectral.diagonal_zero_iff _ _ (countable_range H.energyLevel).measurableSet x).mp
    exact hx ((countable_range H.energyLevel).measure_zero _)
  · intro hx
    have hi := filter_decomposition H x
    rw [hx, zero_add] at hi
    exact hi ▸ continuum_law H hk x

end QM.Coulomb
