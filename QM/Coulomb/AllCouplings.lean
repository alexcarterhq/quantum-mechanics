module

public import QM.Coulomb.Repulsion

/-!
# Complete spectral classification for either sign of the Coulomb potential
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics SpaceDHilbertSpace MeasureTheory Filter Constants
open scoped InnerProductSpace Topology

open Set

variable (H : HydrogenAtom 3)

theorem point_spectrum_all :
    (hamiltonian H).pointSpectrum =
      if 0 < H.k then range (fun n => (H.energyLevel n : ℂ)) else ∅ := by
  split
  · exact point_spectrum H ‹_›
  · exact repulsive_no_eigenvalues H (le_of_not_gt ‹_›)

theorem not_eigenvalue_all {E : ℝ} (hE : 0 ≤ E) :
    (E : ℂ) ∉ (hamiltonian H).pointSpectrum := by
  rcases lt_or_ge 0 H.k with hk | hk
  · exact not_eigenvalue H hk hE
  · rw [repulsive_no_eigenvalues H hk]
    exact notMem_empty _

theorem continuous_spectrum_all :
    (hamiltonian H).continuousSpectrum = Complex.ofReal '' Ici (0 : ℝ) := by
  ext z
  constructor
  · intro hz
    obtain ⟨E,rfl⟩ := LinearPMap.IsSelfAdjoint.spectrum_real (closure_self_adjoint H)
      ((hamiltonian H).continuousSpectrum_subset_spectrum hz)
    exact ⟨E, le_of_not_gt (fun h => negative_not_continuous H h hz),rfl⟩
  · rintro ⟨E,hE,rfl⟩
    have hs := nonnegative_spectrum H hE
    rw [LinearPMap.IsClosed.spectrum_eq (closure_self_adjoint H).isClosed,
      LinearPMap.IsSelfAdjoint.residualSpectrum_eq_empty (closure_self_adjoint H),
      Set.union_empty] at hs
    exact hs.resolve_left (not_eigenvalue_all H hE)

theorem repulsive_spectrum (hk : H.k ≤ 0) :
    (hamiltonian H).spectrum = Complex.ofReal '' Ici (0 : ℝ) := by
  rw [LinearPMap.IsClosed.spectrum_eq (closure_self_adjoint H).isClosed,
    LinearPMap.IsSelfAdjoint.residualSpectrum_eq_empty (closure_self_adjoint H),
    union_empty, repulsive_no_eigenvalues H hk, empty_union, continuous_spectrum_all]

variable (x : SpaceDHilbertSpace 3)

theorem continuum_ac :
    (energyMeasure H x).restrict (Ici 0) ≪ (volume : Measure ℝ) := by
  have h0 : energyMeasure H x {0} = 0 := by
    apply (Spectral.diagonal_zero_iff _ (closure_self_adjoint H) (measurableSet_singleton 0) x).mpr
    rw [Spectral.event_eq_zero_of_not_eigenvalue _ _ _ (not_eigenvalue_all H le_rfl)]
    rfl
  rw [← Measure.restrict_congr_set (Ioi_ae_eq_Ici' h0)]
  exact AC.positive_absolute_continuity H x

theorem continuum_filter_ac :
    energyMeasure H (continuumFilter H x) ≪ (volume : Measure ℝ) := by
  rw [energyMeasure, continuumFilter, energyFilter, Spectral.diagonal_event _ _ measurableSet_Ici]
  exact continuum_ac H x

theorem repulsive_nonnegative (hk : H.k ≤ 0) :
    ∀ᵐ E ∂energyMeasure H x, 0 ≤ E := by
  filter_upwards [Spectral.ae_spectrum _ (closure_self_adjoint H) x] with E he
  exact le_of_not_gt (fun h => by
    have ha := (negative_spectrum_iff_point H h).mp he
    rw [repulsive_no_eigenvalues H hk] at ha
    exact ha)

theorem repulsive_ac (hk : H.k ≤ 0) : energyMeasure H x ≪ (volume : Measure ℝ) := by
  have he : (energyMeasure H x).restrict (Ici 0) = energyMeasure H x :=
    Measure.restrict_eq_self_of_ae_mem (repulsive_nonnegative H x hk)
  exact he ▸ continuum_ac H x

theorem repulsive_bound_zero (hk : H.k ≤ 0) : boundFilter H x = 0 := by
  apply (Spectral.diagonal_zero_iff _ (closure_self_adjoint H) measurableSet_Iio x).mp
  exact measure_mono_null (fun _ h => not_le.mpr h) (ae_iff.mp (repulsive_nonnegative H x hk))

theorem ac_iff_no_bound :
    energyMeasure H x ≪ (volume : Measure ℝ) ↔ boundFilter H x = 0 := by
  rcases lt_or_ge 0 H.k with hk | hk
  · exact full_ac_iff H hk x
  · exact iff_of_true (repulsive_ac H x hk) (repulsive_bound_zero H x hk)

theorem all_ac_iff :
    (∀ y, energyMeasure H y ≪ (volume : Measure ℝ)) ↔ H.k ≤ 0 := by
  constructor
  · intro ha
    by_contra! hk
    have hn := WaveOperators.pointSpectrum_empty_of_ac _ (closure_self_adjoint H) ha
    exact notMem_empty _ (hn ▸ level_mem_pointSpectrum H hk 0)
  · exact fun hk y => repulsive_ac H y hk

end QM.Coulomb
