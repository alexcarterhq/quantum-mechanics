module

public import QM.WaveOperators.SmallPotential
public import QM.Wave.ContinuousSpectrum

/-!
# The full spectrum in the completeness regime

The small-potential wave operator identifies the interacting Hamiltonian
with the free generator by unitary conjugation, including the domains.
Both have spectrum exactly the closed positive ray. Their spectral measures
are absolutely continuous and neither has normalizable eigenstates.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set QuantumMechanics SpaceDHilbertSpace

namespace QM.WaveOperators

/-- Absolute continuity of every diagonal spectral measure excludes
eigenvalues, including embedded eigenvalues. -/
theorem pointSpectrum_empty_of_ac {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →ₗ.[ℂ] H) (ha : IsSelfAdjoint A)
    (hac : ∀ x : H, (Spectral.resolution A ha).diagonalMeasure x ≪ volume) :
    A.pointSpectrum = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨e, rfl⟩ := (LinearPMap.IsSelfAdjoint.isSymmetric ha).pointSpectrum_real hz
  obtain ⟨x, hn, he⟩ := (Wave.mem_pointSpectrum_iff _ _).mp hz
  have hf := (Spectral.fixed_singleton A ha (x : H) e).mpr ⟨x.2, he⟩
  have h₀ := (Spectral.diagonal_zero_iff A ha (measurableSet_singleton e) (x : H)).mp
    (hac x (measure_singleton e))
  exact hn (hf.symm.trans h₀)

namespace Particle

variable (P : Particle) (n : ℕ) [Nontrivial (Space n)]

theorem energy_range : range (P.energy (n := n)) = Ici 0 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨ξ, rfl⟩
    exact P.energy_nonneg ξ
  · intro e he
    obtain ⟨ξ, hξ⟩ := exists_norm_eq (Space n) (Real.sqrt_nonneg (e / P.scale))
    refine ⟨ξ, ?_⟩
    rw [energy, hξ, Real.sq_sqrt (div_nonneg he P.scale_pos.le),
      mul_div_cancel₀ _ P.scale_pos.ne']

theorem free_spectrum : (P.free n).spectrum = Complex.ofReal '' Ici (0 : ℝ) := by
  let g := fun ξ : Space n => (P.energy ξ : ℂ)
  have hg : Continuous g := Complex.continuous_ofReal.comp (P.energy_continuous n)
  rw [free, Wave.spectrum_unitary
    (multiplier_selfAdjoint (P.energy_continuous n).aestronglyMeasurable)]
  change (mulOperator volume g).spectrum = _
  rw [mulOperator_spectrum_eq_closure_range volume hg]
  change closure (range (Complex.ofReal ∘ P.energy (n := n))) = _
  rw [range_comp, P.energy_range n]
  exact (Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici).closure_eq

theorem free_pointSpectrum : (P.free n).pointSpectrum = ∅ :=
  pointSpectrum_empty_of_ac _ (P.free_selfAdjoint n) P.free_absolutelyContinuous

theorem free_continuousSpectrum :
    (P.free n).continuousSpectrum = Complex.ofReal '' Ici (0 : ℝ) :=
  (Wave.continuousSpectrum_of_no_eigenvectors (P.free_selfAdjoint n)
    (P.free_pointSpectrum n)).trans (P.free_spectrum n)

variable (V : Potential)

/-- Exact operator equality, including the unbounded domains. -/
theorem small_equivalence (h : P.Small V) (d : Direction) :
    P.total V = (P.smallUnitary V h d).unitaryConj (P.free 3) := by
  let u := P.smallUnitary V h d
  apply LinearPMap.ext
  · ext y
    obtain ⟨x, rfl⟩ := u.surjective y
    change u x ∈ (P.total V).domain ↔ u.symm (u x) ∈ (P.free 3).domain
    rw [u.symm_apply_apply]
    exact (P.wave V d).domain_iff x
  · intro y hy hy'
    obtain ⟨x, rfl⟩ := u.surjective y
    have hx := ((P.wave V d).domain_iff x).mp hy
    exact ((P.wave V d).generator ⟨x, hx⟩).trans
      (u.unitaryConj_map_apply' (A := P.free 3) ⟨x, hx⟩).symm

theorem small_spectrum (h : P.Small V) :
    (P.total V).spectrum = Complex.ofReal '' Ici (0 : ℝ) := by
  rw [P.small_equivalence V h .outgoing, Wave.spectrum_unitary (P.free_selfAdjoint 3),
    P.free_spectrum 3]

theorem small_pointSpectrum (h : P.Small V) : (P.total V).pointSpectrum = ∅ :=
  pointSpectrum_empty_of_ac _ (P.total_selfAdjoint V) (P.small_absolutelyContinuous V h)

theorem small_continuousSpectrum (h : P.Small V) :
    (P.total V).continuousSpectrum = Complex.ofReal '' Ici (0 : ℝ) :=
  (Wave.continuousSpectrum_of_no_eigenvectors (P.total_selfAdjoint V)
    (P.small_pointSpectrum V h)).trans (P.small_spectrum V h)

end Particle
end QM.WaveOperators
