module

public import QM.Wave.Kinetic
public import Physlib.QuantumMechanics.Operators.SpectralTheory.Multiplication

/-!
# Continuous spectra on the line

For the free particle we transfer the multiplication spectrum through the
coordinate and Fourier unitaries. The level sets are null, ruling out
normalizable eigenvectors even for energy zero.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory QuantumMechanics
open scoped Topology ComplexInnerProductSpace

namespace QM.Wave

section General

variable {H H' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- Translate between the kernel definition and an eigenvector in the actual domain. -/
theorem mem_pointSpectrum_iff (T : H →ₗ.[ℂ] H) (z : ℂ) :
    z ∈ T.pointSpectrum ↔ ∃ ψ : T.domain, (ψ : H) ≠ 0 ∧ T ψ = z • (ψ : H) := by
  constructor
  · intro h
    obtain ⟨x, hx, hne⟩ := (Submodule.ne_bot_iff _).mp (LinearPMap.mem_pointSpectrum_iff.mp h)
    have he := LinearMap.mem_ker.mp hx
    let ψ : T.domain := ⟨x.1, x.2.1⟩
    change T ψ - z • (ψ : H) = 0 at he
    exact ⟨ψ, fun hzero => hne (Subtype.ext hzero), sub_eq_zero.mp he⟩
  · rintro ⟨ψ, hn, he⟩
    exact (show T.IsEigenvector ψ z from ⟨he, hn⟩).mem_pointSpectrum

private theorem regularity_unitary {T : H →ₗ.[ℂ] H} (u : H ≃ₗᵢ[ℂ] H') :
    T.regularityDomain ⊆ (u.unitaryConj T).regularityDomain := by
  rintro z ⟨c, hc, hl⟩
  refine ⟨c, hc, fun ψ => ?_⟩
  let φ : T.domain := ⟨u.symm ψ, ψ.property⟩
  have h : c * ‖(φ : H)‖ ≤ ‖T φ - z • (φ : H)‖ := hl φ
  rw [← u.norm_map (T φ - z • (φ : H)), map_sub, map_smul] at h
  change c * ‖(ψ : H')‖ ≤ ‖u (T φ) - z • (ψ : H')‖
  simpa only [φ, u.symm.norm_map, u.apply_symm_apply] using h

variable [CompleteSpace H] [CompleteSpace H']

/-- Unitary equivalence preserves the spectrum of a self-adjoint operator. -/
theorem spectrum_unitary {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    (u : H ≃ₗᵢ[ℂ] H') : (u.unitaryConj T).spectrum = T.spectrum := by
  rw [LinearPMap.spectrum_eq, LinearPMap.spectrum_eq,
    LinearPMap.IsSelfAdjoint.resolventSet'_eq_regularityDomain
      (LinearPMap.unitaryConj_isSelfAdjoint hT u),
    LinearPMap.IsSelfAdjoint.resolventSet'_eq_regularityDomain hT]
  have h : (u.unitaryConj T).regularityDomain = T.regularityDomain := by
    refine Subset.antisymm ?_ (regularity_unitary u)
    simpa using regularity_unitary (T := u.unitaryConj T) u.symm
  rw [h]

theorem continuousSpectrum_of_no_eigenvectors {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    (hn : T.pointSpectrum = ∅) : T.continuousSpectrum = T.spectrum := by
  rw [LinearPMap.IsClosed.spectrum_eq hT.isClosed, hn,
    LinearPMap.IsSelfAdjoint.residualSpectrum_eq_empty hT, empty_union, empty_union]

end General

/-! ## Continuous multiplication observables -/

theorem diagonal_spectrum {g : ℝ → ℝ} (hg : Continuous g) :
    (diagonal g).spectrum = closure (range fun x => (g x : ℂ)) := by
  let f : Space 1 → ℂ := fun x => (g (Space.oneEquiv x) : ℂ)
  have hf : Continuous f := Complex.continuous_ofReal.comp (hg.comp Space.oneEquiv.continuous)
  have hsa : IsSelfAdjoint (SpaceDHilbertSpace.mulOperator volume f) := by
    apply SpaceDHilbertSpace.mulOperator_isSelfAdjoint_ofReal
    · exact hf.aestronglyMeasurable
    · funext x
      simp [f]
  have hr : range f = range (fun x => (g x : ℂ)) := by
    exact Space.oneEquiv.surjective.range_comp (fun x => (g x : ℂ))
  rw [diagonal, spectrum_unitary hsa,
    SpaceDHilbertSpace.mulOperator_spectrum_eq_closure_range volume hf, hr]

private theorem zero_of_null_fiber {z : ℂ} {g : ℝ → ℝ} {ψ : Hilbert}
    (hf : {x | (g x : ℂ) = z}.Finite)
    (he : (fun x => (g x : ℂ) * ψ x) =ᵐ[volume] z • ⇑ψ) : ψ = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have hn : ∀ᵐ x : ℝ, (g x : ℂ) ≠ z := ae_iff.mpr (by simpa using hf.measure_zero volume)
  filter_upwards [he, hn] with x hx hnz
  exact (mul_eq_mul_right_iff.mp hx).resolve_left hnz

theorem position_spectrum : position.spectrum = range Complex.ofReal := by
  rw [position, diagonal_spectrum continuous_id]
  exact Complex.isometry_ofReal.isClosedEmbedding.isClosed_range.closure_eq

theorem position_no_eigenvalues : position.pointSpectrum = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨ψ, hne, he⟩ := (mem_pointSpectrum_iff _ _).mp hz
  apply hne
  have hf : {x : ℝ | (id x : ℂ) = z}.Subsingleton := by
    intro x hx y hy
    exact Complex.ofReal_injective (Eq.trans hx (Eq.symm hy))
  apply zero_of_null_fiber hf.finite
  refine (diagonal_apply_ae (g := id) _ ψ.property).symm.trans ?_
  change ⇑(position ψ) =ᵐ[volume] _
  rw [he]
  exact Lp.coeFn_smul _ _

theorem position_continuousSpectrum :
    position.continuousSpectrum = range Complex.ofReal :=
  (continuousSpectrum_of_no_eigenvectors position_selfAdjoint position_no_eigenvalues).trans
    position_spectrum

namespace FreeParticle

variable (P : FreeParticle)

theorem momentum_bijective : Function.Bijective P.momentum := by
  have hc := (mul_pos (mul_pos zero_lt_two Real.pi_pos) P.hbar_pos).ne'
  constructor
  · intro x y h
    exact mul_left_cancel₀ hc h
  · intro p
    exact ⟨p / (2 * Real.pi * P.hbar), mul_div_cancel₀ p hc⟩

theorem momentum_spectrum : P.momentumOperator.spectrum = range Complex.ofReal := by
  rw [momentumOperator, spectrum_unitary (diagonal_selfAdjoint P.momentum_continuous),
    diagonal_spectrum P.momentum_continuous]
  change closure (range (Complex.ofReal ∘ P.momentum)) = _
  rw [P.momentum_bijective.surjective.range_comp]
  exact Complex.isometry_ofReal.isClosedEmbedding.isClosed_range.closure_eq

theorem momentum_no_eigenvalues : P.momentumOperator.pointSpectrum = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨ψ, hne, he⟩ := (mem_pointSpectrum_iff _ _).mp hz
  apply hne
  apply fourier.injective
  rw [map_zero]
  have hf : {k : ℝ | (P.momentum k : ℂ) = z}.Subsingleton := by
    intro x hx y hy
    exact P.momentum_bijective.injective (Complex.ofReal_injective (Eq.trans hx (Eq.symm hy)))
  apply zero_of_null_fiber hf.finite
  refine (P.fourier_momentum_ae ψ.property).symm.trans ?_
  rw [he, map_smul]
  exact Lp.coeFn_smul _ _

theorem momentum_continuousSpectrum :
    P.momentumOperator.continuousSpectrum = range Complex.ofReal :=
  (continuousSpectrum_of_no_eigenvectors P.momentumOperator_selfAdjoint
    P.momentum_no_eigenvalues).trans P.momentum_spectrum

theorem energy_range : range P.energy = Ici 0 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨k, rfl⟩
    exact P.energy_nonneg k
  · intro e he
    obtain ⟨k, hk⟩ := P.momentum_bijective.surjective (Real.sqrt (e * (2 * P.mass)))
    have hc := mul_pos zero_lt_two P.mass_pos
    refine ⟨k, ?_⟩
    rw [energy, hk, Real.sq_sqrt (mul_nonneg he hc.le), mul_div_cancel_right₀ _ hc.ne']

theorem hamiltonian_spectrum :
    P.hamiltonian.op.spectrum = Complex.ofReal '' Ici (0 : ℝ) := by
  change (fourier.symm.unitaryConj (diagonal P.energy)).spectrum = _
  rw [spectrum_unitary (diagonal_selfAdjoint P.energy_continuous),
    diagonal_spectrum P.energy_continuous]
  change closure (range (Complex.ofReal ∘ P.energy)) = _
  rw [range_comp, P.energy_range]
  exact (Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici).closure_eq

private theorem energy_fiber_finite (z : ℂ) : {k : ℝ | (P.energy k : ℂ) = z}.Finite := by
  by_cases hz : ∃ k, (P.energy k : ℂ) = z
  · obtain ⟨k, rfl⟩ := hz
    refine (Set.finite_singleton k |>.insert (-k)).subset ?_
    intro x hx
    have he : P.energy x = P.energy k := Complex.ofReal_injective hx
    rw [energy, energy, div_left_inj₀ (mul_pos zero_lt_two P.mass_pos).ne',
      sq_eq_sq_iff_eq_or_eq_neg] at he
    rcases he with he | he
    · exact Or.inr (P.momentum_bijective.injective he)
    · left
      apply P.momentum_bijective.injective
      simpa [momentum] using he
  · exact Set.finite_empty.subset fun k hk => (hz ⟨k, hk⟩).elim

theorem hamiltonian_no_eigenvalues : P.hamiltonian.op.pointSpectrum = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨ψ, hne, he⟩ := (mem_pointSpectrum_iff _ _).mp hz
  apply hne
  apply fourier.injective
  rw [map_zero]
  apply zero_of_null_fiber (P.energy_fiber_finite z)
  refine (P.fourier_hamiltonian_ae ψ.property).symm.trans ?_
  rw [he, map_smul]
  exact Lp.coeFn_smul _ _

/-- Every nonnegative energy is in the continuous spectrum, including zero. -/
theorem hamiltonian_continuousSpectrum :
    P.hamiltonian.op.continuousSpectrum = Complex.ofReal '' Ici (0 : ℝ) :=
  (continuousSpectrum_of_no_eigenvectors P.hamiltonian.isSelfAdjoint_op
    P.hamiltonian_no_eigenvalues).trans P.hamiltonian_spectrum

end FreeParticle

end QM.Wave
