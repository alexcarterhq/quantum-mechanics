module

public import QM.Wave.ContinuousSpectrum
public import QM.Wave.Oscillator
public import QM.Wave.Well

/-!
# Spectra of observables diagonalized in a Hilbert basis

We use Physlib's spectrum for partially defined linear operators. A real
diagonal in a complete basis has spectrum the closure of its levels. The
oscillator and well levels escape to infinity, so their ranges are closed.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory QuantumMechanics
open scoped Topology ComplexInnerProductSpace

namespace QM.Wave

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace EnergyBasis

variable {ι : Type*} (B : EnergyBasis ι H)

theorem pointSpectrum_eq : B.hamiltonian.op.pointSpectrum =
    range (fun i => (B.level i : ℂ)) := by
  ext z
  exact (mem_pointSpectrum_iff _ _).trans (B.eigenvalue_iff z)

private theorem isLowerBound_of_gap {z : ℂ} {c : ℝ} (hc : 0 < c)
    (hg : ∀ i, c ≤ ‖(B.level i : ℂ) - z‖) :
    B.hamiltonian.op.IsLowerBound z c := by
  intro ψ
  change c * ‖(ψ : H)‖ ≤ ‖B.hamiltonian.op ψ - z • (ψ : H)‖
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow]
  refine hasSum_le ?_ ((B.probability_hasSum (ψ : H)).mul_left (c ^ 2))
    (B.probability_hasSum (B.hamiltonian.op ψ - z • (ψ : H)))
  intro i
  have h : B.modes.repr (B.hamiltonian.op ψ - z • (ψ : H)) i =
      ((B.level i : ℂ) - z) * B.modes.repr (ψ : H) i := by
    rw [HilbertBasis.repr_apply_apply, inner_sub_right, inner_smul_right,
      ← HilbertBasis.repr_apply_apply, ← HilbertBasis.repr_apply_apply, B.coefficient, sub_mul]
  rw [probability, probability, h, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le (hg i) 2) (sq_nonneg _)

/-- All finite limit points of the levels are included in the spectrum.
Outside the closure a uniform lower bound puts the point in the resolvent. -/
theorem spectrum_eq_closure :
    B.hamiltonian.op.spectrum = closure (range fun i => (B.level i : ℂ)) := by
  refine Subset.antisymm ?_ (closure_minimal ?_ B.hamiltonian.op.spectrum_isClosed)
  · intro z hz
    by_contra h
    obtain ⟨c, hc, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl z h
    have hg (i : ι) : c ≤ ‖(B.level i : ℂ) - z‖ := by
      by_contra! hlt
      have hb : (B.level i : ℂ) ∈ Metric.ball z c := by
        rwa [Metric.mem_ball, dist_eq_norm]
      exact hball hb (subset_closure (mem_range_self i))
    apply hz
    rw [LinearPMap.IsSelfAdjoint.resolventSet'_eq_regularityDomain
      B.hamiltonian.isSelfAdjoint_op]
    exact ⟨c, hc, B.isLowerBound_of_gap hc hg⟩
  · rw [← B.pointSpectrum_eq]
    exact B.hamiltonian.op.pointSpectrum_subset_spectrum

theorem spectrum_eq_of_tendsto (D : EnergyBasis ℕ H)
    (hd : Tendsto D.level atTop atTop) :
    D.hamiltonian.op.spectrum = range (fun n => (D.level n : ℂ)) := by
  rw [D.spectrum_eq_closure]
  apply IsClosed.closure_eq
  apply isClosed_range_of_not_tendsto
  intro z φ hφ h
  have ht : Tendsto (D.level ∘ φ) atTop (𝓝 z.re) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto z).comp h
  exact not_tendsto_nhds_of_tendsto_atTop (hd.comp hφ.tendsto_atTop) z.re ht

end EnergyBasis
end General

theorem Oscillator.spectrum (Q : Oscillator) :
    Q.hamiltonian.op.spectrum = range (fun n => (Q.energy n : ℂ)) := by
  apply Q.system.spectrum_eq_of_tendsto
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1 / 2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num))
      tendsto_natCast_atTop_atTop
  exact (h.atTop_mul_const Q.hbar_pos).atTop_mul_const Q.omega_pos

theorem Well.spectrum (Q : Well) :
    Q.hamiltonian.op.spectrum = range (fun n => (Q.energy n : ℂ)) := by
  apply Q.system.spectrum_eq_of_tendsto
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp h
  have hh := Q.hbar_pos
  have hm := Q.mass_pos
  have hL := Q.length_pos
  change Tendsto Q.energy atTop atTop
  rw [funext Q.energy_formula]
  exact (h₂.const_mul_atTop (by positivity)).atTop_div_const (by positivity)

end QM.Wave
