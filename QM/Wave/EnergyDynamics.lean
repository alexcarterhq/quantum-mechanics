module

public import QM.Energy
public import QM.Symmetry
public import QM.Wave.EnergyBasis

/-!
# Spectral measurements and propagation in a complete energy basis

The Born measure is a sum of weighted point masses, with each repeated
energy receiving the weight of its entire eigenspace. An arbitrary vector
evolves by multiplying its coefficients by the stationary phases. Neither
result requires membership in the Hamiltonian domain or countable dimension.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open WOTSpectralMeasure
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal

namespace QM.Wave.EnergyBasis

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : EnergyBasis ι H)

/-- The spectral resolution of the closed diagonal Hamiltonian. -/
abbrev resolution : WOTSpectralMeasure ℝ H :=
  Spectral.resolution B.hamiltonian.op B.hamiltonian.isSelfAdjoint_op

theorem mode_law (i : ι) :
    B.resolution.diagonalMeasure (B.modes i) = Measure.dirac (B.level i) :=
  (Spectral.law_dirac_iff B.hamiltonian.op B.hamiltonian.isSelfAdjoint_op
    (B.modes i) (B.modes.orthonormal.norm_eq_one i) (B.level i)).mpr
      ⟨B.mode_mem_domain i, B.hamiltonian_mode i⟩

/-- A bounded Borel function of energy acts by its value at the level. -/
theorem boundedFunction_mode {f : ℝ → ℂ} (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ r, ‖f r‖ ≤ C) (i : ι) :
    Symmetry.boundedFunction B.hamiltonian.op B.hamiltonian.isSelfAdjoint_op hf hb (B.modes i) =
      f (B.level i) • B.modes i := by
  let z := -f (B.level i)
  have hz : Measurable (fun _ : ℝ => z) := measurable_const
  have hbz : ∃ C : ℝ, ∀ _ : ℝ, ‖z‖ ≤ C := ⟨‖z‖, fun _ => le_rfl⟩
  have hsum : ∃ C : ℝ, ∀ r, ‖f r + z‖ ≤ C :=
    ⟨hb.choose + ‖z‖, fun r => (norm_add_le _ _).trans (add_le_add (hb.choose_spec r) le_rfl)⟩
  have hm := boundedIntegral_norm_sq_eq_integral B.resolution
    (f := f + fun _ : ℝ => z) (hf.add hz) hsum (B.modes i)
  rw [boundedIntegral_add B.resolution hf hz hb hbz, boundedIntegral_const] at hm
  change ‖Symmetry.boundedFunction B.hamiltonian.op B.hamiltonian.isSelfAdjoint_op hf hb
      (B.modes i) + z • B.modes i‖ ^ 2 =
    ∫ r, ‖f r + z‖ ^ 2 ∂B.resolution.diagonalMeasure (B.modes i) at hm
  rw [B.mode_law i, integral_dirac] at hm
  simp only [z, add_neg_cancel, norm_zero, zero_pow two_ne_zero, neg_smul, ← sub_eq_add_neg] at hm
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hm))

omit [CompleteSpace H] in
private theorem diagonal_hasSum (A : H →L[ℂ] H) (z : ι → ℂ)
    (hk : ∀ i, A (B.modes i) = z i • B.modes i) (ψ : H) :
    HasSum (fun i => (z i * B.modes.repr ψ i) • B.modes i) (A ψ) := by
  refine ((B.modes.hasSum_repr ψ).mapL A).congr_fun fun i => ?_
  rw [_root_.map_smul, hk, smul_smul, mul_comm]

omit [CompleteSpace H] in
private theorem diagonal_coefficient (A : H →L[ℂ] H) (z : ι → ℂ)
    (hk : ∀ i, A (B.modes i) = z i • B.modes i) (ψ : H) (i : ι) :
    B.modes.repr (A ψ) i = z i * B.modes.repr ψ i := by
  classical
  rw [HilbertBasis.repr_apply_apply B.modes (A ψ)]
  have h := (B.diagonal_hasSum A z hk ψ).mapL (innerSL ℂ (B.modes i))
  refine h.unique ((hasSum_ite_eq i (z i * B.modes.repr ψ i)).congr_fun fun j => ?_)
  change ⟪B.modes i, (z j * B.modes.repr ψ j) • B.modes j⟫ = _
  rw [inner_smul_right, orthonormal_iff_ite.mp B.modes.orthonormal]
  by_cases hji : j = i
  · simp [hji]
  simp [hji, Ne.symm hji]

theorem boundedFunction_coefficient {f : ℝ → ℂ} (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ r, ‖f r‖ ≤ C) (ψ : H) (i : ι) :
    B.modes.repr (Symmetry.boundedFunction B.hamiltonian.op
      B.hamiltonian.isSelfAdjoint_op hf hb ψ) i = f (B.level i) * B.modes.repr ψ i :=
  B.diagonal_coefficient _ (fun j => f (B.level j)) (B.boundedFunction_mode hf hb) ψ i

/-- A Borel projector keeps the entire eigenspace for every energy it accepts. -/
theorem event_coefficient {s : Set ℝ} (hs : MeasurableSet s) (ψ : H) (i : ι) :
    B.modes.repr (Spectral.event B.hamiltonian.op B.hamiltonian.isSelfAdjoint_op s ψ) i =
      s.indicator (fun _ => B.modes.repr ψ i) (B.level i) := by
  let f := s.indicator (fun _ => (1 : ℂ))
  have hf : Measurable f := measurable_const.indicator hs
  have hb : ∃ C : ℝ, ∀ r, ‖f r‖ ≤ C :=
    ⟨1, fun r => by by_cases hr : r ∈ s <;> simp [f, hr]⟩
  have he := B.boundedFunction_coefficient hf hb ψ i
  unfold Symmetry.boundedFunction at he
  rw [boundedIntegral_indicator _ hs] at he
  unfold Spectral.event
  rw [he]
  by_cases hi : B.level i ∈ s <;> simp [f, hi]

/-- Sum over modes with energies in the given set, including multiplicity. -/
theorem event_hasSum {s : Set ℝ} (hs : MeasurableSet s) (ψ : H) :
    HasSum (fun i => s.indicator (fun _ => B.probability ψ i) (B.level i))
      ((B.resolution.diagonalMeasure ψ).real s) := by
  rw [measureReal_def, diagonalMeasure_apply_eq_norm_sq _ _ _ hs,
    ENNReal.toReal_ofReal (sq_nonneg _)]
  refine (B.probability_hasSum
    (Spectral.event B.hamiltonian.op B.hamiltonian.isSelfAdjoint_op s ψ)).congr_fun fun i => ?_
  rw [probability, probability, B.event_coefficient hs]
  by_cases hi : B.level i ∈ s <;> simp [hi]

/-- The entire spectral law equals the atomic measure formed from the modes,
even for a vector outside the domain of the energy operator. -/
theorem diagonalMeasure_eq_sum (ψ : H) :
    B.resolution.diagonalMeasure ψ =
      Measure.sum (fun i => ENNReal.ofReal (B.probability ψ i) • Measure.dirac (B.level i)) := by
  ext s hs
  have hp := B.event_hasSum hs ψ
  have hn : ∀ i, 0 ≤ s.indicator (fun _ => B.probability ψ i) (B.level i) := by
    intro i
    exact Set.indicator_nonneg (fun _ _ => B.probability_nonneg ψ i) _
  rw [Measure.sum_apply _ hs, ← ENNReal.ofReal_toReal (measure_ne_top _ _),
    ← measureReal_def, ← hp.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hn hp.summable]
  refine tsum_congr fun i => ?_
  rw [smul_apply, Measure.dirac_apply' _ hs]
  by_cases hi : B.level i ∈ s <;> simp [hi]

/-- All stationary phases use the same positive action constant as
the spectral evolution. -/
theorem evolve_mode (h : Hbar) (t : ℝ) (i : ι) :
    Spectral.evolve B.hamiltonian.op B.hamiltonian.isSelfAdjoint_op h t (B.modes i) =
      Spectral.phase h (B.level i) t • B.modes i :=
  Spectral.evolve_eigenvector B.hamiltonian.op B.hamiltonian.isSelfAdjoint_op h
    ⟨B.modes i, B.mode_mem_domain i⟩ (B.level i) (B.hamiltonian_mode i) t

/-- The time-dependent expansion converges in Hilbert norm for all vectors. -/
theorem evolve_hasSum (h : Hbar) (t : ℝ) (ψ : H) :
    HasSum (fun i => (Spectral.phase h (B.level i) t * B.modes.repr ψ i) • B.modes i)
      (Spectral.evolve B.hamiltonian.op B.hamiltonian.isSelfAdjoint_op h t ψ) :=
  B.diagonal_hasSum _ (fun j => Spectral.phase h (B.level j) t) (B.evolve_mode h t) ψ

theorem evolve_coefficient (h : Hbar) (t : ℝ) (ψ : H) (i : ι) :
    B.modes.repr (Spectral.evolve B.hamiltonian.op B.hamiltonian.isSelfAdjoint_op h t ψ) i =
      Spectral.phase h (B.level i) t * B.modes.repr ψ i :=
  B.diagonal_coefficient _ (fun j => Spectral.phase h (B.level j) t) (B.evolve_mode h t) ψ i

theorem probability_evolve (h : Hbar) (t : ℝ) (ψ : H) (i : ι) :
    B.probability (Spectral.evolve B.hamiltonian.op B.hamiltonian.isSelfAdjoint_op h t ψ) i =
      B.probability ψ i := by
  rw [probability, B.evolve_coefficient, norm_mul, Spectral.phase_norm, one_mul, probability]

/-- Survival amplitude as the Fourier transform of the atomic energy law. -/
theorem survival_amplitude (h : Hbar) (t : ℝ) (ψ : H) :
    HasSum (fun i => Spectral.phase h (B.level i) t * (B.probability ψ i : ℂ))
      ⟪ψ, Spectral.evolve B.hamiltonian.op B.hamiltonian.isSelfAdjoint_op h t ψ⟫ := by
  refine (B.modes.hasSum_inner_mul_inner ψ _).congr_fun ?_
  intro i
  rw [← HilbertBasis.repr_apply_apply B.modes (Spectral.evolve _ _ _ _ _),
    B.evolve_coefficient, ← inner_conj_symm ψ (B.modes i), ← HilbertBasis.repr_apply_apply,
    probability, Complex.ofReal_pow, ← Complex.conj_mul']
  ring

/-- A common phase on the occupied levels suffices for an exact revival. -/
theorem revival (h : Hbar) (t : ℝ) (ψ : H) (z : ℂ)
    (hz : ∀ i, B.modes.repr ψ i ≠ 0 → Spectral.phase h (B.level i) t = z) :
    Spectral.evolve B.hamiltonian.op B.hamiltonian.isSelfAdjoint_op h t ψ = z • ψ := by
  apply B.modes.repr.injective
  apply lp.ext
  funext i
  rw [B.evolve_coefficient, HilbertBasis.repr_apply_apply _ (_ • _), inner_smul_right,
    ← HilbertBasis.repr_apply_apply]
  by_cases hi : B.modes.repr ψ i = 0
  · rw [hi, mul_zero, mul_zero]
  rw [hz i hi]

end QM.Wave.EnergyBasis
