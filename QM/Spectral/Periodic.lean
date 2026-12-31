module

public import QM.Spectral.Bands

/-!
# Exact returns up to a scalar

A return of the vector up to an overall phase is equivalent to
concentration of its spectral law on one phase fibre. These fibres
are countable and intersect each bounded energy interval in finite
sets when the elapsed time is nonzero.
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory Filter PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open WOTSpectralMeasure
open scoped Real ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T) (h : Hbar)

theorem phase_expFunction (t E : ℝ) :
    phase h E t = expFunction (scale h * t) E := by
  unfold phase expFunction scale
  push_cast
  congr 1
  ring

theorem return_identity (x : H) (t : ℝ) (z : ℂ) :
    ENNReal.ofReal (‖evolve T sa h t x - z • x‖ ^ 2) =
      ∫⁻ E, ENNReal.ofReal (‖phase h E t - z‖ ^ 2) ∂(resolution T sa).diagonalMeasure x := by
  let f := expFunction (scale h * t)
  let g := fun _ : ℝ => z
  have hm : Measurable (f - g) := (expFunction_measurable _).sub measurable_const
  have hb : ∃ C, ∀ E, ‖(f - g) E‖ ≤ C := by
    refine ⟨1 + ‖z‖,fun E => ?_⟩
    exact (norm_sub_le _ _).trans_eq (congrArg (· + ‖z‖) (expFunction_modulus _ E))
  have hx := boundedIntegral_norm_sq (resolution T sa) hm hb x
  rw [boundedIntegral_sub _ (expFunction_measurable _) (measurable_const (a := z))
    (expFunction_bounded _) ⟨‖z‖,fun _ => le_rfl⟩, boundedIntegral_const] at hx
  simp_rw [phase_expFunction]
  exact hx

theorem return_iff (x : H) (t : ℝ) (z : ℂ) :
    evolve T sa h t x = z • x ↔
      ∀ᵐ E ∂(resolution T sa).diagonalMeasure x, phase h E t = z := by
  have hm : Measurable (fun E => ENNReal.ofReal (‖phase h E t - z‖ ^ 2)) := by
    simp_rw [phase_expFunction]
    exact (((expFunction_measurable _).sub measurable_const).norm.pow_const _).ennreal_ofReal
  have he (a : ℝ) : a ^ 2 ≤ 0 ↔ a = 0 :=
    ⟨fun hl => sq_eq_zero_iff.mp (le_antisymm hl (sq_nonneg a)), fun ha => by simp [ha]⟩
  have hz (v : H) : ENNReal.ofReal (‖v‖ ^ 2) = 0 ↔ v = 0 := by
    rw [ENNReal.ofReal_eq_zero, he, norm_eq_zero]
  rw [← sub_eq_zero, ← hz, return_identity, lintegral_eq_zero_iff hm]
  exact eventually_congr (Eventually.of_forall fun E => by
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero, he, norm_eq_zero, sub_eq_zero])

/-- Solve for an energy whose phase has the given argument after k full turns. -/
def turnEnergy (t : ℝ) (z : ℂ) (k : ℤ) : ℝ :=
  (z.log.im + k * (2 * π)) / (scale h * t)

theorem integral_turns {t E : ℝ} {z : ℂ} (ht : t ≠ 0) (he : phase h E t = z) :
    ∃ k : ℤ, (scale h * t * E - z.log.im) / (2 * π) = k ∧ turnEnergy h t z k = E := by
  rw [phase_expFunction, expFunction] at he
  have hz : z ≠ 0 := he ▸ Complex.exp_ne_zero _
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (he.trans (Complex.exp_log hz).symm)
  have hi := congrArg Complex.im hk
  simp only [Complex.I_im, mul_one, Complex.ofReal_re, Complex.add_im, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, mul_zero, add_zero, sub_zero] at hi
  have hd : scale h * t ≠ 0 :=
    mul_ne_zero (div_ne_zero (neg_ne_zero.mpr one_ne_zero) h.property.ne') ht
  refine ⟨k, ?_, ?_⟩
  · rw [div_eq_iff (mul_pos zero_lt_two Real.pi_pos).ne']
    linarith
  · rw [turnEnergy, div_eq_iff hd]
    linarith

theorem phase_fibre_countable {t : ℝ} (ht : t ≠ 0) (z : ℂ) :
    {E : ℝ | phase h E t = z}.Countable := by
  apply (Set.countable_range (turnEnergy h t z)).mono
  intro E he
  obtain ⟨k,_,hk⟩ := integral_turns h ht he
  exact ⟨k,hk⟩

theorem phase_fibre_finite {t : ℝ} (ht : t ≠ 0) (z : ℂ) (A B : ℝ) :
    ({E : ℝ | phase h E t = z} ∩ Set.Icc A B).Finite := by
  let f := fun E : ℝ => (scale h * t * E - z.log.im) / (2 * π)
  have hc : IsCompact (f '' Set.Icc A B) := isCompact_Icc.image (by unfold f; fun_prop)
  obtain ⟨a,ha⟩ := hc.bddBelow
  obtain ⟨b,hb⟩ := hc.bddAbove
  apply ((Set.finite_Icc ⌊a⌋ ⌊b⌋).image (turnEnergy h t z)).subset
  rintro E ⟨he,hi⟩
  obtain ⟨k,hk,hE⟩ := integral_turns h ht he
  have hm : (k : ℝ) ∈ f '' Set.Icc A B := ⟨E,hi,hk⟩
  exact ⟨k,⟨by simpa using Int.floor_mono (ha hm), by simpa using Int.floor_mono (hb hm)⟩,hE⟩

theorem no_return_of_atomless (x : H)
    (ha : ∀ E : ℝ, (resolution T sa).diagonalMeasure x {E} = 0) {t : ℝ}
    (ht : t ≠ 0) (z : ℂ) (he : evolve T sa h t x = z • x) : x = 0 := by
  let s := {E : ℝ | phase h E t = z}
  have hc : s.Countable := phase_fibre_countable h ht z
  have hn : NullSingletonClass ((resolution T sa).diagonalMeasure x) := ⟨ha⟩
  have hz := (diagonal_zero_iff T sa hc.measurableSet x).mp (hc.measure_zero _)
  exact ((event_fixed_iff T sa hc.measurableSet x).mpr
    ((return_iff T sa h x t z).mp he)).symm.trans hz

end QM.Spectral
