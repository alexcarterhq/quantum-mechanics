module

public import QM.Wave.EnergyDynamics
public import QM.Wave.Well
public import QM.Wave.Oscillator
public import QM.Wave.SpectralBridge

/-!
# Revivals and spatial reflection

The oscillator and infinite square well return to the original ray after a
fixed time, independent of the initial wavefunction. At half of that time
the evolved state is a spatial reflection up to a global phase. The
identities hold in L² for arbitrary vectors.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace QM.Wave

section Reflection

variable {μ : Measure ℝ} {a : ℝ}

/-- Reflection about the midpoint `a/2` of a reflection-invariant measure. -/
def reflect (ha : MeasurePreserving (fun x => a - x) μ μ) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  let R : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ _ ha
  LinearIsometryEquiv.ofSurjective R fun ψ => ⟨R ψ, by
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving (R ψ) ha).trans ?_
    refine (ha.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving ψ ha)).trans ?_
    exact Eventually.of_forall fun x => congrArg (fun t => ψ t) (sub_sub_cancel a x)⟩

theorem reflect_ae (ha : MeasurePreserving (fun x => a - x) μ μ)
    {ψ : Lp ℂ 2 μ} {f : ℝ → ℂ} (he : ⇑ψ =ᵐ[μ] f) :
    ⇑(reflect ha ψ) =ᵐ[μ] fun x => f (a - x) :=
  (Lp.coeFn_compMeasurePreserving ψ ha).trans (ha.quasiMeasurePreserving.ae_eq_comp he)

theorem reflect_involutive (ha : MeasurePreserving (fun x => a - x) μ μ) :
    Function.Involutive (reflect ha) := by
  intro ψ
  apply Lp.ext
  exact (reflect_ae ha (Lp.coeFn_compMeasurePreserving ψ ha)).trans
    (Eventually.of_forall fun x => congrArg (fun t => ψ t) (sub_sub_cancel a x))

private theorem reflect_mode {ψ : Lp ℂ 2 μ} {f : ℝ → ℂ}
    (ha : MeasurePreserving (fun x => a - x) μ μ)
    (he : ⇑ψ =ᵐ[μ] f) {z : ℂ} (hf : ∀ x, f (a - x) = z * f x) :
    reflect ha ψ = z • ψ := by
  apply Lp.ext
  refine (reflect_ae ha he).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul z ψ).symm)
  filter_upwards [he] with x hx
  change f (a - x) = z * ψ x
  rw [hx, hf]

theorem reflect_volume (a : ℝ) :
    MeasurePreserving (fun x => a - x) (volume : Measure ℝ) volume := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).comp
    (measurePreserving_sub_right volume a)
  simpa only [Function.comp_def, neg_sub] using h

end Reflection

private theorem evolve_of_modes {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (B : EnergyBasis ι H) (h : Hbar) (t : ℝ)
    (A : H →L[ℂ] H) (hA : ∀ i, A (B.modes i) = Spectral.phase h (B.level i) t • B.modes i)
    (ψ : H) : Spectral.evolve B.hamiltonian.op B.hamiltonian.isSelfAdjoint_op h t ψ = A ψ := by
  refine (B.evolve_hasSum h t ψ).unique (((B.modes.hasSum_repr ψ).mapL A).congr_fun fun i => ?_)
  rw [_root_.map_smul, hA, smul_smul, mul_comm]

namespace Well

variable (Q : Well)

theorem reflect_measure : MeasurePreserving (fun x => Q.length - x) Q.measure Q.measure := by
  have h := (reflect_volume Q.length).restrict_preimage
    (measurableSet_Ioo (a := (0 : ℝ)) (b := Q.length))
  have he : (fun x => Q.length - x) ⁻¹' Ioo 0 Q.length = Ioo 0 Q.length := by
    ext x
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [he, Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h
  exact h

/-- The mirror operation ψ(x) ↦ ψ(L−x). -/
def mirror : Q.State ≃ₗᵢ[ℂ] Q.State := reflect Q.reflect_measure

theorem mirror_ae (ψ : Q.State) : ⇑(Q.mirror ψ) =ᵐ[Q.measure] fun x => ψ (Q.length - x) :=
  Lp.coeFn_compMeasurePreserving ψ Q.reflect_measure

theorem mode_mirror (n : ℕ) (x : ℝ) :
    Q.mode n (Q.length - x) = (-1 : ℂ) ^ n * Q.mode n x := by
  have hk : (Q.waveNumber (n + 1) : ℂ) * Q.length = ((↑(n + 1 : ℕ)) : ℂ) * Real.pi := by
    rw [waveNumber, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_intCast,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr Q.length_pos.ne')]
    push_cast
    rfl
  have hc (m : ℕ) : Complex.cos (m * (Real.pi : ℂ)) = (-1) ^ m := by
    simpa only [Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one] using
        congrArg Complex.ofReal (Real.cos_nat_mul_pi m)
  rw [mode, mode, sine, sine, Complex.ofReal_sub, mul_sub, hk, Complex.sin_sub,
    Complex.sin_nat_mul_pi, hc, pow_succ]
  ring

theorem mirror_mode (n : ℕ) :
    Q.mirror (Q.system.modes n) = (-1 : ℂ) ^ n • Q.system.modes n := by
  rw [Q.system_mode]
  exact reflect_mode Q.reflect_measure (Q.vector_ae n) (Q.mode_mirror n)

end Well

namespace Oscillator

variable (Q : Oscillator)

/-- The parity operation ψ(x) ↦ ψ(−x). -/
def parity : Hilbert ≃ₗᵢ[ℂ] Hilbert := reflect (reflect_volume 0)

theorem parity_ae (ψ : Hilbert) : ⇑(parity ψ) =ᵐ[volume] fun x => ψ (-x) := by
  exact (Lp.coeFn_compMeasurePreserving ψ (reflect_volume 0)).trans
    (Eventually.of_forall fun x => congrArg (fun t => ψ t) (zero_sub x))

theorem parity_mode (n : ℕ) :
    parity (Q.system.modes n) = (-1 : ℂ) ^ n • Q.system.modes n := by
  refine reflect_mode (reflect_volume 0) (Q.mode_ae n) ?_
  intro x
  rw [zero_sub]
  exact congrFun (Q.reference.eigenfunction_parity n) x

end Oscillator

private theorem evolve_product {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H →L[ℂ] H) (ψ : H) : (A * B) ψ = A (B ψ) := rfl

namespace Well

variable (Q : Well)

/-- The revival time T = 4mL²/(πℏ) of the well. -/
def revivalTime : ℝ := 4 * Q.mass * Q.length ^ 2 / (Real.pi * Q.hbar)

theorem revivalTime_pos : 0 < Q.revivalTime := by
  have hm := Q.mass_pos
  have hL := Q.length_pos
  have hh := Q.hbar_pos
  unfold revivalTime
  positivity

private theorem parity_sq (n : ℕ) : (-1 : ℂ) ^ (n ^ 2) = (-1 : ℂ) ^ n := by
  rw [sq, pow_mul]
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, one_pow]
  · rw [h.neg_one_pow, h.neg_one_pow]

/-- At T/2 the stationary phase is −1 for symmetric states and +1
for antisymmetric states. The ground level is indexed by n = 0. -/
theorem half_phase (n : ℕ) :
    Spectral.phase Q.actionScale (Q.energy n) (Q.revivalTime / 2) = -((-1 : ℂ) ^ n) := by
  have hh := Complex.ofReal_ne_zero.mpr Q.hbar_pos.ne'
  have hm := Complex.ofReal_ne_zero.mpr Q.mass_pos.ne'
  have hL := Complex.ofReal_ne_zero.mpr Q.length_pos.ne'
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold Spectral.phase
  rw [Q.energy_formula, revivalTime]
  change Complex.exp ((-Complex.I / (Q.hbar : ℂ) * _) * _) = _
  rw [show (-Complex.I / (Q.hbar : ℂ) *
      ((Q.hbar ^ 2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 /
        (2 * Q.mass * Q.length ^ 2) : ℝ) : ℂ)) *
      ((4 * Q.mass * Q.length ^ 2 / (Real.pi * Q.hbar) / 2 : ℝ) : ℂ) =
      -(((↑((n + 1 : ℕ) ^ 2)) : ℂ) * (Real.pi * Complex.I)) by
        push_cast
        field_simp
        ring]
  rw [Complex.exp_neg, Complex.exp_natCast_mul, Complex.exp_pi_mul_I, ← inv_pow, inv_neg,
    inv_one, parity_sq, pow_succ, mul_neg_one]

/-- Every well state is reflected at half a revival time, with phase −1. -/
theorem half_revival (ψ : Q.State) :
    Spectral.evolve Q.hamiltonian.op Q.hamiltonian.isSelfAdjoint_op Q.actionScale
      (Q.revivalTime / 2) ψ = -Q.mirror ψ := by
  refine evolve_of_modes Q.system Q.actionScale (Q.revivalTime / 2)
    (-Q.mirror.toContinuousLinearEquiv.toContinuousLinearMap) (fun n => ?_) ψ
  change -Q.mirror (Q.system.modes n) = _
  rw [Q.mirror_mode, Q.system_level, Q.half_phase, neg_smul]

/-- All wavefunctions return exactly at T, including states of infinite energy. -/
theorem revival (ψ : Q.State) :
    Spectral.evolve Q.hamiltonian.op Q.hamiltonian.isSelfAdjoint_op Q.actionScale
      Q.revivalTime ψ = ψ := by
  rw [show Q.revivalTime = Q.revivalTime / 2 + Q.revivalTime / 2 by ring,
    Spectral.evolve_add, evolve_product,
    Q.half_revival, Q.half_revival, _root_.map_neg, neg_neg]
  exact reflect_involutive Q.reflect_measure ψ

end Well

namespace Oscillator

variable (Q : Oscillator)

/-- The classical period of the oscillator. -/
def period : ℝ := 2 * Real.pi / Q.omega

theorem period_pos : 0 < Q.period :=
  div_pos (mul_pos zero_lt_two Real.pi_pos) Q.omega_pos

theorem half_phase (n : ℕ) :
    Spectral.phase Q.actionScale (Q.energy n) (Q.period / 2) =
      -Complex.I * (-1 : ℂ) ^ n := by
  have hh := Complex.ofReal_ne_zero.mpr Q.hbar_pos.ne'
  have hw := Complex.ofReal_ne_zero.mpr Q.omega_pos.ne'
  unfold Spectral.phase energy period
  change Complex.exp ((-Complex.I / (Q.hbar : ℂ) * _) * _) = _
  rw [show (-Complex.I / (Q.hbar : ℂ) * (((n + 1 / 2) * Q.hbar * Q.omega : ℝ) : ℂ)) *
      ((2 * Real.pi / Q.omega / 2 : ℝ) : ℂ) =
      (-(Real.pi : ℂ) / 2 * Complex.I) + -((n : ℂ) * (Real.pi * Complex.I)) by
        push_cast
        field_simp
        ring]
  rw [Complex.exp_add, Complex.exp_neg_pi_div_two_mul_I, Complex.exp_neg,
    Complex.exp_natCast_mul, Complex.exp_pi_mul_I, ← inv_pow, inv_neg, inv_one]

/-- At half a period the wavefunction undergoes parity with phase −i. -/
theorem half_revival (ψ : Hilbert) :
    Spectral.evolve Q.hamiltonian.op Q.hamiltonian.isSelfAdjoint_op Q.actionScale
      (Q.period / 2) ψ = -Complex.I • parity ψ := by
  refine evolve_of_modes Q.system Q.actionScale (Q.period / 2)
    (-Complex.I • parity.toContinuousLinearEquiv.toContinuousLinearMap) (fun n => ?_) ψ
  change -Complex.I • parity (Q.system.modes n) = _
  rw [Q.parity_mode, Q.system_level, Q.half_phase, smul_smul]

/-- The ground-state energy contributes a minus sign at one classical period. -/
theorem revival (ψ : Hilbert) :
    Spectral.evolve Q.hamiltonian.op Q.hamiltonian.isSelfAdjoint_op Q.actionScale
      Q.period ψ = -ψ := by
  rw [show Q.period = Q.period / 2 + Q.period / 2 by ring,
    Spectral.evolve_add, evolve_product, Q.half_revival, Q.half_revival,
    _root_.map_smul, smul_smul, neg_mul_neg, Complex.I_mul_I, neg_one_smul]
  exact congrArg Neg.neg (reflect_involutive (reflect_volume 0) ψ)

theorem two_periods (ψ : Hilbert) :
    Spectral.evolve Q.hamiltonian.op Q.hamiltonian.isSelfAdjoint_op Q.actionScale
      (2 * Q.period) ψ = ψ := by
  rw [two_mul, Spectral.evolve_add, evolve_product, Q.revival,
    Q.revival, neg_neg]

end Oscillator

/-! ## Position measurements at revival times -/

section CoordinateMeasure

variable {μ : Measure ℝ}

/-- Position measure relative to the given base measure. With Lebesgue
measure this specializes to `born`. In the well it uses the restriction
to the interval and ignores all choices outside it. -/
def coordinateMeasure (ψ : Lp ℂ 2 μ) : Measure ℝ :=
  μ.withDensity (fun x => ENNReal.ofReal (‖ψ x‖ ^ 2))

theorem coordinateMeasure_real (ψ : Lp ℂ 2 μ) {s : Set ℝ} (hs : MeasurableSet s) :
    (coordinateMeasure ψ).real s = ∫ x in s, ‖ψ x‖ ^ 2 ∂μ := by
  rw [Measure.real, coordinateMeasure, withDensity_apply _ hs]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => sq_nonneg ‖ψ x‖)
    ((memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable ψ)).mp (Lp.memLp ψ)).integrableOn.1).symm

theorem coordinateMeasure_mass (ψ : Lp ℂ 2 μ) :
    (coordinateMeasure ψ).real univ = ‖ψ‖ ^ 2 := by
  rw [coordinateMeasure_real ψ MeasurableSet.univ, setIntegral_univ]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) ψ, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) ψ ψ)]
  simp_rw [inner_self_eq_norm_sq]

theorem coordinateMeasure_probability {ψ : Lp ℂ 2 μ} (hψ : ‖ψ‖ = 1) :
    IsProbabilityMeasure (coordinateMeasure ψ) := by
  rw [isProbabilityMeasure_iff_real, coordinateMeasure_mass, hψ, one_pow]

theorem coordinateMeasure_phase (ψ : Lp ℂ 2 μ) {z : ℂ} (hz : ‖z‖ = 1) :
    coordinateMeasure (z • ψ) = coordinateMeasure ψ := by
  apply withDensity_congr_ae
  filter_upwards [Lp.coeFn_smul z ψ] with x hx
  rw [hx, Pi.smul_apply, norm_smul, hz, one_mul]

theorem coordinateMeasure_reflect {a : ℝ}
    (ha : MeasurePreserving (fun x => a - x) μ μ) (ψ : Lp ℂ 2 μ) :
    coordinateMeasure (reflect ha ψ) = (coordinateMeasure ψ).map (fun x => a - x) := by
  let e : ℝ ≃ᵐ ℝ :=
    ⟨⟨fun x => a - x, fun x => a - x, sub_sub_cancel a, sub_sub_cancel a⟩,
      ha.measurable, ha.measurable⟩
  have heq : coordinateMeasure (reflect ha ψ) =
      μ.withDensity (fun x => ENNReal.ofReal (‖ψ (a - x)‖ ^ 2)) := by
    apply withDensity_congr_ae
    filter_upwards [reflect_ae ha (ψ := ψ) (f := ⇑ψ) EventuallyEq.rfl] with x hx
    rw [hx]
  apply Measure.ext
  intro s hs
  rw [heq, Measure.map_apply ha.measurable hs, coordinateMeasure, withDensity_apply _ hs,
    withDensity_apply _ (ha.measurable hs)]
  have he := MeasurePreserving.lintegral_map_equiv
    (fun x => ENNReal.ofReal (‖ψ (a - x)‖ ^ 2)) e (ha.restrict_preimage hs)
  change (∫⁻ x in s, ENNReal.ofReal (‖ψ (a - x)‖ ^ 2) ∂μ) =
    ∫⁻ x in (fun r => a - r) ⁻¹' s, ENNReal.ofReal (‖ψ (a - (a - x))‖ ^ 2) ∂μ at he
  simpa only [sub_sub_cancel] using he

end CoordinateMeasure

namespace Well

variable (Q : Well)

/-- After half a revival time the position distribution is reflected about
L/2. Equivalently every detector reads its initial mirror event. -/
theorem half_revival_position (ψ : Q.State) :
    coordinateMeasure (Spectral.evolve Q.hamiltonian.op Q.hamiltonian.isSelfAdjoint_op
      Q.actionScale (Q.revivalTime / 2) ψ) =
        (coordinateMeasure ψ).map (fun x => Q.length - x) := by
  rw [Q.half_revival, ← neg_one_smul ℂ, coordinateMeasure_phase _ (by simp)]
  exact coordinateMeasure_reflect Q.reflect_measure ψ

end Well

namespace Oscillator

variable (Q : Oscillator)

theorem half_revival_position (ψ : Hilbert) :
    born (Spectral.evolve Q.hamiltonian.op Q.hamiltonian.isSelfAdjoint_op
      Q.actionScale (Q.period / 2) ψ) = (born ψ).map (fun x => -x) := by
  rw [Q.half_revival]
  have hp := coordinateMeasure_phase (parity ψ) (z := -Complex.I) (by simp)
  refine hp.trans ?_
  rw [show (fun x : ℝ => -x) = (fun x => 0 - x) by simp]
  exact coordinateMeasure_reflect (reflect_volume 0) ψ

theorem revival_position (ψ : Hilbert) :
    born (Spectral.evolve Q.hamiltonian.op Q.hamiltonian.isSelfAdjoint_op
      Q.actionScale Q.period ψ) = born ψ := by
  rw [Q.revival, ← neg_one_smul ℂ]
  exact coordinateMeasure_phase _ (by simp)

end Oscillator

namespace Well

open scoped ComplexConjugate

variable (Q : Well)

/-- At T/4 the symmetric component picks up −i and the antisymmetric
component picks up +1. -/
theorem quarter_phase (n : ℕ) :
    Spectral.phase Q.actionScale (Q.energy n) (Q.revivalTime / 4) =
      (1 - Complex.I) / 2 + (-(1 + Complex.I) / 2) * (-1 : ℂ) ^ n := by
  have hh := Complex.ofReal_ne_zero.mpr Q.hbar_pos.ne'
  have hm := Complex.ofReal_ne_zero.mpr Q.mass_pos.ne'
  have hL := Complex.ofReal_ne_zero.mpr Q.length_pos.ne'
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold Spectral.phase
  rw [Q.energy_formula, revivalTime]
  change Complex.exp ((-Complex.I / (Q.hbar : ℂ) * _) * _) = _
  rw [show (-Complex.I / (Q.hbar : ℂ) *
      ((Q.hbar ^ 2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 /
        (2 * Q.mass * Q.length ^ 2) : ℝ) : ℂ)) *
      ((4 * Q.mass * Q.length ^ 2 / (Real.pi * Q.hbar) / 4 : ℝ) : ℂ) =
      -((Real.pi : ℂ) / 2 * Complex.I * ((n : ℂ) + 1) ^ 2) by
        push_cast
        field_simp]
  rcases Nat.even_or_odd n with hn | hn
  · rw [hn.neg_one_pow]
    obtain ⟨k, rfl⟩ := hn
    rw [show -((Real.pi : ℂ) / 2 * Complex.I * ((↑(k + k : ℕ) : ℂ) + 1) ^ 2) =
        (-(Real.pi : ℂ) / 2 * Complex.I) +
          -((↑(k * (k + 1) : ℕ) : ℂ) * (2 * Real.pi * Complex.I)) by push_cast; ring]
    rw [Complex.exp_add, Complex.exp_neg_pi_div_two_mul_I,
      Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I]
    ring
  · rw [hn.neg_one_pow]
    obtain ⟨k, rfl⟩ := hn
    rw [show -((Real.pi : ℂ) / 2 * Complex.I * ((↑(2 * k + 1 : ℕ) : ℂ) + 1) ^ 2) =
        -((↑((k + 1 : ℕ) ^ 2) : ℂ) * (2 * Real.pi * Complex.I)) by push_cast; ring]
    rw [Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I]
    ring

/-- Fractional revival as an exact superposition of the original and
reflected states, with their relative phase fixed. -/
theorem quarter_revival (ψ : Q.State) :
    Spectral.evolve Q.hamiltonian.op Q.hamiltonian.isSelfAdjoint_op Q.actionScale
      (Q.revivalTime / 4) ψ =
      ((1 - Complex.I) / 2) • ψ + (-(1 + Complex.I) / 2) • Q.mirror ψ := by
  refine evolve_of_modes Q.system Q.actionScale (Q.revivalTime / 4)
    (((1 - Complex.I) / 2) • (1 : Q.State →L[ℂ] Q.State) +
      (-(1 + Complex.I) / 2) • Q.mirror.toContinuousLinearEquiv.toContinuousLinearMap)
    (fun n => ?_) ψ
  change ((1 - Complex.I) / 2) • Q.system.modes n +
    (-(1 + Complex.I) / 2) • Q.mirror (Q.system.modes n) = _
  rw [Q.mirror_mode, Q.system_level, Q.quarter_phase, add_smul, smul_smul]

private theorem split_norm (u v : ℂ) :
    ‖(1 - Complex.I) / 2 * u + (-(1 + Complex.I) / 2) * v‖ ^ 2 =
      (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 + (conj u * v).im := by
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- The position density contains an interference term when both parts of
the superposition are present at the same point. -/
theorem quarter_density (ψ : Q.State) :
    ∀ᵐ x ∂Q.measure, ‖Spectral.evolve Q.hamiltonian.op Q.hamiltonian.isSelfAdjoint_op
      Q.actionScale (Q.revivalTime / 4) ψ x‖ ^ 2 =
        (‖ψ x‖ ^ 2 + ‖ψ (Q.length - x)‖ ^ 2) / 2 +
        (conj (ψ x) * ψ (Q.length - x)).im := by
  rw [Q.quarter_revival]
  filter_upwards [Lp.coeFn_add (((1 - Complex.I) / 2) • ψ)
    ((-(1 + Complex.I) / 2) • Q.mirror ψ), Lp.coeFn_smul ((1 - Complex.I) / 2) ψ,
    Lp.coeFn_smul (-(1 + Complex.I) / 2) (Q.mirror ψ), Q.mirror_ae ψ] with x h₁ h₂ h₃ h₄
  rw [h₁, Pi.add_apply, h₂, h₃, Pi.smul_apply, Pi.smul_apply, h₄]
  exact split_norm _ _

/-- For a detector where the reflected wave vanishes, exactly half
of the original mass remains at a quarter revival. -/
theorem quarter_event (ψ : Q.State) {s : Set ℝ} (hs : MeasurableSet s)
    (h : ∀ᵐ x ∂Q.measure.restrict s, ψ (Q.length - x) = 0) :
    (coordinateMeasure (Spectral.evolve Q.hamiltonian.op Q.hamiltonian.isSelfAdjoint_op
      Q.actionScale (Q.revivalTime / 4) ψ)).real s = (coordinateMeasure ψ).real s / 2 := by
  rw [coordinateMeasure_real _ hs, coordinateMeasure_real _ hs, ← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (Q.quarter_density ψ), h] with x hx hz
  rw [hx, hz]
  simp

/-- Every normalized wavefunction initially confined to the left half has
probability 1/2 of being found there at a quarter revival time. -/
theorem quarter_left_half (ψ : Q.State) (hψ : ‖ψ‖ = 1)
    (hleft : ∀ᵐ x ∂Q.measure, Q.length / 2 ≤ x → ψ x = 0) :
    (coordinateMeasure (Spectral.evolve Q.hamiltonian.op Q.hamiltonian.isSelfAdjoint_op
      Q.actionScale (Q.revivalTime / 4) ψ)).real (Iio (Q.length / 2)) = 1 / 2 := by
  have hr : ∀ᵐ x ∂Q.measure, Q.length / 2 ≤ Q.length - x → ψ (Q.length - x) = 0 :=
    Q.reflect_measure.quasiMeasurePreserving.ae hleft
  have hz : ∀ᵐ x ∂Q.measure.restrict (Iio (Q.length / 2)), ψ (Q.length - x) = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Iio, ae_restrict_of_ae hr] with x hx hx'
    exact hx' (by change x < Q.length / 2 at hx; linarith)
  have hm : (coordinateMeasure ψ).real (Iio (Q.length / 2)) =
      (coordinateMeasure ψ).real univ := by
    rw [coordinateMeasure_real _ measurableSet_Iio, coordinateMeasure_real _ MeasurableSet.univ,
      setIntegral_univ, ← integral_indicator measurableSet_Iio]
    apply integral_congr_ae
    filter_upwards [hleft] with x hx
    by_cases hmem : x ∈ Iio (Q.length / 2)
    · exact indicator_of_mem hmem _
    · rw [indicator_of_notMem hmem, hx (le_of_not_gt hmem)]
      simp
  rw [Q.quarter_event ψ measurableSet_Iio hz, hm, coordinateMeasure_mass, hψ, one_pow]

end Well

end QM.Wave
