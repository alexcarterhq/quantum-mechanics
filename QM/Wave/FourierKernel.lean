module

public import QM.Wave.FourierRevival
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The exact Fourier transform at one quarter of the oscillator period

Let κ = mω/(2πℏ), using cycles per unit length as the Fourier variable.
For every L² state, the quarter-period propagator acts almost everywhere
as ψ ↦ exp(−iπ/4) √κ · 𝓕ψ(κx). The scalar phase is fixed by the vacuum
energy. On integrable states the ordinary Fourier integral gives the kernel.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped FourierTransform Topology

namespace QM.Wave.Oscillator

/-- Cyclic frequency per unit position in the Fourier image. -/
def cyclicScale (Q : Oscillator) : ℝ := Q.mass * Q.omega / (2 * Real.pi * Q.hbar)

/-- The phase accumulated by the vacuum in a quarter period. -/
def vacuumPhase : ℂ := Complex.exp (-(Real.pi : ℂ) / 4 * Complex.I)

theorem norm_vacuumPhase : ‖vacuumPhase‖ = 1 := by
  simp [vacuumPhase, Complex.norm_exp]

variable (Q : Oscillator)

theorem cyclicScale_pos : 0 < Q.cyclicScale :=
  div_pos (mul_pos Q.mass_pos Q.omega_pos) (mul_pos (mul_pos zero_lt_two Real.pi_pos) Q.hbar_pos)

theorem cyclicScale_length :
    Real.pi * Q.cyclicScale = 1 / (2 * Q.reference.ξ ^ 2) := by
  rw [cyclicScale, Q.length_sq]
  have hh := Q.hbar_pos.ne'
  have hm := Q.mass_pos.ne'
  have hw := Q.omega_pos.ne'
  have hp := Real.pi_ne_zero
  field_simp

theorem quarter_vacuum_phase :
    Coherent.phase (Q.omega / 2) (Q.period / 4) = vacuumPhase := by
  unfold Coherent.phase vacuumPhase
  congr 1
  calc
    _ = -(((Q.omega * (Q.period / 4) : ℝ) : ℂ) / 2) * Complex.I := by push_cast; ring
    _ = _ := by rw [Q.angle_quarter]; push_cast; ring

/-- The normalized ground state is a fixed point of the rescaled
Fourier transform. -/
theorem fourier_ground (x : ℝ) :
    (Real.sqrt Q.cyclicScale : ℂ) * 𝓕 (Q.mode 0) (Q.cyclicScale * x) = Q.mode 0 x := by
  let A : ℂ := 1 / (Real.sqrt (Real.sqrt Real.pi * Q.reference.ξ) : ℂ)
  let g := fun y : ℝ => Complex.exp (-(Real.pi : ℂ) * Q.cyclicScale * (y : ℂ) ^ 2)
  have hscale : (Real.pi : ℂ) * Q.cyclicScale = 1 / (2 * (Q.reference.ξ : ℂ) ^ 2) := by
    exact_mod_cast Q.cyclicScale_length
  have he : Q.mode 0 = A • g := by
    funext y
    rw [mode, Q.reference.eigenfunction_zero, Pi.smul_apply, smul_eq_mul]
    unfold A g
    rw [neg_mul, hscale]
    rw [show -(1 / (2 * (Q.reference.ξ : ℂ) ^ 2)) * (y : ℂ) ^ 2 =
      -(y : ℂ) ^ 2 / (2 * (Q.reference.ξ : ℂ) ^ 2) by ring]
  have hp : 0 < (Q.cyclicScale : ℂ).re := Q.cyclicScale_pos
  have hg := congrFun (fourier_gaussian_pi hp) (Q.cyclicScale * x)
  have hs : (Q.cyclicScale : ℂ) ^ (1 / 2 : ℂ) = Real.sqrt Q.cyclicScale := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Q.cyclicScale_pos.le, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
  have hk := Complex.ofReal_ne_zero.mpr Q.cyclicScale_pos.ne'
  have hsqrt := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Q.cyclicScale_pos).ne'
  have hmul (k : ℝ) : 𝓕 (A • g) k = A * 𝓕 g k := by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun u => by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_left_comm]
  rw [he, hmul, Pi.smul_apply, smul_eq_mul]
  unfold g
  rw [hg, hs, Complex.ofReal_mul]
  rw [show -(Real.pi : ℂ) / Q.cyclicScale * ((Q.cyclicScale : ℂ) * x) ^ 2 =
      -(Real.pi : ℂ) * Q.cyclicScale * (x : ℂ) ^ 2 by field_simp]
  field_simp

private theorem scaled_ae (r : ℝ) (hr : r ≠ 0) {p : ℝ → Prop} (hp : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ x ∂volume, p (r * x) :=
  (Measure.quasiMeasurePreserving_smul volume hr).ae hp

theorem fourier_ground_ae :
    ∀ᵐ x ∂volume, (Real.sqrt Q.cyclicScale : ℂ) *
      fourier Q.ground (Q.cyclicScale * x) = Q.ground x := by
  have hψ := Q.mode_ae 0
  have h₂ := (Lp.memLp Q.ground).ae_eq hψ
  have he : Q.ground = h₂.toLp (Q.mode 0) := Lp.ext (hψ.trans h₂.coeFn_toLp.symm)
  have hf : ⇑(fourier Q.ground) =ᵐ[volume] 𝓕 (Q.mode 0) := by
    rw [he]
    exact fourier_integral_ae (Q.reference.eigenfunction_integrable 0) h₂
  filter_upwards [scaled_ae _ Q.cyclicScale_pos.ne' hf, hψ] with x hx hy
  rw [hx, Q.fourier_ground, ground, hy]

theorem quarter_boosted_ground (p : ℝ) :
    Q.evolution (Q.period / 4) (Q.boost p Q.ground) =
      vacuumPhase • translation (p / (Q.mass * Q.omega)) Q.ground := by
  rw [← Q.displacement_zero_position, Q.evolve_displaced_ground, Q.quarter_vacuum_phase]
  simp [rotateX, rotateP, Q.angle_quarter]

private theorem quarter_fourier_boost (p : ℝ) :
    ∀ᵐ x ∂volume, Q.evolution (Q.period / 4) (Q.boost p Q.ground) x =
      (vacuumPhase * Real.sqrt Q.cyclicScale) *
        fourier (Q.boost p Q.ground) (Q.cyclicScale * x) := by
  let d := p / (Q.mass * Q.omega)
  have hs (x : ℝ) : Q.cyclicScale * (x - d) = Q.cyclicScale * x - Q.frequencyShift p := by
    have hh := Q.hbar_pos.ne'
    have hm := Q.mass_pos.ne'
    have hw := Q.omega_pos.ne'
    unfold cyclicScale d FreeParticle.frequencyShift
    rw [mul_sub]
    congr 1
    field_simp
  rw [Q.quarter_boosted_ground, Q.fourier_boost]
  filter_upwards [Lp.coeFn_smul vacuumPhase (translation d Q.ground),
    translation_ae d Q.ground,
    scaled_ae _ Q.cyclicScale_pos.ne' (translation_ae (Q.frequencyShift p) (fourier Q.ground)),
    (measurePreserving_sub_right volume d).quasiMeasurePreserving.ae Q.fourier_ground_ae]
    with x h₁ h₂ h₃ h₄
  change (vacuumPhase • translation d Q.ground : Hilbert) x = _
  rw [h₁, Pi.smul_apply, smul_eq_mul, h₂, h₃, ← hs, mul_assoc, h₄]

/-- Extend a relation between two bounded L² operators from a total set.
The rescaling preserves null sets. Two subsequences yield a common set of
pointwise convergence on which the relation passes to the limit. -/
private theorem extend_scaled {S : Set Hilbert}
    (hd : (Submodule.span ℂ S).topologicalClosure = ⊤)
    (A B : Hilbert →L[ℂ] Hilbert) {r : ℝ} (hr : r ≠ 0) (z : ℂ)
    (h : ∀ ψ ∈ S, ∀ᵐ x ∂volume, A ψ x = z * B ψ (r * x)) (ψ : Hilbert) :
    ∀ᵐ x ∂volume, A ψ x = z * B ψ (r * x) := by
  have hs (φ : Hilbert) (hφ : φ ∈ Submodule.span ℂ S) :
      ∀ᵐ x ∂volume, A φ x = z * B φ (r * x) := by
    induction hφ using Submodule.span_induction with
    | mem v hv => exact h v hv
    | zero =>
      rw [_root_.map_zero, _root_.map_zero]
      filter_upwards [Lp.coeFn_zero ℂ 2 volume,
        scaled_ae _ hr (Lp.coeFn_zero ℂ 2 volume)] with x ha hb
      rw [ha, hb, Pi.zero_apply, Pi.zero_apply, mul_zero]
    | add u v _ _ hu hv =>
      rw [_root_.map_add, _root_.map_add]
      filter_upwards [Lp.coeFn_add (A u) (A v), scaled_ae _ hr (Lp.coeFn_add (B u) (B v)),
        hu, hv] with x ha hb hx hy
      rw [ha, hb, Pi.add_apply, Pi.add_apply, hx, hy, mul_add]
    | smul c u _ hu =>
      rw [_root_.map_smul, _root_.map_smul]
      filter_upwards [Lp.coeFn_smul c (A u), scaled_ae _ hr (Lp.coeFn_smul c (B u)), hu]
        with x ha hb hx
      rw [ha, hb, Pi.smul_apply, Pi.smul_apply, hx, smul_eq_mul, smul_eq_mul, mul_left_comm]
  have hc : ψ ∈ closure (↑(Submodule.span ℂ S) : Set Hilbert) := by
    rw [← Submodule.topologicalClosure_coe, hd]
    exact Submodule.mem_top
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hc
  have hA := (A.continuous.tendsto ψ).comp hlim
  obtain ⟨s, hs', h₁⟩ := (tendstoInMeasure_of_tendsto_Lp hA).exists_seq_tendsto_ae
  have hB := (B.continuous.tendsto ψ).comp (hlim.comp hs'.tendsto_atTop)
  obtain ⟨j, hj, h₂⟩ := (tendstoInMeasure_of_tendsto_Lp hB).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂volume, ∀ n, A (u n) x = z * B (u n) (r * x) :=
    ae_all_iff.mpr fun n => hs (u n) (hu n)
  filter_upwards [h₁, scaled_ae _ hr h₂, hall] with x hx hy he
  refine tendsto_nhds_unique (hx.comp hj.tendsto_atTop) ?_
  exact (hy.const_mul z).congr' (Eventually.of_forall fun n => (he (s (j n))).symm)

/-- Exact Fourier transform of an arbitrary L² state at a quarter of the
oscillator period. This includes the square root of the Jacobian and the
global phase determined by the zero-point energy. -/
theorem quarter_fourier (ψ : Hilbert) :
    ∀ᵐ x ∂volume, Q.evolution (Q.period / 4) ψ x =
      (vacuumPhase * Real.sqrt Q.cyclicScale) * fourier ψ (Q.cyclicScale * x) := by
  refine extend_scaled Q.boosted_ground_complete (Q.evolution (Q.period / 4))
    fourier.toContinuousLinearEquiv.toContinuousLinearMap Q.cyclicScale_pos.ne' _ ?_ ψ
  rintro _ ⟨p, rfl⟩
  exact Q.quarter_fourier_boost p

/-- For an integrable input, the same equality uses the ordinary Fourier
integral, with the physical phase −mωxy/ℏ in its kernel. -/
theorem quarter_kernel (ψ : Hilbert) (hi : Integrable (⇑ψ)) :
    ∀ᵐ x ∂volume, Q.evolution (Q.period / 4) ψ x =
      (vacuumPhase * Real.sqrt Q.cyclicScale) *
        ∫ y : ℝ, Complex.exp (((-Q.mass * Q.omega * x * y / Q.hbar : ℝ) : ℂ) *
          Complex.I) * ψ y := by
  have hf : ⇑(fourier ψ) =ᵐ[volume] 𝓕 (⇑ψ) := by
    have he := fourier_integral_ae hi (Lp.memLp ψ)
    rw [Lp.toLp_coeFn] at he
    exact he
  filter_upwards [Q.quarter_fourier ψ, scaled_ae _ Q.cyclicScale_pos.ne' hf] with x hx hy
  rw [hx, hy, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  have hp := Real.pi_ne_zero
  have hh := Q.hbar_pos.ne'
  simp only [smul_eq_mul, show -2 * Real.pi * y * (Q.cyclicScale * x) =
      -Q.mass * Q.omega * x * y / Q.hbar by unfold cyclicScale; field_simp]

end QM.Wave.Oscillator
