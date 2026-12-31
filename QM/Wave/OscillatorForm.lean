module

public import QM.Wave.HermiteModes
public import QM.Wave.EnergyDynamics
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import QM.Coherent.Quadrature
public import QM.Coherent.Number

/-!
# The oscillator energy form on the common domain

The Hermite transform carries D(X) ∩ D(P) exactly onto the common
creation and annihilation domain in ℓ². Here the number representation
of the quadratures agrees with the maximal position and momentum
operators. Finite mean energy is equivalent to membership in this
common domain, strictly weaker than a finite second energy moment.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped ComplexInnerProductSpace ComplexConjugate

namespace QM.Wave.Oscillator

open Coherent (step annihilation creation)

variable (Q : Oscillator)

theorem lowerMode_hasSum (v : Coherent.domain) :
    HasSum (fun n => v.val n • Q.lowerMode n)
      (Q.system.modes.repr.symm (annihilation v)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, lowerMode, Nat.cast_zero, Real.sqrt_zero,
    Complex.ofReal_zero, zero_smul, smul_zero, sub_zero, Nat.add_sub_cancel]
  refine (Q.system.modes.hasSum_repr_symm (annihilation v)).congr_fun fun n => ?_
  rw [smul_smul, Coherent.annihilation_apply, Coherent.step, Nat.cast_add, Nat.cast_one,
    mul_comm]

theorem upperMode_hasSum (v : Coherent.domain) :
    HasSum (fun n => v.val n • Q.upperMode n)
      (Q.system.modes.repr.symm (creation v)) := by
  have h := Q.system.modes.hasSum_repr_symm (creation v)
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [Finset.sum_range_one, Coherent.creation_zero, zero_smul, sub_zero] at h
  refine h.congr_fun fun n => ?_
  rw [upperMode, smul_smul, Coherent.creation_succ, mul_comm]

private theorem graph_hasSum {A : Hilbert →ₗ.[ℂ] Hilbert} (hA : IsSelfAdjoint A)
    {f g : ℕ → Hilbert} {ψ χ : Hilbert} (hf : HasSum f ψ) (hg : HasSum g χ)
    (hfg : ∀ n, (f n, g n) ∈ A.graph) : (ψ, χ) ∈ A.graph := by
  apply IsClosed.mem_of_tendsto hA.isClosed (hf.prodMk hg)
  exact Eventually.of_forall fun s => A.graph.sum_mem fun n _ => hfg n

/-- Position as the sum of the ladder operators on their entire common domain. -/
theorem position_ladder_graph (v : Coherent.domain) :
    (Q.system.modes.repr.symm v.val,
      Q.system.modes.repr.symm (Coherent.position Q.positionWidth v)) ∈ position.graph := by
  rw [Coherent.position, _root_.map_smul, _root_.map_add]
  apply graph_hasSum position_selfAdjoint (Q.system.modes.hasSum_repr_symm v.val)
    (((Q.lowerMode_hasSum v).add (Q.upperMode_hasSum v)).const_smul (Q.positionWidth : ℂ))
  intro n
  rw [← smul_add, smul_comm (Q.positionWidth : ℂ)]
  exact position.graph.smul_mem (v.val n) (Q.position_mode_graph n)

/-- Momentum as the difference of the ladder operators. -/
theorem momentum_ladder_graph (v : Coherent.domain) :
    (Q.system.modes.repr.symm v.val,
      Q.system.modes.repr.symm (Coherent.momentum Q.momentumWidth v)) ∈
      Q.momentumOperator.graph := by
  rw [Coherent.momentum, _root_.map_smul, _root_.map_sub]
  apply graph_hasSum Q.momentumOperator_selfAdjoint (Q.system.modes.hasSum_repr_symm v.val)
    (((Q.upperMode_hasSum v).sub (Q.lowerMode_hasSum v)).const_smul
      (Complex.I * Q.momentumWidth))
  intro n
  rw [← smul_sub, smul_comm (Complex.I * Q.momentumWidth)]
  exact Q.momentumOperator.graph.smul_mem (v.val n) (Q.momentum_mode_graph n)

theorem repr_position {ψ : Hilbert} (hx : ψ ∈ position.domain)
    (hv : Q.system.modes.repr ψ ∈ Coherent.domain) :
    Q.system.modes.repr (position ⟨ψ, hx⟩) =
      Coherent.position Q.positionWidth ⟨Q.system.modes.repr ψ, hv⟩ := by
  have h := Q.position_ladder_graph ⟨Q.system.modes.repr ψ, hv⟩
  simp only [LinearIsometryEquiv.symm_apply_apply] at h
  rw [← (LinearPMap.image_iff hx).mpr h, LinearIsometryEquiv.apply_symm_apply]

theorem repr_momentum {ψ : Hilbert} (hp : ψ ∈ Q.momentumOperator.domain)
    (hv : Q.system.modes.repr ψ ∈ Coherent.domain) :
    Q.system.modes.repr (Q.momentumOperator ⟨ψ, hp⟩) =
      Coherent.momentum Q.momentumWidth ⟨Q.system.modes.repr ψ, hv⟩ := by
  have h := Q.momentum_ladder_graph ⟨Q.system.modes.repr ψ, hv⟩
  simp only [LinearIsometryEquiv.symm_apply_apply] at h
  rw [← (LinearPMap.image_iff hp).mpr h, LinearIsometryEquiv.apply_symm_apply]

private theorem coefficient_of_graph {A : Hilbert →ₗ.[ℂ] Hilbert} (hA : IsSelfAdjoint A)
    {ψ χ : Hilbert} (hψ : ψ ∈ A.domain) (n : ℕ) (hg : (Q.system.modes n, χ) ∈ A.graph) :
    Q.system.modes.repr (A ⟨ψ, hψ⟩) n = ⟪χ, ψ⟫ := by
  have hm := LinearPMap.mem_domain_of_mem_graph hg
  rw [HilbertBasis.repr_apply_apply, (LinearPMap.image_iff hm).mpr hg]
  exact (LinearPMap.IsSelfAdjoint.isSymmetric hA ⟨Q.system.modes n, hm⟩ ⟨ψ, hψ⟩).symm

/-- The coordinate sequence of the formal annihilation operator is
square-summable whenever both measured second moments are finite. -/
theorem repr_mem_ladder {ψ : Hilbert} (hx : ψ ∈ position.domain)
    (hp : ψ ∈ Q.momentumOperator.domain) :
    Q.system.modes.repr ψ ∈ Coherent.domain := by
  let v := Q.system.modes.repr ψ
  let x := Q.system.modes.repr (position ⟨ψ, hx⟩)
  let p := Q.system.modes.repr (Q.momentumOperator ⟨ψ, hp⟩)
  let w : Coherent.Space := (1 / 2 : ℂ) • ((Q.positionWidth : ℂ)⁻¹ • x -
    (Complex.I * Q.momentumWidth)⁻¹ • p)
  have he : Coherent.lowerSeq v = (w : ℕ → ℂ) := by
    have hx₀ := Complex.ofReal_ne_zero.mpr Q.positionWidth_pos.ne'
    have hp₀ := mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr Q.momentumWidth_pos.ne')
    funext n
    have hX : x n = (Q.positionWidth : ℂ) * (⟪Q.lowerMode n, ψ⟫ + ⟪Q.upperMode n, ψ⟫) := by
      rw [show x n = _ from Q.coefficient_of_graph position_selfAdjoint hx n
        (Q.position_mode_graph n), inner_smul_left, Complex.conj_ofReal, inner_add_left]
    have hP : p n = Complex.I * Q.momentumWidth *
        (⟪Q.lowerMode n, ψ⟫ - ⟪Q.upperMode n, ψ⟫) := by
      rw [show p n = _ from Q.coefficient_of_graph Q.momentumOperator_selfAdjoint hp n
        (Q.momentum_mode_graph n), inner_smul_left, inner_sub_left,
        map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    change step n * Q.system.modes.repr ψ (n + 1) =
      (1 / 2 : ℂ) * ((Q.positionWidth : ℂ)⁻¹ * x n -
        (Complex.I * Q.momentumWidth)⁻¹ * p n)
    rw [hX, hP, inv_mul_cancel_left₀ hx₀, inv_mul_cancel_left₀ hp₀, upperMode,
      HilbertBasis.repr_apply_apply, inner_smul_left, Coherent.conj_step]
    ring
  change Memℓp (Coherent.lowerSeq v) 2
  rw [he]
  exact w.memℓp

theorem ladder_domain_iff (ψ : Hilbert) :
    Q.system.modes.repr ψ ∈ Coherent.domain ↔
      ψ ∈ position.domain ∧ ψ ∈ Q.momentumOperator.domain := by
  refine ⟨fun hv => ?_, fun h => Q.repr_mem_ladder h.1 h.2⟩
  have hx := LinearPMap.mem_domain_of_mem_graph
    (Q.position_ladder_graph ⟨Q.system.modes.repr ψ, hv⟩)
  have hp := LinearPMap.mem_domain_of_mem_graph
    (Q.momentum_ladder_graph ⟨Q.system.modes.repr ψ, hv⟩)
  simpa only [LinearIsometryEquiv.symm_apply_apply] using And.intro hx hp

theorem positionWidth_sq : Q.positionWidth ^ 2 = Q.hbar / (2 * Q.mass * Q.omega) := by
  rw [positionWidth, div_pow, mul_pow, Real.sq_sqrt zero_le_two, Q.length_sq]
  ring

theorem momentumWidth_sq : Q.momentumWidth ^ 2 = Q.hbar * Q.mass * Q.omega / 2 := by
  have hh := Q.hbar_pos.ne'
  have hm := Q.mass_pos.ne'
  have hw := Q.omega_pos.ne'
  rw [momentumWidth, div_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Q.length_sq]
  field_simp

private theorem quadrature_form (v : Coherent.domain) :
    ‖Coherent.momentum Q.momentumWidth v‖ ^ 2 / (2 * Q.mass) +
      Q.mass * Q.omega ^ 2 / 2 * ‖Coherent.position Q.positionWidth v‖ ^ 2 =
      Q.hbar * Q.omega * (‖annihilation v‖ ^ 2 + (1 / 2) * ‖v.val‖ ^ 2) := by
  have hm := Q.mass_pos.ne'
  have hw := Q.omega_pos.ne'
  rw [Coherent.position, Coherent.momentum, norm_smul, norm_smul, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    Q.positionWidth_sq, Q.momentumWidth_sq, norm_sub_rev]
  calc
    _ = Q.hbar * Q.omega / 4 * (‖annihilation v + creation v‖ ^ 2 +
        ‖annihilation v - creation v‖ ^ 2) := by
      field_simp
      ring
    _ = _ := by
      rw [parallelogram_law_with_norm ℂ, Coherent.creation_norm_sq]
      ring

/-- The nonnegative energy series converges to the kinetic plus potential
quadratic form. Neither term requires applying an unbounded operator twice. -/
theorem energy_form_hasSum {ψ : Hilbert} (hx : ψ ∈ position.domain)
    (hp : ψ ∈ Q.momentumOperator.domain) :
    HasSum (fun n => Q.energy n * Q.system.probability ψ n)
      (‖Q.momentumOperator ⟨ψ, hp⟩‖ ^ 2 / (2 * Q.mass) +
        Q.mass * Q.omega ^ 2 / 2 * ‖position ⟨ψ, hx⟩‖ ^ 2) := by
  have hv := Q.repr_mem_ladder hx hp
  let v : Coherent.domain := ⟨Q.system.modes.repr ψ, hv⟩
  rw [← Q.system.modes.repr.norm_map (Q.momentumOperator ⟨ψ, hp⟩),
    ← Q.system.modes.repr.norm_map (position ⟨ψ, hx⟩),
    Q.repr_momentum hp hv, Q.repr_position hx hv, Q.quadrature_form]
  have h := ((Coherent.annihilation_norm_hasSum v).add
    ((Coherent.norm_sq_hasSum v.val).mul_left (1 / 2))).mul_left (Q.hbar * Q.omega)
  refine h.congr_fun fun n => ?_
  unfold energy EnergyBasis.probability
  change _ = Q.hbar * Q.omega * ((n : ℝ) * ‖Q.system.modes.repr ψ n‖ ^ 2 +
    (1 / 2) * ‖Q.system.modes.repr ψ n‖ ^ 2)
  ring

theorem energy_form_domain_iff (ψ : Hilbert) :
    Summable (fun n => Q.energy n * Q.system.probability ψ n) ↔
      ψ ∈ position.domain ∧ ψ ∈ Q.momentumOperator.domain := by
  refine ⟨fun h => ?_, fun h => (Q.energy_form_hasSum h.1 h.2).summable⟩
  rw [← Q.ladder_domain_iff, Coherent.mem_domain_iff]
  have hh := Q.hbar_pos.ne'
  have hw := Q.omega_pos.ne'
  refine ((h.mul_left (Q.hbar * Q.omega)⁻¹).sub
    ((Q.system.probability_hasSum ψ).summable.mul_left (1 / 2))).congr fun n => ?_
  simp only [energy, EnergyBasis.probability]
  field_simp
  ring

theorem energy_pos (n : ℕ) : 0 < Q.energy n :=
  mul_pos (mul_pos (by positivity) Q.hbar_pos) Q.omega_pos

/-- Exact form domain expressed by the first absolute moment of the spectral
law. The vector may have an infinite second energy moment. -/
theorem integrable_energy_iff (ψ : Hilbert) :
    Integrable id (Q.system.resolution.diagonalMeasure ψ) ↔
      ψ ∈ position.domain ∧ ψ ∈ Q.momentumOperator.domain := by
  rw [Q.system.diagonalMeasure_eq_sum, integrable_sum_dirac_iff
    (fun _ => ENNReal.ofReal_ne_top), ← Q.energy_form_domain_iff]
  simp only [id_eq, Q.system_level, Real.norm_eq_abs, abs_of_pos (Q.energy_pos _),
    ENNReal.toReal_ofReal (Q.system.probability_nonneg ψ _), mul_comm]

/-- The first moment of the spectral distribution, including all states
on the form domain where an operator expectation may be undefined. -/
theorem energy_integral {ψ : Hilbert} (hx : ψ ∈ position.domain)
    (hp : ψ ∈ Q.momentumOperator.domain) :
    (∫ E, E ∂Q.system.resolution.diagonalMeasure ψ) =
      ‖Q.momentumOperator ⟨ψ, hp⟩‖ ^ 2 / (2 * Q.mass) +
        Q.mass * Q.omega ^ 2 / 2 * ‖position ⟨ψ, hx⟩‖ ^ 2 := by
  have hi := (Q.integrable_energy_iff ψ).mpr ⟨hx, hp⟩
  rw [Q.system.diagonalMeasure_eq_sum] at hi ⊢
  rw [integral_sum_dirac_eq_tsum (x := Q.system.level) (f := fun x : ℝ => x)
     (fun _ => ENNReal.ofReal_ne_top) hi.summable_of_dirac,
    ← (Q.energy_form_hasSum hx hp).tsum_eq]
  exact tsum_congr fun n => by
    rw [Q.system_level, ENNReal.toReal_ofReal (Q.system.probability_nonneg ψ n),
      smul_eq_mul, mul_comm]

end QM.Wave.Oscillator
