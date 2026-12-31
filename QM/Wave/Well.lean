module

public import QM.Wave
public import QM.Wave.EnergyBasis
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The one-dimensional infinite square well

The state space is L² on (0,L] for Lebesgue measure. Endpoints are null.
The *smooth representatives* of the basis vectors satisfy both Dirichlet
conditions. Odd extension and interval Parseval imply completeness of the
sine basis. Closing the operator on finite sine sums gives a self-adjoint
Hamiltonian with the specified domain and simple energy levels.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ComplexInnerProductSpace ComplexConjugate

namespace QM.Wave

/-- An interval of length L, with infinite potential walls at 0 and L. -/
structure Well extends FreeParticle where
  length : ℝ
  length_pos : 0 < length

namespace Well

variable (Q : Well)

abbrev measure : Measure ℝ := volume.restrict (Ioc 0 Q.length)
abbrev State := Lp ℂ 2 Q.measure

/-- Angular wave numbers, extended to integer indices for odd extension. -/
def waveNumber (j : ℤ) : ℝ := j * Real.pi / Q.length

def amplitude : ℝ := Real.sqrt (2 / Q.length)

theorem amplitude_pos : 0 < Q.amplitude :=
  Real.sqrt_pos.mpr (div_pos zero_lt_two Q.length_pos)

theorem amplitude_sq : (Q.amplitude : ℂ) ^ 2 = 2 / Q.length := by
  exact_mod_cast Real.sq_sqrt (div_nonneg zero_le_two Q.length_pos.le)

/-- The analytic formula, also used for negative Fourier indices. -/
def sine (j : ℤ) (x : ℝ) : ℂ := Complex.sin ((Q.waveNumber j : ℂ) * x)

def mode (n : ℕ) (x : ℝ) : ℂ := Q.amplitude * Q.sine (n + 1) x

theorem wall_left (n : ℕ) : Q.mode n 0 = 0 := by simp [mode, sine]

private theorem waveNumber_mul_length (j : ℤ) :
    (Q.waveNumber j : ℂ) * Q.length = (j : ℂ) * Real.pi := by
  rw [waveNumber, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_intCast,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr Q.length_pos.ne')]

theorem wall_right (n : ℕ) : Q.mode n Q.length = 0 := by
  rw [mode, sine, Q.waveNumber_mul_length, Complex.sin_int_mul_pi, mul_zero]

theorem mode_continuous (n : ℕ) : Continuous (Q.mode n) := by
  unfold mode sine
  fun_prop

theorem mode_memLp (n : ℕ) : MemLp (Q.mode n) 2 Q.measure := by
  rw [memLp_two_iff_integrable_sq_norm (Q.mode_continuous n).aestronglyMeasurable]
  exact ((Q.mode_continuous n).norm.pow 2).integrableOn_Ioc

/-- The n = 0 vector is the first sine mode, with angular wave number π/L. -/
def vector (n : ℕ) : Q.State := (Q.mode_memLp n).toLp (Q.mode n)

theorem vector_ae (n : ℕ) : ⇑(Q.vector n) =ᵐ[Q.measure] Q.mode n :=
  (Q.mode_memLp n).coeFn_toLp

theorem inner_vector (n : ℕ) (ψ : Q.State) :
    ⟪Q.vector n, ψ⟫ = ∫ x in (0 : ℝ)..Q.length, Q.mode n x * ψ x := by
  rw [L2.inner_def, intervalIntegral.integral_of_le Q.length_pos.le]
  apply integral_congr_ae
  filter_upwards [Q.vector_ae n] with x hx
  rw [hx, RCLike.inner_apply']
  simp only [mode, sine, map_mul, Complex.conj_ofReal, ← Complex.sin_conj]

private theorem integral_cosine (j : ℤ) :
    (∫ x in (0 : ℝ)..Q.length, Complex.cos ((Q.waveNumber j : ℂ) * x)) =
      if j = 0 then (Q.length : ℂ) else 0 := by
  by_cases hj : j = 0
  · simp [hj, waveNumber, Complex.real_smul]
  have hk : (Q.waveNumber j : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr <| div_ne_zero
      (mul_ne_zero (Int.cast_ne_zero.mpr hj) Real.pi_ne_zero) Q.length_pos.ne'
  rw [integral_cos_mul_complex hk, Q.waveNumber_mul_length, Complex.sin_int_mul_pi,
    ite_eq_right hj]
  simp

private theorem mode_mul_mode (n m : ℕ) (x : ℝ) :
    Q.mode n x * Q.mode m x =
      (Q.length : ℂ)⁻¹ * (Complex.cos ((Q.waveNumber ((n : ℤ) - m) : ℂ) * x) -
        Complex.cos ((Q.waveNumber ((n : ℤ) + m + 2) : ℂ) * x)) := by
  have h₁ : (Q.waveNumber ((n : ℤ) - m) : ℂ) * x =
      (Q.waveNumber (n + 1) : ℂ) * x - (Q.waveNumber (m + 1) : ℂ) * x := by
    unfold waveNumber
    push_cast
    ring
  have h₂ : (Q.waveNumber ((n : ℤ) + m + 2) : ℂ) * x =
      (Q.waveNumber (n + 1) : ℂ) * x + (Q.waveNumber (m + 1) : ℂ) * x := by
    unfold waveNumber
    push_cast
    ring
  rw [h₁, h₂, Complex.cos_sub, Complex.cos_add]
  calc
    _ = (Q.amplitude : ℂ) ^ 2 * (Q.sine (n + 1) x * Q.sine (m + 1) x) := by
      unfold mode
      ring
    _ = _ := by
      rw [Q.amplitude_sq]
      unfold sine
      ring

theorem orthonormal : Orthonormal ℂ Q.vector := by
  rw [orthonormal_iff_ite]
  intro n m
  rw [Q.inner_vector]
  have hnm : (∫ x in (0 : ℝ)..Q.length, Q.mode n x * Q.vector m x) =
      ∫ x in (0 : ℝ)..Q.length, Q.mode n x * Q.mode m x := by
    rw [intervalIntegral.integral_of_le Q.length_pos.le,
      intervalIntegral.integral_of_le Q.length_pos.le]
    exact integral_congr_ae (Filter.EventuallyEq.rfl.mul (Q.vector_ae m))
  have hp : (n : ℤ) + m + 2 ≠ 0 := by omega
  rw [hnm]
  simp_rw [Q.mode_mul_mode]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    Q.integral_cosine, Q.integral_cosine, ite_eq_right hp, sub_zero]
  by_cases h : n = m
  · simp [h, Q.length_pos.ne']
  · simp [h, show (n : ℤ) - m ≠ 0 by omega]

/-! ## Completeness from interval Parseval -/

/-- Zero extension on the right half, then antisymmetrization. -/
def oddExtension (ψ : Q.State) (x : ℝ) : ℂ :=
  (Ioc 0 Q.length).indicator (⇑ψ) x - (Ioc 0 Q.length).indicator (⇑ψ) (-x)

private theorem oddExtension_pos (ψ : Q.State) {x : ℝ} (hx : x ∈ Ioc 0 Q.length) :
    Q.oddExtension ψ x = ψ x := by
  have hn : -x ∉ Ioc 0 Q.length := fun h => (neg_neg_of_pos hx.1).not_ge h.1.le
  rw [oddExtension, indicator_of_mem hx, indicator_of_notMem hn, sub_zero]

private theorem oddExtension_neg (ψ : Q.State) (x : ℝ) :
    Q.oddExtension ψ (-x) = -Q.oddExtension ψ x := by
  simp only [oddExtension, neg_neg, neg_sub]

theorem oddExtension_memLp (ψ : Q.State) : MemLp (Q.oddExtension ψ) 2 volume := by
  have h : MemLp ((Ioc 0 Q.length).indicator (⇑ψ)) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr (Lp.memLp ψ)
  exact h.sub (h.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure ℝ)))

private theorem sine_pairing_zero (ψ : Q.State) (hψ : ∀ n, ⟪Q.vector n, ψ⟫ = 0) (j : ℤ) :
    (∫ x in (0 : ℝ)..Q.length, Q.sine j x * ψ x) = 0 := by
  have hpos (n : ℕ) : (∫ x in (0 : ℝ)..Q.length, Q.sine (n + 1) x * ψ x) = 0 := by
    have h := hψ n
    rw [Q.inner_vector] at h
    simp only [mode, mul_assoc] at h
    rw [intervalIntegral.integral_const_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr Q.amplitude_pos.ne')
  cases j with
  | ofNat n =>
    cases n with
    | zero => simp [sine, waveNumber]
    | succ n => exact hpos n
  | negSucc n =>
    have hs : Q.sine (Int.negSucc n) = -Q.sine (n + 1) := by
      funext x
      have hk : Q.waveNumber (Int.negSucc n) = -Q.waveNumber (n + 1) := by
        rw [show Int.negSucc n = -((n : ℤ) + 1) by omega, waveNumber, waveNumber,
          Int.cast_neg, neg_mul, neg_div]
      simp only [sine, hk, Complex.ofReal_neg, neg_mul, Complex.sin_neg, Pi.neg_apply]
    rw [hs]
    simp only [Pi.neg_apply, neg_mul, intervalIntegral.integral_neg, hpos, neg_zero]

private theorem fourier_pairing_zero (ψ : Q.State) (hψ : ∀ n, ⟪Q.vector n, ψ⟫ = 0) (j : ℤ) :
    AddCircle.fourierCoeffOn (neg_lt_self Q.length_pos) (Q.oddExtension ψ) j = 0 := by
  let k := (Q.waveNumber j : ℂ)
  let F := fun x : ℝ => Complex.exp (-(k * x) * Complex.I) * Q.oddExtension ψ x
  have hi (a b : ℝ) : IntervalIntegrable F volume a b := by
    have hf : IntervalIntegrable (Q.oddExtension ψ) volume a b := by
      rw [intervalIntegrable_iff]
      exact (((Q.oddExtension_memLp ψ).locallyIntegrable (by norm_num)).integrableOn_isCompact
        isCompact_uIcc).mono_set Ioc_subset_Icc_self
    exact hf.continuousOn_mul (by fun_prop)
  have hn : IntervalIntegrable (fun x => F (-x)) volume 0 Q.length := by
    simpa using (IntervalIntegrable.iff_comp_neg (by simp)).mp (hi 0 (-Q.length))
  have hs : (∫ x in -Q.length..Q.length, F x) =
      ∫ x in (0 : ℝ)..Q.length, (F (-x) + F x) := by
    rw [intervalIntegral.integral_add hn (hi 0 Q.length), intervalIntegral.integral_comp_neg,
      neg_zero, intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  have hzero : (∫ x in -Q.length..Q.length, F x) = 0 := by
    rw [hs]
    calc
      _ = ∫ x in (0 : ℝ)..Q.length, (-2 * Complex.I) * (Q.sine j x * ψ x) := by
        apply intervalIntegral.integral_congr_Ioo_of_le Q.length_pos.le
        intro x hx
        simp only [F, k, Complex.ofReal_neg, mul_neg, neg_neg, Q.oddExtension_neg,
          Q.oddExtension_pos ψ (show x ∈ Ioc 0 Q.length from ⟨hx.1, hx.2.le⟩),
          Complex.exp_mul_I, Complex.sin_neg, Complex.cos_neg, sine]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, Q.sine_pairing_zero ψ hψ, mul_zero]
  rw [AddCircle.fourierCoeffOn_eq_integral]
  have hk : (fun x : ℝ =>
      AddCircle.fourier (-j) (x : AddCircle (Q.length - -Q.length)) • Q.oddExtension ψ x) = F := by
    funext x
    rw [AddCircle.fourier_coe_apply, smul_eq_mul]
    dsimp only [F, k]
    congr 2
    simp only [waveNumber, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_intCast,
      Complex.ofReal_sub, Complex.ofReal_neg, Int.cast_neg]
    rw [show (Q.length : ℂ) - -Q.length = 2 * Q.length by ring, div_eq_mul_inv,
      div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hk, hzero, smul_zero]

theorem zero_of_orthogonal (ψ : Q.State) (hψ : ∀ n, ⟪Q.vector n, ψ⟫ = 0) : ψ = 0 := by
  have hL := neg_lt_self Q.length_pos
  have hmem := (Q.oddExtension_memLp ψ).restrict (Ioc (-Q.length) Q.length)
  have hp := AddCircle.tsum_sq_fourierCoeffOn hL hmem
  simp only [Q.fourier_pairing_zero ψ hψ, norm_zero, zero_pow (by decide : 2 ≠ 0),
    tsum_zero, smul_eq_mul, intervalIntegral.integral_of_le hL.le] at hp
  have hzero := (mul_eq_zero.mp hp.symm).resolve_left (inv_ne_zero (sub_pos.mpr hL).ne')
  have hz := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    ((memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem)).mp hzero
  have hmono : Q.measure ≤ volume.restrict (Ioc (-Q.length) Q.length) :=
    Measure.restrict_mono_set volume (Ioc_subset_Ioc (neg_nonpos.mpr Q.length_pos.le) le_rfl)
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [ae_mono hmono hz, ae_restrict_mem measurableSet_Ioc] with x hx hx'
  simpa [Q.oddExtension_pos ψ hx'] using hx

/-- All square-integrable states on the physical interval are limits of sine sums. -/
theorem complete : (Submodule.span ℂ (Set.range Q.vector)).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro ψ hψ
  apply Q.zero_of_orthogonal ψ
  intro n
  exact (Submodule.mem_orthogonal _ _).mp hψ _ (Submodule.subset_span (Set.mem_range_self n))

/-! ## Dirichlet Hamiltonian -/

/-- The kinetic differential expression in the interior. -/
def differential (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(Q.hbar : ℂ) ^ 2 / (2 * Q.mass) * deriv (deriv f) x

/-- The ground level has n = 0, so the physical wave number uses n+1. -/
def energy (n : ℕ) : ℝ :=
  Q.hbar ^ 2 * Q.waveNumber (n + 1) ^ 2 / (2 * Q.mass)

theorem energy_formula (n : ℕ) :
    Q.energy n = Q.hbar ^ 2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 /
      (2 * Q.mass * Q.length ^ 2) := by
  simp only [energy, waveNumber, Int.cast_add, Int.cast_natCast, Int.cast_one]
  ring

theorem energy_strictMono : StrictMono Q.energy := by
  intro m n h
  rw [Q.energy_formula, Q.energy_formula]
  have hh := Q.hbar_pos
  have hm := Q.mass_pos
  have hL := Q.length_pos
  have hk : (m : ℝ) + 1 < n + 1 := add_lt_add_left (Nat.cast_lt.mpr h) _
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hk (by positivity) two_ne_zero)
      (by positivity)) (by positivity)

theorem differential_mode (n : ℕ) (x : ℝ) :
    Q.differential (Q.mode n) x = (Q.energy n : ℂ) * Q.mode n x := by
  let k := (Q.waveNumber (n + 1) : ℂ)
  have hk (y : ℝ) : HasDerivAt (fun z : ℂ => k * z) k (y : ℂ) := hasDerivAt_const_mul k
  have hd : deriv (Q.mode n) =
      fun y : ℝ => (Q.amplitude : ℂ) * (Complex.cos (k * y) * k) := by
    funext y
    exact ((hk y).csin.comp_ofReal.const_mul (Q.amplitude : ℂ)).deriv
  have hd' := (((hk x).ccos.comp_ofReal.mul_const k).const_mul (Q.amplitude : ℂ)).deriv
  rw [differential, hd, hd']
  simp only [mode, sine, energy, k, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring

def system : EnergyBasis ℕ Q.State where
  modes := HilbertBasis.mk Q.orthonormal Q.complete.ge
  level := Q.energy

theorem system_mode (n : ℕ) : Q.system.modes n = Q.vector n := by
  simp only [system, HilbertBasis.coe_mk]

theorem system_level (n : ℕ) : Q.system.level n = Q.energy n := rfl

abbrev hamiltonian : QuantumMechanics.Hamiltonian Q.State := Q.system.hamiltonian

theorem vector_mem_domain (n : ℕ) : Q.vector n ∈ Q.hamiltonian.op.domain := by
  rw [← Q.system_mode]
  exact Q.system.mode_mem_domain n

theorem hamiltonian_vector (n : ℕ) :
    Q.hamiltonian.op ⟨Q.vector n, Q.vector_mem_domain n⟩ = (Q.energy n : ℂ) • Q.vector n := by
  have h := Q.system.hamiltonian_mode n
  symm
  apply (LinearPMap.image_iff (Q.vector_mem_domain n)).mpr
  rw [← Q.system_mode]
  exact (LinearPMap.image_iff (Q.system.mode_mem_domain n)).mp h.symm

/-- The eigenvector equation agrees almost everywhere with the kinetic
expression on the regular representative satisfying the two wall conditions. -/
theorem hamiltonian_differential (n : ℕ) :
    ⇑(Q.hamiltonian.op ⟨Q.vector n, Q.vector_mem_domain n⟩) =ᵐ[Q.measure]
      Q.differential (Q.mode n) := by
  rw [Q.hamiltonian_vector]
  filter_upwards [Lp.coeFn_smul (Q.energy n : ℂ) (Q.vector n), Q.vector_ae n] with x h₁ h₂
  rw [h₁, Pi.smul_apply, h₂, smul_eq_mul, Q.differential_mode]

theorem domain_iff (ψ : Q.State) :
    ψ ∈ Q.hamiltonian.op.domain ↔ Summable (fun n =>
      ‖(Q.energy n : ℂ) * ⟪Q.vector n, ψ⟫‖ ^ 2) := by
  simpa only [HilbertBasis.repr_apply_apply, Q.system_mode, Q.system_level] using
    Q.system.mem_domain_iff ψ

theorem eigenvalue_iff (z : ℂ) :
    (∃ ψ : Q.hamiltonian.op.domain,
      (ψ : Q.State) ≠ 0 ∧ Q.hamiltonian.op ψ = z • (ψ : Q.State)) ↔
      ∃ n, (Q.energy n : ℂ) = z := Q.system.eigenvalue_iff z

theorem eigenspace_simple (n : ℕ) (ψ : Q.hamiltonian.op.domain)
    (he : Q.hamiltonian.op ψ = (Q.energy n : ℂ) • (ψ : Q.State)) :
    (ψ : Q.State) = ⟪Q.vector n, (ψ : Q.State)⟫ • Q.vector n := by
  simpa only [HilbertBasis.repr_apply_apply, Q.system_mode] using
    Q.system.eigenspace_simple Q.energy_strictMono.injective n ψ he

theorem ground_energy_bound (ψ : Q.hamiltonian.op.domain) (hψ : ‖(ψ : Q.State)‖ = 1) :
    Q.hbar ^ 2 * Real.pi ^ 2 / (2 * Q.mass * Q.length ^ 2) ≤
      (⟪(ψ : Q.State), Q.hamiltonian.op ψ⟫).re := by
  have h := Q.system.lower_bound (Q.energy 0)
    (fun n => Q.energy_strictMono.monotone (Nat.zero_le n)) ψ
  simpa [hψ, Q.energy_formula] using h

end Well
end QM.Wave
