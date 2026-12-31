module

public import QM.Wave
public import QM.Wave.EnergyBasis
public import QM.Wave.Plancherel
public import Physlib.QuantumMechanics.HarmonicOscillator.OneDimension.Completeness
public import Physlib.QuantumMechanics.HarmonicOscillator.OneDimension.TISE

/-!
# The one-dimensional harmonic oscillator

Mass, angular frequency and reduced Planck constant are arbitrary positive
reals. Physlib supplies the Hermite functions for a fixed reference value of
the reduced Planck constant. Adjusting its mass keeps the oscillator length
unchanged. Rescaling the differential expression then gives the desired
equation. The L¹ ∩ L² Plancherel identity removes the analytic hypothesis
from the completeness theorem.

The self-adjoint Hamiltonian is the closure of the operator on finite
Hermite sums. Its domain and point spectrum follow from the energy basis.
-/

@[expose] public section
noncomputable section

open MeasureTheory QuantumMechanics.OneDimension
open scoped ComplexInnerProductSpace

namespace QM.Wave

/-- One-dimensional harmonic confinement. -/
structure Oscillator extends FreeParticle where
  omega : ℝ
  omega_pos : 0 < omega

namespace Oscillator

/-- Completeness of Physlib's original reference modes, with no additional
assumption about integral Fourier transforms. -/
theorem reference_complete (R : HarmonicOscillator) :
    (Submodule.span ℂ (Set.range fun n =>
      QuantumMechanics.OneDimension.HilbertSpace.mk (R.eigenfunction_memHS n))).topologicalClosure = ⊤ :=
  R.eigenfunction_completeness (fun h₁ h₂ => plancherel h₁ h₂)

variable (Q : Oscillator)

/-- The auxiliary oscillator uses Physlib's reference constant and the same
value of m / ℏ as the target oscillator. -/
def reference : HarmonicOscillator where
  m := Q.mass * (Constants.ℏ : ℝ) / Q.hbar
  ω := Q.omega
  hm := div_pos (mul_pos Q.mass_pos Constants.ℏ_pos) Q.hbar_pos
  hω := Q.omega_pos

theorem length_sq : Q.reference.ξ ^ 2 = Q.hbar / (Q.mass * Q.omega) := by
  rw [HarmonicOscillator.ξ_sq]
  dsimp only [reference]
  have hm := Q.mass_pos.ne'
  have hw := Q.omega_pos.ne'
  have hh := Q.hbar_pos.ne'
  have h₀ := Constants.ℏ_ne_zero
  field_simp

/-- Differential expression on ordinary functions. Its use as an operator
on L² is justified on the Hermite span below. -/
def differential (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(Q.hbar : ℂ) ^ 2 / (2 * Q.mass) * deriv (deriv f) x +
    1 / 2 * Q.mass * Q.omega ^ 2 * (x : ℂ) ^ 2 * f x

/-- The change of parameters is an exact identity of differential expressions. -/
theorem differential_scale (f : ℝ → ℂ) (x : ℝ) :
    Q.differential f x =
      ((Q.hbar / (Constants.ℏ : ℝ) : ℝ) : ℂ) * Q.reference.schrodingerOperator f x := by
  simp only [differential, HarmonicOscillator.schrodingerOperator, reference,
    Complex.ofReal_div, Complex.ofReal_mul]
  have hm := Complex.ofReal_ne_zero.mpr Q.mass_pos.ne'
  have hh := Complex.ofReal_ne_zero.mpr Q.hbar_pos.ne'
  have h₀ := Constants.ℏ_ofReal_ne_zero
  field_simp

/-- The physical energy of the nth mode. -/
def energy (n : ℕ) : ℝ := (n + 1 / 2) * Q.hbar * Q.omega

theorem energy_scale (n : ℕ) :
    Q.energy n = Q.hbar / (Constants.ℏ : ℝ) * Q.reference.eigenValue n := by
  dsimp only [energy, HarmonicOscillator.eigenValue, reference]
  have h₀ := Constants.ℏ_ne_zero
  field_simp

theorem ground_energy : Q.energy 0 = Q.hbar * Q.omega / 2 := by
  simp only [energy, Nat.cast_zero]
  ring

theorem energy_strictMono : StrictMono Q.energy := by
  intro m n hmn
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
    (add_lt_add_left (Nat.cast_lt.mpr hmn) _) Q.hbar_pos) Q.omega_pos

theorem energy_gap (n : ℕ) : Q.energy (n + 1) - Q.energy n = Q.hbar * Q.omega := by
  simp only [energy, Nat.cast_add, Nat.cast_one]
  ring

/-- Normalized Hermite functions in position space. -/
def mode (n : ℕ) : ℝ → ℂ := Q.reference.eigenfunction n

/-- Pointwise time-independent Schrödinger equation for each mode. -/
theorem differential_mode (n : ℕ) (x : ℝ) :
    Q.differential (Q.mode n) x = (Q.energy n : ℂ) * Q.mode n x := by
  rw [Q.differential_scale, mode, HarmonicOscillator.schrodingerOperator_eigenfunction,
    Q.energy_scale, Complex.ofReal_mul, mul_assoc]

/-- The orthonormal Hermite basis and its energies. -/
def system : EnergyBasis ℕ Hilbert where
  modes := HilbertBasis.mk Q.reference.eigenfunction_orthonormal
    (reference_complete Q.reference).ge
  level := Q.energy

theorem system_mode (n : ℕ) :
    Q.system.modes n = QuantumMechanics.OneDimension.HilbertSpace.mk (Q.reference.eigenfunction_memHS n) := by
  simp only [system, HilbertBasis.coe_mk]

theorem system_level (n : ℕ) : Q.system.level n = Q.energy n := rfl

theorem mode_ae (n : ℕ) : ⇑(Q.system.modes n) =ᵐ[volume] Q.mode n := by
  rw [Q.system_mode]
  exact QuantumMechanics.OneDimension.HilbertSpace.coe_mk_ae (Q.reference.eigenfunction_memHS n)

theorem differentiable_mode (n : ℕ) : Differentiable ℝ (Q.mode n) :=
  fun x => Q.reference.eigenfunction_differentiableAt x n

theorem differentiable_deriv_mode (n : ℕ) : Differentiable ℝ (deriv (Q.mode n)) := by
  intro x
  cases n with
  | zero =>
    rw [mode, HarmonicOscillator.deriv_eigenfunction_zero']
    fun_prop
  | succ n =>
    rw [mode, HarmonicOscillator.deriv_eigenfunction_succ]
    fun_prop

/-- A pair in L² obtained from a twice differentiable representative and
the result of applying the differential expression to that representative. -/
def DifferentialPair (ψ φ : Hilbert) : Prop :=
  ∃ f : ℝ → ℂ, Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧
    ⇑ψ =ᵐ[volume] f ∧ ⇑φ =ᵐ[volume] Q.differential f

private theorem pair_add {ψ φ η ζ : Hilbert}
    (h : Q.DifferentialPair ψ φ) (k : Q.DifferentialPair η ζ) :
    Q.DifferentialPair (ψ + η) (φ + ζ) := by
  obtain ⟨f, hf, hf', hψ, hφ⟩ := h
  obtain ⟨g, hg, hg', hη, hζ⟩ := k
  have hd : deriv (f + g) = deriv f + deriv g :=
    funext fun x => deriv_add (hf x) (hg x)
  refine ⟨f + g, hf.add hg, hd.symm ▸ hf'.add hg', ?_, ?_⟩
  · exact (Lp.coeFn_add ψ η).trans (hψ.add hη)
  · refine (Lp.coeFn_add φ ζ).trans ((hφ.add hζ).trans ?_)
    apply Filter.Eventually.of_forall
    intro x
    simp only [Pi.add_apply, differential, hd, deriv_add (hf' x) (hg' x)]
    ring

private theorem pair_smul {ψ φ : Hilbert} (h : Q.DifferentialPair ψ φ) (c : ℂ) :
    Q.DifferentialPair (c • ψ) (c • φ) := by
  obtain ⟨f, hf, hf', hψ, hφ⟩ := h
  have hd : deriv (c • f) = c • deriv f := funext fun x => deriv_const_smul c (hf x)
  refine ⟨c • f, hf.const_smul c, hd.symm ▸ hf'.const_smul c, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul c ψ, hψ] with x h₁ h₂
    rw [h₁, Pi.smul_apply, h₂, Pi.smul_apply]
  · filter_upwards [Lp.coeFn_smul c φ, hφ] with x h₁ h₂
    rw [h₁, Pi.smul_apply, h₂]
    simp only [differential, hd, deriv_const_smul c (hf' x), Pi.smul_apply, smul_eq_mul]
    ring

private theorem pair_mode (n : ℕ) :
    Q.DifferentialPair (Q.system.modes n) ((Q.energy n : ℂ) • Q.system.modes n) := by
  refine ⟨Q.mode n, Q.differentiable_mode n, Q.differentiable_deriv_mode n, Q.mode_ae n, ?_⟩
  filter_upwards [Lp.coeFn_smul (Q.energy n : ℂ) (Q.system.modes n), Q.mode_ae n]
    with x h₁ h₂
  rw [h₁, Pi.smul_apply, h₂, smul_eq_mul, Q.differential_mode]

private theorem core_induction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗ.[ℂ] H) (b : ℕ → H) (hd : T.domain = Submodule.span ℂ (Set.range b))
    (R : H → H → Prop) (hz : R 0 0)
    (hm : ∀ n, ∃ hn : b n ∈ T.domain, R (b n) (T ⟨b n, hn⟩))
    (ha : ∀ {x y z v}, R x y → R z v → R (x + z) (y + v))
    (hs : ∀ {x y}, R x y → ∀ c : ℂ, R (c • x) (c • y))
    (ψ : T.domain) : R (ψ : H) (T ψ) := by
  let V : Submodule ℂ H := {
    carrier := {x | ∃ hx : x ∈ T.domain, R x (T ⟨x, hx⟩)}
    zero_mem' := by
      refine ⟨T.domain.zero_mem, ?_⟩
      change R 0 (T 0)
      rwa [LinearPMap.map_zero]
    add_mem' := by
      rintro x y ⟨hx, h⟩ ⟨hy, k⟩
      refine ⟨T.domain.add_mem hx hy, ?_⟩
      change R (x + y) (T ((⟨x, hx⟩ : T.domain) + ⟨y, hy⟩))
      rw [LinearPMap.map_add]
      exact ha h k
    smul_mem' := by
      rintro c x ⟨hx, h⟩
      refine ⟨T.domain.smul_mem c hx, ?_⟩
      change R (c • x) (T (c • (⟨x, hx⟩ : T.domain)))
      rw [LinearPMap.map_smul]
      exact hs h c }
  have hV : T.domain ≤ V := by
    rw [hd, Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact hm n
  obtain ⟨_, h⟩ := hV ψ.property
  exact h

/-- On every finite Hermite sum the core acts by the ordinary differential
expression. We choose a twice differentiable representative before taking derivatives. -/
theorem core_differential (ψ : Q.system.core.domain) :
    Q.DifferentialPair (ψ : Hilbert) (Q.system.core ψ) := by
  refine core_induction Q.system.core Q.system.modes rfl Q.DifferentialPair
    ?_ ?_ Q.pair_add Q.pair_smul ψ
  · simpa only [zero_smul] using Q.pair_smul (Q.pair_mode 0) 0
  · intro n
    refine ⟨Q.system.mode_mem_core n, ?_⟩
    rw [Q.system.core_mode, Q.system_level]
    exact Q.pair_mode n

/-- Complete orthonormal expansion, convergent in the L² norm. -/
theorem expansion (ψ : Hilbert) :
    HasSum (fun n => ⟪Q.system.modes n, ψ⟫ • Q.system.modes n) ψ := by
  simpa only [HilbertBasis.repr_apply_apply] using Q.system.modes.hasSum_repr ψ

/-- The self-adjoint Hamiltonian with the Hermite span as a core. -/
abbrev hamiltonian : QuantumMechanics.Hamiltonian Hilbert := Q.system.hamiltonian

theorem domain_iff (ψ : Hilbert) :
    ψ ∈ Q.hamiltonian.op.domain ↔
      Summable (fun n => ‖(Q.energy n : ℂ) * ⟪Q.system.modes n, ψ⟫‖ ^ 2) := by
  simpa only [HilbertBasis.repr_apply_apply, Q.system_level] using Q.system.mem_domain_iff ψ

/-- The only possible eigenvalues are the quantized levels. -/
theorem eigenvalue_iff (z : ℂ) :
    (∃ ψ : Q.hamiltonian.op.domain,
      (ψ : Hilbert) ≠ 0 ∧ Q.hamiltonian.op ψ = z • (ψ : Hilbert)) ↔
      ∃ n, (Q.energy n : ℂ) = z :=
  Q.system.eigenvalue_iff z

theorem eigenspace_simple (n : ℕ) (ψ : Q.hamiltonian.op.domain)
    (he : Q.hamiltonian.op ψ = (Q.energy n : ℂ) • (ψ : Hilbert)) :
    (ψ : Hilbert) = ⟪Q.system.modes n, (ψ : Hilbert)⟫ • Q.system.modes n := by
  rw [← HilbertBasis.repr_apply_apply]
  exact Q.system.eigenspace_simple Q.energy_strictMono.injective n ψ he

/-- Zero-point energy is a lower bound for every normalized state in the domain. -/
theorem zero_point_bound (ψ : Q.hamiltonian.op.domain) (hψ : ‖(ψ : Hilbert)‖ = 1) :
    Q.hbar * Q.omega / 2 ≤ (⟪(ψ : Hilbert), Q.hamiltonian.op ψ⟫).re := by
  have h := Q.system.lower_bound (Q.energy 0)
    (fun n => Q.energy_strictMono.monotone (Nat.zero_le n)) ψ
  simpa only [Q.ground_energy, hψ, one_pow, mul_one] using h

end Oscillator
end QM.Wave
