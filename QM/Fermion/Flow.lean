module

public import QM.Fermion.Hopping
public import QM.Dynamics
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact evolution under one hopping term

For a generator satisfying X³ = X the zero eigenspace stays fixed and
the two nonzero eigenvalues contribute a single harmonic frequency.
We verify the solution against the bounded exponential propagator.
-/

@[expose] public section
noncomputable section
namespace QM.Fermion

open Complex (I)

section Cubic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def cubicOrbit (X : E →L[ℂ] E) (g : ℝ) (x : E) (t : ℝ) : E :=
  (x - X (X x)) + ((Real.cos (g * t) : ℂ) • X (X x) +
    (-I * (Real.sin (g * t) : ℂ)) • X x)

theorem cubicOrbit_zero (X : E →L[ℂ] E) (g : ℝ) (x : E) : cubicOrbit X g x 0 = x := by
  simp [cubicOrbit]

theorem cubicOrbit_solves (h : Hbar) (X : E →L[ℂ] E) (hX : X * (X * X) = X)
    (g : ℝ) (x : E) :
    Bounded.IsSolution h (((h.val * g : ℝ) : ℂ) • X) (cubicOrbit X g x) := by
  intro t
  have hx : X (X (X x)) = X x := congrArg (fun A : E →L[ℂ] E => A x) hX
  have hscale : (-I / (h.val : ℂ)) * ((h.val * g : ℝ) : ℂ) = -I * (g : ℂ) := by
    have hne := Complex.ofReal_ne_zero.mpr h.property.ne'
    rw [Complex.ofReal_mul]
    field_simp
  have ha : HasDerivAt (fun u : ℝ => g * u) g t := by
    simpa using (hasDerivAt_id' t).const_mul g
  have hd := (hasDerivAt_const t (x - X (X x))).add
    ((ha.cos.ofReal_comp.smul_const (X (X x))).add
      ((ha.sin.ofReal_comp.const_mul (-I)).smul_const (X x)))
  refine hd.congr_deriv ?_
  rw [zero_add, Bounded.generator, smul_apply, smul_apply, smul_smul, hscale,
    cubicOrbit, map_add, map_sub, hx, sub_self, zero_add, map_add,
    map_smul, map_smul, hx, smul_add, smul_smul, smul_smul, add_comm]
  congr 2 <;> apply Complex.ext <;> simp [-Complex.ofReal_sin, -Complex.ofReal_cos] <;> ring

variable [CompleteSpace E]

theorem evolve_cubic (h : Hbar) (X : E →L[ℂ] E) (hX : X * (X * X) = X)
    (g t : ℝ) (x : E) :
    Bounded.evolve h (((h.val * g : ℝ) : ℂ) • X) t x = cubicOrbit X g x t :=
  Bounded.evolve_eq_of_solution h _ x (cubicOrbit_solves h X hX g x) (cubicOrbit_zero X g x) t

end Cubic

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

/-- g is the signed coupling in angular-frequency units. -/
def hamiltonian (h : Hbar) (g : ℝ) (i j : ι) : Op ι :=
  ((h.val * g : ℝ) : ℂ) • hopping i j

def evolve (h : Hbar) (g : ℝ) (i j : ι) (t : ℝ) : Op ι :=
  Bounded.evolve h (hamiltonian h g i j) t

theorem hamiltonian_selfAdjoint (h : Hbar) (g : ℝ) (i j : ι) :
    IsSelfAdjoint (hamiltonian h g i j) := by
  rw [isSelfAdjoint_iff, hamiltonian, star_smul, (hopping_selfAdjoint i j).star_eq]
  simp

theorem evolve_unitary (h : Hbar) (g : ℝ) (i j : ι) (t : ℝ) :
    evolve h g i j t ∈ unitary (Op ι) :=
  Bounded.unitary_evolve h _ (hamiltonian_selfAdjoint h g i j) t

theorem number_conserved (h : Hbar) (g : ℝ) (i j : ι) (t : ℝ) :
    Bounded.heisenberg h (hamiltonian h g i j) (number ι) t = number ι := by
  apply Bounded.conserved h _ (hamiltonian_selfAdjoint h g i j)
  apply ContinuousLinearMap.ext
  intro ψ
  change number ι (((h.val * g : ℝ) : ℂ) • hopping i j ψ) =
    ((h.val * g : ℝ) : ℂ) • hopping i j (number ι ψ)
  rw [map_smul]
  exact congrArg (fun A : Op ι => ((h.val * g : ℝ) : ℂ) • A ψ) (number_hopping i j).eq

theorem hopping_evolution (h : Hbar) (g t : ℝ) {i j : ι} (hij : i ≠ j) (ψ : Space ι) :
    evolve h g i j t ψ = cubicOrbit (hopping i j) g ψ t :=
  evolve_cubic h _ (hopping_cubic hij) g t ψ

theorem evolve_stationary (h : Hbar) (g t : ℝ) {i j : ι} (hij : i ≠ j) (ψ : Space ι)
    (hx : hopping i j ψ = 0) : evolve h g i j t ψ = ψ := by
  rw [hopping_evolution h g t hij, cubicOrbit, hx, map_zero, sub_zero, smul_zero,
    smul_zero, add_zero, add_zero]

theorem evolve_filled (h : Hbar) (g t : ℝ) {i j : ι} {s : Finset ι}
    (hij : i ≠ j) (hi : i ∈ s) (hj : j ∈ s) :
    evolve h g i j t (ket s) = ket s :=
  evolve_stationary h g t hij _ (hopping_full hij hi hj)

theorem evolve_empty (h : Hbar) (g t : ℝ) {i j : ι} {s : Finset ι}
    (hij : i ≠ j) (hi : i ∉ s) (hj : j ∉ s) :
    evolve h g i j t (ket s) = ket s :=
  evolve_stationary h g t hij _ (hopping_empty hi hj)

/-- The relative sign of the two amplitudes records the spectator occupations. -/
theorem evolve_single (h : Hbar) (g t : ℝ) {i j : ι} {s : Finset ι}
    (hij : i ≠ j) (hi : i ∉ s) (hj : j ∉ s) :
    evolve h g i j t (ket (insert i s)) =
      (Real.cos (g * t) : ℂ) • ket (insert i s) +
      (-I * (Real.sin (g * t) : ℂ) * (sign i s * sign j s)) • ket (insert j s) := by
  rw [hopping_evolution h g t hij, cubicOrbit, hopping_single_twice hij hi hj,
    sub_self, zero_add, hopping_single hij hi hj, smul_smul]

theorem departure_probability (h : Hbar) (g t : ℝ) {i j : ι} {s : Finset ι}
    (hij : i ≠ j) (hi : i ∉ s) (hj : j ∉ s) :
    Projective.weight (occupation i) (evolve h g i j t (ket (insert i s))) =
      Real.cos (g * t) ^ 2 := by
  rw [evolve_single h g t hij hi hj, Projective.weight, map_add, map_smul, map_smul,
    occupation_ket, occupation_ket, ite_eq_left (Finset.mem_insert_self _ _),
    ite_eq_right (by simp [hij, hi]), smul_zero, add_zero, norm_smul, norm_ket,
    mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem arrival_probability (h : Hbar) (g t : ℝ) {i j : ι} {s : Finset ι}
    (hij : i ≠ j) (hi : i ∉ s) (hj : j ∉ s) :
    Projective.weight (occupation j) (evolve h g i j t (ket (insert i s))) =
      Real.sin (g * t) ^ 2 := by
  rw [evolve_single h g t hij hi hj, Projective.weight, map_add, map_smul, map_smul,
    occupation_ket, occupation_ket, ite_eq_right (by simp [Ne.symm hij, hj]),
    ite_eq_left (Finset.mem_insert_self _ _), smul_zero, zero_add, norm_smul, norm_ket,
    mul_one, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul,
    sign_norm, sign_norm, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end QM.Fermion
end
