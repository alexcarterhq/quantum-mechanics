module

public import QM.Coulomb.Compact.Shift

/-!
# The Coulomb spectrum below zero

For the three-dimensional point potential −k/|x| every negative spectral
energy is a genuine eigenvalue of finite multiplicity. Even at an eigenvalue
the range of H − E is closed, excluding negative continuous spectrum under
the Physlib definition. The argument does not assume k > 0 or a formula for
the energy levels.

The key input is `Compact.relative_kinetic`, proved by Fourier inversion
and dominated convergence in the graph norm of the free operator.
-/

@[expose] public section
noncomputable section

namespace QM.Coulomb

open QuantumMechanics
open scoped InnerProductSpace

variable (H : HydrogenAtom 3) {E : ℝ}

/-- For every negative shift, the image of H − E is closed. -/
theorem negative_closed_range (hE : E < 0) :
    IsClosed ((hamiltonian H - (E : ℂ) • 1).toFun.range : Set (SpaceDHilbertSpace 3)) :=
  (Compact.negative_compactAtZero H hE).closed_range
    (Compact.shift_closed (closure_self_adjoint H).isClosed _)

/-- On the orthogonal complement of the eigenspace, a bounded inverse
estimate holds even when E itself is an eigenvalue. -/
theorem negative_inverse_bound (hE : E < 0) :
    let T := hamiltonian H - (E : ℂ) • 1
    ∃ C : ℝ, 0 < C ∧ ∀ u : T.domain, (u : SpaceDHilbertSpace 3) ∈ T.kerᗮ →
      ‖(u : SpaceDHilbertSpace 3)‖ ≤ C * ‖T u‖ :=
  (Compact.negative_compactAtZero H hE).inverse_bound
    (Compact.shift_closed (closure_self_adjoint H).isClosed _)

/-- Each negative eigenspace is finite-dimensional. -/
theorem negative_finite_kernel (hE : E < 0) :
    FiniteDimensional ℂ (hamiltonian H - (E : ℂ) • 1).ker :=
  (Compact.negative_compactAtZero H hE).finite_kernel
    (Compact.shift_closed (closure_self_adjoint H).isClosed _)

/-- In Physlib the continuous spectrum is defined by failure of closed range. -/
theorem negative_not_continuous (hE : E < 0) :
    (E : ℂ) ∉ (hamiltonian H).continuousSpectrum :=
  fun h => LinearPMap.mem_continuousSpectrum_iff.mp h (negative_closed_range H hE)

/-- Every negative spectral energy is an eigenvalue. -/
theorem negative_spectrum_iff_point (hE : E < 0) :
    (E : ℂ) ∈ (hamiltonian H).spectrum ↔ (E : ℂ) ∈ (hamiltonian H).pointSpectrum := by
  rw [LinearPMap.IsClosed.spectrum_eq (closure_self_adjoint H).isClosed,
    LinearPMap.IsSelfAdjoint.residualSpectrum_eq_empty (closure_self_adjoint H),
    Set.union_empty, Set.mem_union, or_iff_left (negative_not_continuous H hE)]

end QM.Coulomb

end
