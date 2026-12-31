module

public import QM.Lindblad.Fixed.Unique
public import QM.Lindblad.Stationary

/-! # Fixed observables and uniqueness for faithful stationary states -/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Model

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] (M : Model d ι)

/-- If a faithful state is stationary, uniqueness of stationary density
matrices is equivalent to all fixed operators being scalar. -/
theorem unique_iff_fixed {ρ : MState d} (h : M.Stationary ρ) (hp : ρ.m.PosDef) :
    (∀ σ, M.Stationary σ → σ = ρ) ↔
      ∀ B : Mat d, (∀ t, M.observable t B = B) → ∃ z : ℂ, B = z • (1 : Mat d) := by
  simp_rw [M.unique_iff_scalar h hp, M.frigerio h hp, ScalarCommutant]

theorem unique_faithful_iff :
    (∃ ρ : MState d, ρ.m.PosDef ∧ M.Stationary ρ ∧ (∀ σ, M.Stationary σ → σ = ρ)) ↔
      (∃ ρ : MState d, ρ.m.PosDef ∧ M.Stationary ρ) ∧ M.ScalarCommutant := by
  constructor
  · rintro ⟨ρ,hp,h,hu⟩
    exact ⟨⟨ρ,hp,h⟩, M.scalar_of_unique h hp hu⟩
  rintro ⟨⟨ρ,hp,h⟩,hc⟩
  exact ⟨ρ,hp,h,(M.unique_iff_scalar h hp).mpr hc⟩

end Model

end QM.Lindblad
end
