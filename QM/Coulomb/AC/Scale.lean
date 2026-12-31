module

public import QM.Coulomb.AC.Inverse
import Mathlib.Tactic.Module

/-!
# Real scales and the original Coulomb Hamiltonian
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb.AC

open QuantumMechanics MeasureTheory Filter
open scoped InnerProductSpace Topology

open Compact

variable (H : HydrogenAtom 3) (w : Window) {r : ℝ}

/-- The factors of r in the potential and of r² in the kinetic operator
are different. The variable energy E/r in the pencil makes the physical
energy exactly E after conjugation. -/
theorem scaled_equation (hr : 0 < r) (y : X) :
    ∃ hu : dilation r (state H w y) ∈ (hamiltonian H).domain,
      hamiltonian H ⟨_,hu⟩ - (w.E : ℂ) • dilation r (state H w y) =
        (r : ℂ) • dilation r (pencil H w r y) +
          ((r : ℂ) * w.δ * Complex.I) • dilation r (state H w y) := by
  obtain ⟨hd,he⟩ := dilated_hamiltonian H hr (base H w y)
    (potential_inclusion H (base H w y).property)
  change dilation r (state H w y) ∈ (hamiltonian H).domain at hd
  refine ⟨hd,?_⟩
  have hdil : hamiltonian H ⟨_,hd⟩ = (r : ℂ)^2 • dilation r (hamiltonian H (base H w y)) +
      ((r : ℂ) - (r : ℂ)^2) • dilation r (potentialPart H (base H w y)) := he
  rw [hdil, pencil_equation, decompose]
  change _ = (r : ℂ) • dilation r (kineticPart H (base H w y) + potentialPart H (base H w y) +
    ((r : ℂ) - 1) • kineticPart H (base H w y) -
    ((w.E : ℂ) / r + w.δ * Complex.I) • state H w y) + _
  have hne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  simp only [map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul, mul_add,
    mul_div_cancel₀ _ hne]
  module

theorem solve_equation (hr : r ∈ Set.Icc (1:ℝ) (9/8)) (x : X) :
    ∃ hu : dilation r (solve H w r x) ∈ (hamiltonian H).domain,
      hamiltonian H ⟨_,hu⟩ - (w.E : ℂ) • dilation r (solve H w r x) =
        (r : ℂ) • dilation r x + ((r : ℂ) * w.δ * Complex.I) • dilation r (solve H w r x) := by
  have he := scaled_equation H w (zero_lt_one.trans_le hr.1) (Ring.inverse (pencil H w r) x)
  rw [pencil_solve H w (box_real hr)] at he
  exact he

end QM.Coulomb.AC
