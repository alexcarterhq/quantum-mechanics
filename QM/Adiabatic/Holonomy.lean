module

public import QM.Adiabatic.Parallel
public import QM.Adiabatic.Horizontal

/-!
# Geometric phase for a great circle

The ground projection returns after a full turn. Its parallel lift
returns with a minus sign, independent of the choice of initial ket.
This is the holonomy of the ground line along this specific loop.
-/

@[expose] public section
noncomputable section
namespace QM.Adiabatic

open Spin
open scoped InnerProductSpace

theorem frame_horizontal (Ω : ℝ) (v : Space) (hv : ground Ω 0 v = v) :
    Horizontal (ground Ω) (fun t => frame Ω t v) where
  smooth t := (parallel_derivative Ω t v).differentiableAt
  fixed t := parallel_ground Ω t v hv
  normal t := parallel_orthogonal Ω t v hv

theorem unique_horizontal (Ω : ℝ) {ψ : ℝ → Space} (hψ : Horizontal (ground Ω) ψ) :
    ψ = fun t => frame Ω t (ψ 0) :=
  hψ.unique (frame_horizontal Ω (ψ 0) (hψ.fixed 0))
    (fun t => (ground_projection Ω t).isSelfAdjoint) 0 (by rw [frame_zero]; rfl)

theorem existsUnique_horizontal (Ω : ℝ) (v : Space) (hv : ground Ω 0 v = v) :
    ∃! ψ : ℝ → Space, Horizontal (ground Ω) ψ ∧ ψ 0 = v := by
  refine ⟨_, ⟨frame_horizontal Ω v hv, by rw [frame_zero]; rfl⟩, ?_⟩
  intro ψ hψ
  exact (unique_horizontal Ω hψ.1).trans (by rw [hψ.2])

theorem frame_cycle {Ω t : ℝ} (ht : Ω * t = 2 * Real.pi) :
    frame Ω t = -1 := by rw [frame, ht, rotation_two_pi]

theorem ground_cycle {Ω t : ℝ} (ht : Ω * t = 2 * Real.pi) :
    ground Ω t = ground Ω 0 := by
  apply frame_cancel (Ω := Ω) (t := t)
  rw [frame_intertwines, ground_zero, frame_cycle ht]
  apply ContinuousLinearMap.ext
  intro v
  change -(zMinus v) = zMinus (-v)
  exact (map_neg _ _).symm

theorem horizontal_cycle {Ω t : ℝ} (ht : Ω * t = 2 * Real.pi) {ψ : ℝ → Space}
    (hψ : Horizontal (ground Ω) ψ) : ψ t = -(ψ 0) := by
  have h := congrFun (unique_horizontal Ω hψ) t
  rw [h, frame_cycle ht]
  rfl

/-- The holonomy of the horizontal ground ket at the end of the loop is −1. -/
theorem berry_holonomy {Ω t : ℝ} (ht : Ω * t = 2 * Real.pi) {ψ : ℝ → Space}
    (hψ : Horizontal (ground Ω) ψ) (hn : ‖ψ 0‖ = 1) :
    ground Ω t = ground Ω 0 ∧ ⟪ψ 0, ψ t⟫_ℂ = -1 := by
  refine ⟨ground_cycle ht, ?_⟩
  rw [horizontal_cycle ht hψ, inner_neg_right, inner_self_eq_norm_sq_to_K, hn]
  simp

theorem horizontal_double_cycle {Ω t : ℝ} (ht : Ω * t = 4 * Real.pi) {ψ : ℝ → Space}
    (hψ : Horizontal (ground Ω) ψ) : ψ t = ψ 0 := by
  have h := congrFun (unique_horizontal Ω hψ) t
  rw [h, frame, ht, rotation_four_pi]
  rfl

end QM.Adiabatic
end
