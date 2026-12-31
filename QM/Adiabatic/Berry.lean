module

public import QM.Adiabatic.Holonomy
public import QM.Adiabatic.Comparison

/-!
# Geometric phase of the actual evolving spin

Factoring out the ground energy phase leaves a state that converges to
the horizontal lift, including its sign. The operator comparison controls
the error for the physical Hamiltonian without adding a control field.
-/

@[expose] public section
noncomputable section
namespace QM.Adiabatic

open Spin Filter
open Complex (I)
open scoped Topology InnerProductSpace

def dynamicalPhase (ω t : ℝ) : ℂ := Complex.exp (((ω * t / 2 : ℝ) : ℂ) * I)

theorem dynamicalPhase_norm (ω t : ℝ) : ‖dynamicalPhase ω t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem rotation_z_phase (ω t : ℝ) (v : Space) (hv : zMinus v = v) :
    rotation pauliZ (ω * t) v = dynamicalPhase ω t • v := by
  rw [rotation_apply, (zMinus_fixed_iff v).mp hv, neg_mul, neg_smul, smul_neg, neg_neg,
    ← add_smul, dynamicalPhase, Complex.exp_ofReal_mul_I, mul_comm I]

theorem ideal_ground (ω θ τ s : ℝ) (v : Space) (hv : ground θ 0 v = v) :
    ideal ω θ τ s v = dynamicalPhase ω (τ * s) • frame θ s v := by
  rw [ground_zero] at hv
  change frame θ s (rotation pauliZ (ω * (τ * s)) v) = _
  rw [rotation_z_phase ω (τ * s) v hv, map_smul]

theorem assisted_cycle (ω : ℝ) {Ω t : ℝ} (ht : Ω * t = 2 * Real.pi)
    (v : Space) (hv : ground Ω 0 v = v) :
    assistedPropagator ω Ω t v = -(dynamicalPhase ω t • v) := by
  rw [ground_zero] at hv
  change frame Ω t (rotation pauliZ (ω * t) v) = _
  rw [rotation_z_phase ω t v hv, frame_cycle ht]
  rfl

/-- Actual scaled evolution with the dynamical phase of the lower level removed. -/
def compensated (ω θ τ s : ℝ) (v : Space) : Space :=
  (dynamicalPhase ω (τ * s))⁻¹ • scaled ω θ τ s v

theorem compensated_norm {ω : ℝ} (hw : 0 < ω) (θ τ s : ℝ) (v : Space) :
    ‖compensated ω θ τ s v‖ = ‖v‖ := by
  rw [compensated, norm_smul, norm_inv, dynamicalPhase_norm, inv_one, one_mul,
    scaled, norm_propagator hw]

theorem compensated_error (ω θ τ s : ℝ) (v : Space) (hv : ground θ 0 v = v) :
    ‖compensated ω θ τ s v - frame θ s v‖ ≤ ‖scaled ω θ τ s - ideal ω θ τ s‖ * ‖v‖ := by
  have he : (dynamicalPhase ω (τ * s))⁻¹ • ideal ω θ τ s v = frame θ s v := by
    rw [ideal_ground ω θ τ s v hv, dynamicalPhase, inv_smul_smul₀ (Complex.exp_ne_zero _)]
  rw [compensated, ← he, ← smul_sub, norm_smul, norm_inv, dynamicalPhase_norm, inv_one, one_mul]
  exact (scaled ω θ τ s - ideal ω θ τ s).le_opNorm v

theorem compensated_limit {ω : ℝ} (hw : 0 < ω) (θ s : ℝ) (v : Space)
    (hv : ground θ 0 v = v) :
    Tendsto (fun τ => compensated ω θ τ s v) atTop (𝓝 (frame θ s v)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hl := (tendsto_comparison hw θ s).norm.mul_const ‖v‖
  rw [norm_zero, zero_mul] at hl
  exact squeeze_zero (fun _ => norm_nonneg _) (fun τ => compensated_error ω θ τ s v hv) hl

/-- Berry holonomy as the adiabatic limit of the unassisted spin evolution. -/
theorem berry_limit {ω : ℝ} (hw : 0 < ω) (v : Space) (hv : zMinus v = v) :
    Tendsto (fun τ => compensated ω (2 * Real.pi) τ 1 v) atTop (𝓝 (-v)) := by
  have h := compensated_limit hw (2 * Real.pi) 1 v (by rw [ground_zero, hv])
  rw [frame_cycle (mul_one (2 * Real.pi))] at h
  exact h

theorem berry_overlap_limit {ω : ℝ} (hw : 0 < ω) (v : Space) (hv : zMinus v = v)
    (hn : ‖v‖ = 1) :
    Tendsto (fun τ => ⟪v, compensated ω (2 * Real.pi) τ 1 v⟫_ℂ) atTop (𝓝 (-1)) := by
  have h : Tendsto (fun τ => ⟪v, compensated ω (2 * Real.pi) τ 1 v⟫_ℂ) atTop (𝓝 ⟪v, -v⟫_ℂ) :=
    tendsto_const_nhds.inner (berry_limit hw v hv)
  rw [inner_neg_right, inner_self_eq_norm_sq_to_K, hn] at h
  simpa using h

end QM.Adiabatic
end
