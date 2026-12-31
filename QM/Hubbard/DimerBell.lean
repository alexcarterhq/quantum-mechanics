module

public import QM.Hubbard.DimerPreparation
public import QM.Hubbard.LocalMeasurement

/-!
# A CHSH test prepared and measured in a Fermi–Hubbard dimer

The state is produced by the microscopic time evolution and two local
unitaries. The measured events use the CAR spin operators at each site.
There is no postselection on the electron configurations.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

namespace Dimer

open QM.BoseHubbard.Dimer (b b_sq b_norm_sq conj_b)

open scoped Kronecker
local notation "jointOp" => Matrix.toEuclideanCLM (n := Bell.BasisIndex) (𝕜 := ℂ)

theorem left_readout (a : Bell.Setting) (s : Bool) (v : Bell.Space) :
    spinEvent (0 : Site) a s (register v) =
      register (jointOp (Bell.event a s ⊗ₖ (1 : Bell.Local)) v) := by
  cases s
  · rw [spinEvent_false, left_onsite]
  rw [spinEvent_true, left_register]

theorem right_readout (a : Bell.Setting) (s : Bool) (v : Bell.Space) :
    spinEvent (1 : Site) a s (register v) =
      register (jointOp ((1 : Bell.Local) ⊗ₖ Bell.event a s) v) := by
  cases s
  · rw [spinEvent_false, right_onsite]
  rw [spinEvent_true, right_register]

def jointEvent (a c : Bell.Setting) (s u : Bool) : Observable Site :=
  spinCoincidence (0 : Site) 1 a c s u

theorem jointEvent_projection (a c : Bell.Setting) (s u : Bool) :
    IsStarProjection (jointEvent a c s u) :=
  spinCoincidence_projection (by decide : (0 : Site) ≠ 1) a c s u

theorem jointEvent_register (a c : Bell.Setting) (s u : Bool) (v : Bell.Space) :
    jointEvent a c s u (register v) =
      register (jointOp (Bell.event a s ⊗ₖ Bell.event c u) v) := by
  rw [jointEvent, spinCoincidence, mul_apply_eq_comp, right_readout, left_readout,
    ← mul_apply_eq_comp, ← map_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul]

def clicks (h : Hbar) (ε : ℝ) (a c : Bell.Setting) (s u : Bool) : ℝ :=
  Projective.weight (jointEvent a c s u) (prepare h ε (e 2))

theorem clicks_normalized (h : Hbar) (ε : ℝ) (a c : Bell.Setting) :
    ∑ s, ∑ u, clicks h ε a c s u = 1 := by
  unfold clicks jointEvent
  rw [spin_weights_sum (by decide : (0 : Site) ≠ 1), prepare_norm, one_pow]

theorem clicks_eq (h : Hbar) {ε : ℝ} (hε : 0 < ε) (a c : Bell.Setting) :
    clicks h ε a c = Bell.joint a c := by
  funext s u
  rw [clicks, Projective.weight, prepare_phi h hε, jointEvent_register, register_norm,
    Bell.joint_born]

theorem joint_probability (h : Hbar) {ε : ℝ} (hε : 0 < ε)
    (a c : Bell.Setting) (s u : Bool) :
    clicks h ε a c s u =
      (1 + Bell.sign s * Bell.sign u * (a.x*c.x + a.z*c.z)) / 4 := by
  rw [clicks_eq h hε, Bell.joint_eq, Bell.correlation_eq]

theorem unbiased (h : Hbar) {ε : ℝ} (hε : 0 < ε)
    (a c : Bell.Setting) (s : Bool) :
    clicks h ε a c s false + clicks h ε a c s true = 1 / 2 ∧
    clicks h ε a c false s + clicks h ε a c true s = 1 / 2 := by
  rw [clicks_eq h hε]
  exact ⟨Bell.alice_marginal a c s, Bell.bob_marginal a c s⟩

def readout (h : Hbar) (ε : ℝ) (i j : Bool) : ℝ :=
  Bell.productAverage (clicks h ε (Bell.alice i) (Bell.bob j))

theorem readout_eq (h : Hbar) {ε : ℝ} (hε : 0 < ε) :
    readout h ε = Bell.experiment := by
  funext i j
  rw [readout, clicks_eq h hε, ← Bell.correlation_from_joint, Bell.experiment]

theorem chsh_exact (h : Hbar) {ε : ℝ} (hε : 0 < ε) :
    Bell.chsh (readout h ε) = 2 * Real.sqrt 2 := by
  rw [readout_eq h hε, Bell.chsh_exact]

theorem chsh_violation (h : Hbar) {ε : ℝ} (hε : 0 < ε) :
    2 < Bell.chsh (readout h ε) := by
  rw [readout_eq h hε]
  exact Bell.chsh_violation

open MeasureTheory

theorem no_local_model (h : Hbar) {ε : ℝ} (hε : 0 < ε)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a c : Bool → Ω → ℝ)
    (hma : ∀ i, Measurable (a i)) (hmc : ∀ j, Measurable (c j))
    (ha : ∀ i l, |a i l| ≤ 1) (hc : ∀ j l, |c j l| ≤ 1) :
    Bell.classicalCorrelation μ a c ≠ readout h ε := by
  rw [readout_eq h hε]
  exact Bell.no_local_model μ a c hma hmc ha hc

end Dimer

end QM.Hubbard
end
