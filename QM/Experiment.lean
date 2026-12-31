module

public import QM.Dynamics
public import QM.Measurement
public import QM.Spin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# From a Hamiltonian and preparation to observable probabilities

A fresh spin in the positive Z eigenstate evolves with H = ħωX/2. One
detector measures negative Z and the other positive Y. The probabilities
below refer to separate preparations except where a preceding measurement
is explicitly specified. Reversing the angular frequency distinguishes the
relative phase even though the Z populations agree.
-/

@[expose] public section
noncomputable section
namespace QM.Experiment

open Spin Measurement ProbabilisticTheory QuantumMechanics
open scoped InnerProductSpace

variable (h : Hbar) (ω t : ℝ)

/-- Time evolution specified purely by the Hamiltonian and the initial vector. -/
def ket : Space := Bounded.evolve h (hamiltonian h.val ω) t initial

theorem ket_eq : ket h ω t = psi ω t :=
  Bounded.evolve_eq_of_solution h (hamiltonian h.val ω) initial
    (ψ := psi ω) (fun s => hasDerivAt_psi h.val ω s h.2) (psi_zero ω) t

theorem unique_history :
    ∃! f, Bounded.IsSolution h (hamiltonian h.val ω) f ∧ f 0 = initial :=
  Bounded.existsUnique_solution h (hamiltonian h.val ω) initial

theorem equation :
    (Complex.I * (h.val : ℂ)) • deriv (ket h ω) t =
      hamiltonian h.val ω (ket h ω t) :=
  Bounded.schrodinger h _ (Bounded.evolve_solves h _ initial) t

theorem ket_unit : ‖ket h ω t‖ = 1 := by
  rw [ket, Bounded.norm_evolve _ _ (isSelfAdjoint_hamiltonian _ _), norm_initial]

/-- The density operator before either detector is read. -/
def preparation : DensityOperator Space := ketDensity (ket h ω t) (ket_unit h ω t)

/-- Detector probabilities are specified by the state and the event operator. -/
def click {P : Op} (hp : IsStarProjection P) : ℝ :=
  born (preparation h ω t).toState (Effect.ofProjection hp)

theorem click_eq {P : Op} (hp : IsStarProjection P) :
    click h ω t hp = prob P (psi ω t) := by
  rw [click, preparation, ketDensity_toState, born_projection hp (ket h ω t) (ket_unit h ω t), ket_eq]
  rfl

theorem predictions :
    click h ω t isStarProjection_zMinus = Real.sin (ω * t / 2) ^ 2 ∧
    click h ω t isStarProjection_yPlus = (1 - Real.sin (ω * t)) / 2 := by
  rw [click_eq, click_eq]
  exact ⟨prob_zMinus_psi ω t, prob_yPlus_psi ω t⟩

theorem trace_predictions :
    ((preparation h ω t).val.mulRight zMinus).trace.re = Real.sin (ω * t / 2) ^ 2 ∧
    ((preparation h ω t).val.mulRight yPlus).trace.re = (1 - Real.sin (ω * t)) / 2 := by
  simpa only [click, born_density, Effect.coe_ofProjection] using predictions h ω t

/-- The populations fail to detect a sign error in the dynamical phase. -/
theorem direction_test (ht : ω * t = Real.pi / 2) :
    click h ω t isStarProjection_zMinus = 1 / 2 ∧
    click h (-ω) t isStarProjection_zMinus = 1 / 2 ∧
    click h ω t isStarProjection_yPlus = 0 ∧
    click h (-ω) t isStarProjection_yPlus = 1 := by
  simp only [click_eq]
  have hf := quarter_turn ω t ht
  have hr := reverse_quarter_turn ω t ht
  exact ⟨hf.1, hr.1, hf.2, hr.2⟩

/-- Conditional and joint probabilities distinguish the ordered experiment. -/
theorem ordered_test (ht : ω * t = Real.pi / 2) :
    Projective.weight yPlus (zMinus (ket h ω t)) = 1 / 4 ∧
      ∃ hz : 0 < Projective.weight zMinus (ket h ω t),
        Projective.weight yPlus (Projective.select zMinus (ket h ω t) hz) = 1 / 2 := by
  rw [ket_eq]
  exact quarter_turn_sequential ω t ht

theorem joint_positive_z (x : Space) :
    Projective.weight yPlus ((1 - zMinus) x) = Projective.weight (1 - zMinus) x / 2 := by
  let v := (1 - zMinus) x
  have hv : v 1 = 0 := by simp [v]
  change prob yPlus v = ‖v‖ ^ 2 / 2
  rw [prob, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq v, Fin.sum_univ_two,
    Fin.sum_univ_two, yPlus_zero, yPlus_one, hv]
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp; ring

/-- When the Z reading is discarded, both branches contribute to the Y test. -/
theorem y_after_unread_z (x : Space) (hx : ‖x‖ = 1) :
    Projective.weight yPlus (zMinus x) +
      Projective.weight yPlus ((1 - zMinus) x) = 1 / 2 := by
  have hn := Projective.weight_add_complement isStarProjection_zMinus x
  have hm : Projective.weight yPlus (zMinus x) = Projective.weight zMinus x / 2 :=
    joint_zMinus_yPlus x
  rw [hm, joint_positive_z, ← add_div, hn, hx, one_pow]

/-- Failure of non-disturbance proves that the event projections do not commute. -/
theorem incompatible : ¬ Commute zMinus yPlus := by
  intro hc
  have hy : Projective.weight yPlus (psi 1 (Real.pi / 2)) = 0 :=
    (quarter_turn 1 _ (one_mul _)).2
  have h := Projective.nondisturbance isStarProjection_zMinus hc (psi 1 (Real.pi / 2))
  rw [y_after_unread_z _ (norm_psi _ _), hy] at h
  norm_num at h

end QM.Experiment
