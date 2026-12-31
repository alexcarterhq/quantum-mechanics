module

public import QM.Hubbard.LocalAction

/-!
# Two-outcome spin measurements on the full CAR space

An empty or doubly occupied site records the negative outcome.
Every run therefore contributes exactly one binary outcome per site,
even for states outside the one-electron-per-site register.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def spinEvent (p : ι) (a : Bell.Setting) (s : Bool) : Observable ι :=
  let P := localSpin p (Bell.event a true)
  if s then P else 1 - P

theorem spinEvent_true (p : ι) (a : Bell.Setting) :
    spinEvent p a true = localSpin p (Bell.event a true) := rfl

theorem spinEvent_false (p : ι) (a : Bell.Setting) :
    spinEvent p a false = onsite p (Bell.event a false) := by
  rw [onsite, ← Bell.event_complete a, map_add]
  change 1 - localSpin p (Bell.event a true) = _
  abel

theorem spinEvent_projection (p : ι) (a : Bell.Setting) (s : Bool) :
    IsStarProjection (spinEvent p a s) := by
  have hp := localSpin_projection p (Bell.event_projection a true)
  cases s
  · exact hp.one_sub
  exact hp

theorem spinEvent_commute {p q : ι} (hpq : p ≠ q) (a c : Bell.Setting) (s u : Bool) :
    Commute (spinEvent p a s) (spinEvent q c u) := by
  have hc := localSpin_commute hpq (Bell.event a true) (Bell.event c true)
  cases s <;> cases u
  · exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right hc)
  · exact (Commute.one_left _).sub_left hc
  · exact (Commute.one_right _).sub_right hc
  exact hc

def spinMeasurement (p : ι) (a : Bell.Setting) : Projective.Family Bool (State ι) where
  event := spinEvent p a
  projection := spinEvent_projection p a
  orthogonal := by
    intro i j hij
    have hp := localSpin_projection p (Bell.event_projection a true)
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hp.one_sub_mul_self
    · exact hp.mul_one_sub_self
    exact (hij rfl).elim
  complete := by rw [Fintype.sum_bool]; simp [spinEvent]

def spinCoincidence (p q : ι) (a c : Bell.Setting) (s u : Bool) : Observable ι :=
  spinEvent p a s * spinEvent q c u

theorem spinCoincidence_projection {p q : ι} (hpq : p ≠ q) (a c : Bell.Setting) (s u : Bool) :
    IsStarProjection (spinCoincidence p q a c s u) :=
  (spinEvent_projection _ _ _).mul (spinEvent_projection _ _ _) (spinEvent_commute hpq _ _ _ _)

theorem spinCoincidence_comm {p q : ι} (hpq : p ≠ q) (a c : Bell.Setting) (s u : Bool) :
    spinCoincidence p q a c s u = spinCoincidence q p c a u s :=
  (spinEvent_commute hpq _ _ _ _).eq

theorem spin_no_signalling {p q : ι} (hpq : p ≠ q) (a c : Bell.Setting)
    (s : Bool) (v : State ι) :
    ∑ u, Projective.weight (spinCoincidence p q a c s u) v =
      Projective.weight (spinEvent p a s) v :=
  (spinMeasurement q c).total_probability (fun u => spinEvent_commute hpq.symm c a u s) v

theorem spin_weights_sum {p q : ι} (hpq : p ≠ q) (a c : Bell.Setting)
    (v : State ι) :
    ∑ s, ∑ u, Projective.weight (spinCoincidence p q a c s u) v = ‖v‖ ^ 2 := by
  simp_rw [spin_no_signalling hpq]
  exact (spinMeasurement p a).weights_sum v

end QM.Hubbard
end
