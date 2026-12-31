module

public import QM.Adiabatic.Evolution

/-!
# A differentiable family of projections

Differentiating P² = P gives the off-diagonal identity for P′.
The commutator [P′,P] is the unique off-diagonal generator inducing
that derivative. Neither the algebraic identity nor this uniqueness
requires finite dimensionality.
-/

@[expose] public section
noncomputable section
namespace QM.Adiabatic

section Algebra

variable {A : Type*} [Ring A] {P D G : A}

theorem sandwich_zero (hP : P * P = P) (hD : D * P + P * D = D) :
    P * D * P = 0 := by
  have h := congrArg (P * ·) hD
  rw [mul_add, ← mul_assoc, ← mul_assoc P P, hP, add_eq_right] at h
  exact h

theorem off_diagonal (hP : P * P = P) (hD : D * P + P * D = D) :
    P * D * (1 - P) + (1 - P) * D * P = D := by
  rw [mul_sub, mul_one, sandwich_zero hP hD, sub_zero, sub_mul, one_mul, sub_mul,
    sandwich_zero hP hD, sub_zero, add_comm, hD]

theorem commutator_twice (hP : P * P = P) (hD : D * P + P * D = D) :
    (D * P - P * D) * P - P * (D * P - P * D) = D := by
  rw [sub_mul, sandwich_zero hP hD, sub_zero, mul_sub, ← mul_assoc P D,
    sandwich_zero hP hD, zero_sub, sub_neg_eq_add, mul_assoc, ← mul_assoc P P,
    hP, hD]

end Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {P : ℝ → A} {t : ℝ}

def connection (P : ℝ → A) (t : ℝ) : A :=
  deriv P t * P t - P t * deriv P t

theorem projection_derivative (hp : ∀ u, P u * P u = P u) (hd : DifferentiableAt ℝ P t) :
    deriv P t * P t + P t * deriv P t = deriv P t := by
  have h := hd.hasDerivAt.mul hd.hasDerivAt
  rw [show P * P = P from funext hp] at h
  exact h.deriv.symm

theorem projection_off_diagonal (hp : ∀ u, P u * P u = P u) (hd : DifferentiableAt ℝ P t) :
    P t * deriv P t * (1 - P t) + (1 - P t) * deriv P t * P t = deriv P t :=
  off_diagonal (hp t) (projection_derivative hp hd)

theorem connection_commutator (hp : ∀ u, P u * P u = P u) (hd : DifferentiableAt ℝ P t) :
    connection P t * P t - P t * connection P t = deriv P t :=
  commutator_twice (hp t) (projection_derivative hp hd)

theorem connection_off_diagonal (hp : ∀ u, P u * P u = P u) (t : ℝ) :
    connection P t * P t + P t * connection P t = connection P t := by
  rw [connection, sub_mul, mul_sub, mul_assoc, hp, ← mul_assoc (P t) (P t),
    hp, ← mul_assoc (P t), sub_add_sub_cancel]

theorem connection_unique (hp : P t * P t = P t) {G : A} (hg : G * P t + P t * G = G)
    (hd : deriv P t = G * P t - P t * G) : connection P t = G := by
  rw [connection, hd, commutator_twice hp hg]

end QM.Adiabatic
end
