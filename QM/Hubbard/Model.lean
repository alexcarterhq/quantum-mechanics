module

public import QM.Hubbard.Local

/-!
# The finite-site Fermi–Hubbard Hamiltonian

List each undirected bond once. The term for a bond includes both
orientations and both spins. The coupling can be different on every
bond. The optional chemical potential has energy units, as do the
hoppings and on-site repulsion.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

abbrev Bonds (ι : Type*) := Finset (ι × ι)
abbrev Couplings (ι : Type*) := ι × ι → ℝ

section Operators
variable {M : Type*} [Fintype M]

theorem mul_scale (P Q : Op M) (z : ℂ) : P * (z • Q) = z • (P * Q) :=
  ContinuousLinearMap.ext fun x => map_smul P z (Q x)

theorem scale_mul (P Q : Op M) (z : ℂ) : (z • P) * Q = z • (P * Q) :=
  ContinuousLinearMap.ext fun _ => rfl

theorem commute_scale {P Q : Op M} (h : Commute P Q) (z : ℂ) : Commute P (z • Q) := by
  change P * (z • Q) = (z • Q) * P
  rw [mul_scale, scale_mul, h.eq]

theorem adjoint_add (P Q : Op M) : star (P + Q) = star P + star Q := by
  rw [ContinuousLinearMap.star_eq_adjoint, map_add, ← ContinuousLinearMap.star_eq_adjoint,
    ← ContinuousLinearMap.star_eq_adjoint]

theorem adjoint_sub (P Q : Op M) : star (P - Q) = star P - star Q := by
  rw [ContinuousLinearMap.star_eq_adjoint, map_sub, ← ContinuousLinearMap.star_eq_adjoint,
    ← ContinuousLinearMap.star_eq_adjoint]

theorem adjoint_sum {K : Type*} (s : Finset K) (F : K → Op M) :
    star (∑ i ∈ s, F i) = ∑ i ∈ s, star (F i) := by
  rw [ContinuousLinearMap.star_eq_adjoint, map_sum]
  exact Finset.sum_congr rfl fun _ _ => (ContinuousLinearMap.star_eq_adjoint _).symm

end Operators

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

def bond (p q : ι) : Observable ι :=
  hopping (up p) (up q) + hopping (down p) (down q)

theorem bond_comm (p q : ι) : bond p q = bond q p := by
  rw [bond, hopping_comm, hopping_comm (down p), bond]

theorem bond_selfAdjoint (p q : ι) : IsSelfAdjoint (bond p q) :=
  by rw [isSelfAdjoint_iff, bond, adjoint_add, (hopping_selfAdjoint _ _).star_eq,
    (hopping_selfAdjoint _ _).star_eq]

theorem number_bond (p q : ι) : Commute (number (Mode ι)) (bond p q) :=
  (number_hopping _ _).add_right (number_hopping _ _)

variable (G : Bonds ι) (t : Couplings ι) (U μ : ℝ)

def kinetic : Observable ι := ∑ e ∈ G, (-(t e : ℂ)) • bond e.1 e.2

def hamiltonian : Observable ι := kinetic G t + (U : ℂ) • interaction ι

def grand : Observable ι := hamiltonian G t U - (μ : ℂ) • number (Mode ι)

/-- Standard uniform hopping, with the minus sign in the Hamiltonian. -/
theorem uniform (J : ℝ) :
    hamiltonian G (fun _ => J) U = (-(J : ℂ)) • (∑ e ∈ G, bond e.1 e.2) +
      (U : ℂ) • ∑ p : ι, occupation (up p) * occupation (down p) := by
  rw [hamiltonian, kinetic, Finset.smul_sum]
  rfl

theorem kinetic_selfAdjoint : IsSelfAdjoint (kinetic G t) := by
  rw [isSelfAdjoint_iff, kinetic, adjoint_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [star_smul, (bond_selfAdjoint _ _).star_eq, star_neg, Complex.star_def, Complex.conj_ofReal]

theorem selfAdjoint : IsSelfAdjoint (hamiltonian G t U) :=
  by rw [isSelfAdjoint_iff, hamiltonian, adjoint_add, (kinetic_selfAdjoint G t).star_eq,
    star_smul, Complex.star_def, Complex.conj_ofReal, (interaction_selfAdjoint ι).star_eq]

theorem grand_selfAdjoint : IsSelfAdjoint (grand G t U μ) :=
  by rw [isSelfAdjoint_iff, grand, adjoint_sub, (selfAdjoint G t U).star_eq, star_smul,
    Complex.star_def, Complex.conj_ofReal, (number_selfAdjoint _).star_eq]

theorem number_kinetic : Commute (number (Mode ι)) (kinetic G t) :=
  Commute.sum_right _ _ _ fun _ _ => commute_scale (number_bond _ _) _

theorem number_conserved : Commute (number (Mode ι)) (hamiltonian G t U) :=
  (number_kinetic G t).add_right (commute_scale (number_interaction ι) _)

theorem number_grand : Commute (number (Mode ι)) (grand G t U μ) :=
  (number_conserved G t U).sub_right (commute_scale (Commute.refl _) _)

theorem sector_invariant (k : Count (Mode ι)) {x : State ι} (hx : x ∈ sectorSpace k) :
    hamiltonian G t U x ∈ sectorSpace k := by
  rw [mem_sectorSpace] at hx ⊢
  change (sector k * hamiltonian G t U) x = _
  rw [(commute_sector (number_conserved G t U) k).eq, mul_apply_eq_comp, hx]

/-- Conservation of every counting probability, including for
superpositions with indefinite particle number. -/
theorem sector_probability (h : Hbar) (k : Count (Mode ι)) (x : State ι) (s : ℝ) :
    Projective.weight (sector k) (Bounded.evolve h (hamiltonian G t U) s x) =
      Projective.weight (sector k) x :=
  sector_probability_conserved h _ (selfAdjoint G t U) (number_conserved G t U) k x s

theorem grand_sector_probability (h : Hbar) (k : Count (Mode ι)) (x : State ι) (s : ℝ) :
    Projective.weight (sector k) (Bounded.evolve h (grand G t U μ) s x) =
      Projective.weight (sector k) x :=
  sector_probability_conserved h _ (grand_selfAdjoint G t U μ) (number_grand G t U μ) k x s

theorem onsite_mean (x : State ι) :
    ⟪x, hamiltonian G t U x⟫_ℂ = ⟪x, kinetic G t x⟫_ℂ +
      (U : ℂ) * ((∑ p, Projective.weight (doublon p) x : ℝ) : ℂ) := by
  rw [hamiltonian, add_apply, smul_apply, inner_add_right, inner_smul_right, interaction_mean]

@[simp] theorem kinetic_vacuum : kinetic G t (vacuum (Mode ι)) = 0 := by
  simp [kinetic, _root_.sum_apply, smul_apply, bond, hopping, add_apply, transfer,
    mul_apply_eq_comp]

@[simp] theorem hamiltonian_vacuum : hamiltonian G t U (vacuum (Mode ι)) = 0 := by
  simp [hamiltonian, add_apply, smul_apply]

@[simp] theorem grand_vacuum : grand G t U μ (vacuum (Mode ι)) = 0 := by
  have hn : number (Mode ι) (vacuum (Mode ι)) = 0 := by simp [vacuum, number_ket]
  simp [grand, sub_apply, smul_apply, hn]

@[simp] theorem free : hamiltonian G t 0 = kinetic G t := by
  apply ContinuousLinearMap.ext
  intro x
  simp [hamiltonian, add_apply, smul_apply]

@[simp] theorem atomic : hamiltonian (∅ : Bonds ι) t U = (U : ℂ) • interaction ι := by
  simp [hamiltonian, kinetic]

theorem no_double_occupation {s : Finset (Mode ι)} (hs : ∀ p, up p ∈ s → down p ∉ s) :
    hamiltonian G t U (ket s) = kinetic G t (ket s) := by
  rw [hamiltonian, add_apply, smul_apply, interaction_empty hs, smul_zero, add_zero]

theorem one_particle (i : Mode ι) :
    hamiltonian G t U (ket {i}) = kinetic G t (ket {i}) := by
  rw [hamiltonian, add_apply, smul_apply, interaction_singleton, smul_zero, add_zero]

end QM.Hubbard
end
