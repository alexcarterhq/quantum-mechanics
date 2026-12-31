module

public import PhyslibAlpha.QuantumMechanics.AngularMomentum.Addition
public import QM.AngularMomentum.Standard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Joint spectrum for addition of two angular momenta

The Clebsch–Gordan strings diagonalize both total J² and total Jz.
A nonzero coordinate of a simultaneous eigenvector proves that the list is
exhaustive. The product of two trivial representations is handled explicitly.
-/

@[expose] public section
noncomputable section
namespace QM.AngularMomentum

open PhyslibAlpha.Sl2
open StandardSl2Module AngularMomentumRepresentation
open scoped TensorProduct

abbrev Pair (m n : ℕ) := StandardSl2Module ℂ m ⊗[ℂ] StandardSl2Module ℂ n

variable {m n : ℕ}

/-- The string label k selects spin (m+n−2k)/2. -/
def twiceTotal (i : StringIndex m n) : ℕ := m + n - 2 * i.1.val

def totalMagnetic (i : StringIndex m n) : ℝ := magnetic (n := twiceTotal i) i.2

/-- A simultaneous eigenpair must have a common nonzero eigenvector. -/
def JointValue (m n : ℕ) (q z : ℂ) : Prop :=
  ∃ x : Pair m n, x ≠ 0 ∧ (coupled m n).Jsq x = q • x ∧ (coupled m n).Jz x = z • x

theorem coupled_basis_Jsq (h : 0 < m + n) (i : StringIndex m n) :
    (coupled m n).Jsq (tensorStringBasis h i) =
      (casimir (twiceTotal i) : ℂ) • tensorStringBasis h i := by
  rw [tensorStringBasis_apply, Jsq_coupled_stringVec h i.le_left i.le_right]
  simp [casimir, spin, twiceTotal]

theorem coupled_basis_Jz (h : 0 < m + n) (i : StringIndex m n) :
    (coupled m n).Jz (tensorStringBasis h i) =
      (totalMagnetic i : ℂ) • tensorStringBasis h i := by
  rw [tensorStringBasis_apply, Jz_coupled_stringVec h i.le_left i.le_right]
  simp [totalMagnetic, magnetic, spin, twiceTotal]

private theorem value_at_coordinate {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis ι ℂ V) (A : Module.End ℂ V) (e : ι → ℂ)
    (hA : ∀ j, A (b j) = e j • b j) {x : V} {z : ℂ}
    (hx : A x = z • x) (i : ι) (hi : b.coord i x ≠ 0) : z = e i := by
  classical
  have hm : (b.coord i).comp A = e i • b.coord i := by
    apply b.ext
    intro j
    rw [LinearMap.comp_apply, hA, map_smul, LinearMap.smul_apply]
    by_cases h : j = i
    · subst j
      rfl
    · simp [Module.Basis.coord_apply, Ne.symm h]
  have he : b.coord i (A x) = e i • b.coord i x := DFunLike.congr_fun hm x
  rw [hx, map_smul, smul_eq_mul, smul_eq_mul] at he
  exact mul_right_cancel₀ hi he

private theorem nonzero_coordinate {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis ι ℂ V) {x : V} (hx : x ≠ 0) : ∃ i, b.coord i x ≠ 0 := by
  by_contra! he
  apply hx
  apply b.repr.injective
  rw [map_zero]
  exact Finsupp.ext fun i => he i

private theorem spectrum_of_pos (h : 0 < m + n) (q z : ℂ) :
    JointValue m n q z ↔ ∃ i : StringIndex m n,
      q = (casimir (twiceTotal i) : ℂ) ∧ z = (totalMagnetic i : ℂ) := by
  let b := tensorStringBasis (K := ℂ) h
  constructor
  · rintro ⟨x, hx, hq, hz⟩
    obtain ⟨i, hi⟩ := nonzero_coordinate b hx
    exact ⟨i,
      value_at_coordinate b _ (fun j => (casimir (twiceTotal j) : ℂ))
        (coupled_basis_Jsq h) hq i hi,
      value_at_coordinate b _ (fun j => (totalMagnetic j : ℂ))
        (coupled_basis_Jz h) hz i hi⟩
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨b i, b.ne_zero i, coupled_basis_Jsq h i, coupled_basis_Jz h i⟩

theorem zero_pair_action : (coupled 0 0).Jsq = 0 ∧ (coupled 0 0).Jz = 0 := by
  have hz : (standard 0).Jz = 0 := by
    apply LinearMap.ext
    intro x
    funext i
    simp [standard_Jz, ρH]
  have he : (coupled 0 0).Jz = 0 := by
    change diagEnd (standard 0).Jz (standard 0).Jz = 0
    rw [hz]
    apply TensorProduct.ext'
    intro x y
    simp [diagEnd_tmul]
  exact ⟨(coupled 0 0).Jsq_eq_zero_of_Jz_eq_zero he, he⟩

theorem zero_pair_spectrum (q z : ℂ) : JointValue 0 0 q z ↔ q = 0 ∧ z = 0 := by
  obtain ⟨hq, hz⟩ := zero_pair_action
  constructor
  · rintro ⟨x, hx, h₁, h₂⟩
    rw [hq, LinearMap.zero_apply] at h₁
    rw [hz, LinearMap.zero_apply] at h₂
    exact ⟨(smul_eq_zero.mp h₁.symm).resolve_right hx, (smul_eq_zero.mp h₂.symm).resolve_right hx⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨vNat 0 0 ⊗ₜ[ℂ] vNat 0 0, ?_, by simp [hq], by simp [hz]⟩
    intro he
    have h := congrArg (tensorCoord (K := ℂ) 0 0 0 0) he
    simp [tensorCoord_tmul, vNat_apply] at h

/-- The full list of simultaneous total-spin and magnetic eigenvalues. -/
theorem joint_spectrum (m n : ℕ) (q z : ℂ) :
    JointValue m n q z ↔ ∃ i : StringIndex m n,
      q = (casimir (twiceTotal i) : ℂ) ∧ z = (totalMagnetic i : ℂ) := by
  by_cases h : 0 < m + n
  · exact spectrum_of_pos h q z
  obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
  rw [zero_pair_spectrum]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨0, 0⟩, by norm_num [twiceTotal, casimir, spin, totalMagnetic, magnetic]⟩
  · rintro ⟨i, rfl, rfl⟩
    have h₂ : i.2.val = 0 := by
      have hi := i.2.isLt
      omega
    simp [twiceTotal, casimir, spin, totalMagnetic, magnetic, h₂]

/-- The total-spin channels run from j₁+j₂ down to |j₁−j₂| in unit steps. -/
theorem total_channels (m n : ℕ) (q : ℂ) :
    (∃ z, JointValue m n q z) ↔
      ∃ k : Fin (min m n + 1), q = (casimir (m + n - 2 * k.val) : ℂ) := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨i, hi, _⟩ := (joint_spectrum m n q z).mp hz
    exact ⟨i.1, hi⟩
  · rintro ⟨k, rfl⟩
    let i : StringIndex m n := ⟨k, 0⟩
    exact ⟨(totalMagnetic i : ℂ), (joint_spectrum _ _ _ _).mpr ⟨i, rfl, rfl⟩⟩

/-- Coupling two spin halves leaves only the triplet J²=2 and the singlet J²=0. -/
theorem two_halves_channels (q : ℂ) :
    (∃ z, JointValue 1 1 q z) ↔ q = 2 ∨ q = 0 := by
  rw [total_channels]
  constructor
  · rintro ⟨k, rfl⟩
    change Fin 2 at k
    fin_cases k <;> norm_num [casimir, spin]
  · rintro (rfl | rfl)
    · exact ⟨0, by norm_num [casimir, spin]⟩
    · exact ⟨1, by norm_num [casimir, spin]⟩

/-! ## Scalar products and spin–orbit splitting -/

/-- Cartesian contraction J₁·J₂ on distinct tensor factors. -/
def spinDot (m n : ℕ) : Module.End ℂ (Pair m n) :=
  TensorProduct.map (standard m).Jx (standard n).Jx +
  TensorProduct.map (standard m).Jy (standard n).Jy +
  TensorProduct.map (standard m).Jz (standard n).Jz

private theorem diagonal_square (A : Module.End ℂ (StandardSl2Module ℂ m))
    (B : Module.End ℂ (StandardSl2Module ℂ n)) :
    diagEnd A B * diagEnd A B =
      diagEnd (A * A) (B * B) + (2 : ℂ) • TensorProduct.map A B := by
  apply TensorProduct.ext'
  intro x y
  simp only [mul_apply_eq_comp, diagEnd_tmul, map_add, LinearMap.add_apply,
    TensorProduct.map_tmul, two_smul]
  abel

/-- Expand the square of the sum, including the two cross terms. -/
theorem coupled_Jsq_dot (m n : ℕ) :
    (coupled m n).Jsq = ((casimir m : ℂ) + (casimir n : ℂ)) •
      (1 : Module.End ℂ (Pair m n)) + (2 : ℂ) • spinDot m n := by
  have hd : diagEnd (standard m).Jsq (standard n).Jsq =
      ((casimir m : ℂ) + (casimir n : ℂ)) • (1 : Module.End ℂ (Pair m n)) := by
    rw [standard_Jsq_scalar, standard_Jsq_scalar]
    apply TensorProduct.ext'
    intro x y
    simp only [diagEnd_tmul, LinearMap.smul_apply, one_apply_eq_self,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul, add_smul, LinearMap.add_apply]
  rw [← hd]
  simp only [Jsq, coupled, tensor, diagonal_square, spinDot, diagEnd_add, smul_add]
  abel

def dotValue (m n p : ℕ) : ℝ := (casimir p - casimir m - casimir n) / 2

theorem spinDot_basis (h : 0 < m + n) (i : StringIndex m n) :
    spinDot m n (tensorStringBasis h i) =
      (dotValue m n (twiceTotal i) : ℂ) • tensorStringBasis h i := by
  have he := coupled_basis_Jsq h i
  rw [coupled_Jsq_dot, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    LinearMap.smul_apply] at he
  apply (smul_right_inj (two_ne_zero : (2 : ℂ) ≠ 0)).mp
  rw [smul_smul]
  have hc : 2 * (dotValue m n (twiceTotal i) : ℂ) =
      (casimir (twiceTotal i) : ℂ) - ((casimir m : ℂ) + (casimir n : ℂ)) := by
    simp [dotValue]
    ring
  rw [hc, sub_smul, eq_sub_iff_add_eq, add_comm]
  exact he

theorem spinDot_spectrum (h : 0 < m + n) (e : ℂ) :
    (∃ x : Pair m n, x ≠ 0 ∧ spinDot m n x = e • x) ↔
      ∃ k : Fin (min m n + 1), e = (dotValue m n (m + n - 2 * k.val) : ℂ) := by
  let b := tensorStringBasis (K := ℂ) h
  constructor
  · rintro ⟨x, hx, he⟩
    obtain ⟨i, hi⟩ := nonzero_coordinate b hx
    exact ⟨i.1, value_at_coordinate b _ (fun j => (dotValue m n (twiceTotal j) : ℂ))
      (spinDot_basis h) he i hi⟩
  · rintro ⟨k, rfl⟩
    let i : StringIndex m n := ⟨k, 0⟩
    exact ⟨b i, b.ne_zero i, spinDot_basis h i⟩

/-- For orbital angular momentum ℓ and spin 1/2 the lower channel is absent at ℓ = 0. -/
theorem spin_orbit_spectrum (l : ℕ) (e : ℂ) :
    (∃ x : Pair (2 * l) 1, x ≠ 0 ∧ spinDot (2 * l) 1 x = e • x) ↔
      e = (l : ℂ) / 2 ∨ (0 < l ∧ e = -((l : ℂ) + 1) / 2) := by
  rw [spinDot_spectrum (show 0 < 2 * l + 1 by omega)]
  have h₀ : (dotValue (2 * l) 1 (2 * l + 1 - 2 * 0) : ℂ) = (l : ℂ) / 2 := by
    simp [dotValue, casimir, spin]
    ring
  have h₁ (hl : 0 < l) :
      (dotValue (2 * l) 1 (2 * l + 1 - 2 * 1) : ℂ) = -((l : ℂ) + 1) / 2 := by
    unfold dotValue casimir spin
    rw [Nat.cast_sub (by omega : 2 * 1 ≤ 2 * l + 1)]
    push_cast
    ring
  constructor
  · rintro ⟨k, rfl⟩
    have hk := k.isLt
    rcases (show k.val = 0 ∨ k.val = 1 by omega) with hz | ho
    · rw [hz]
      exact Or.inl h₀
    · rw [ho]
      exact Or.inr ⟨by omega, h₁ (by omega)⟩
  · rintro (rfl | ⟨hl, rfl⟩)
    · exact ⟨0, h₀.symm⟩
    · exact ⟨⟨1, by omega⟩, (h₁ hl).symm⟩

theorem p_orbital_spectrum (e : ℂ) :
    (∃ x : Pair 2 1, x ≠ 0 ∧ spinDot 2 1 x = e • x) ↔ e = 1 / 2 ∨ e = -1 := by
  have h := spin_orbit_spectrum 1 e
  norm_num at h
  exact h

end QM.AngularMomentum
end
