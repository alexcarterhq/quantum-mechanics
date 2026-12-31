module

public import QM.Fermion.Number

/-!
# Creation and annihilation of a one-particle orbital

An orbital u has one complex amplitude uᵢ at each site. Creation depends
linearly and annihilation conjugate-linearly on u. The mixed relation has
the orbital overlap in place of the mode Kronecker delta.
-/

@[expose] public section
noncomputable section
namespace QM.Fermion

open scoped InnerProductSpace ComplexConjugate

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

def creator (u : ι → ℂ) : Op ι := ∑ i, u i • create i

def annihilator (u : ι → ℂ) : Op ι := ∑ i, conj (u i) • annihilate i

theorem creator_apply (u : ι → ℂ) (ψ : Space ι) :
    creator u ψ = ∑ i, u i • create i ψ := by
  rw [creator, _root_.sum_apply]
  rfl

theorem annihilator_apply (u : ι → ℂ) (ψ : Space ι) :
    annihilator u ψ = ∑ i, conj (u i) • annihilate i ψ := by
  rw [annihilator, _root_.sum_apply]
  rfl

theorem creator_pairing (u : ι → ℂ) (ψ φ : Space ι) :
    ⟪creator u ψ, φ⟫_ℂ = ⟪ψ, annihilator u φ⟫_ℂ := by
  rw [creator_apply, annihilator_apply, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_left, inner_smul_right, adjoint_pairing]

theorem creator_adjoint (u : ι → ℂ) : star (creator u) = annihilator u := by
  apply ContinuousLinearMap.ext
  intro ψ
  apply ext_inner_left ℂ
  intro φ
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    creator_pairing]

@[simp] theorem annihilator_vacuum (u : ι → ℂ) : annihilator u (vacuum ι) = 0 := by
  simp [annihilator_apply]

theorem creator_single (i : ι) : creator (Pi.single i 1) = create i := by
  rw [creator, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji]
    exact zero_smul ℂ (create j)
  · exact fun h => (h (Finset.mem_univ i)).elim

theorem creator_vacuum (u : ι → ℂ) : creator u (vacuum ι) = ∑ i, u i • ket {i} := by
  simp [creator_apply]

theorem mode_orbital_car (i : ι) (v : ι → ℂ) (ψ : Space ι) :
    annihilate i (creator v ψ) + creator v (annihilate i ψ) = v i • ψ := by
  rw [creator_apply, creator_apply, map_sum, ← Finset.sum_add_distrib,
    Finset.sum_eq_single i]
  · rw [map_smul, ← smul_add]
    have he : annihilate i (create i ψ) + create i (annihilate i ψ) = ψ := by
      change (annihilate i * create i + create i * annihilate i) ψ = _
      rw [car_mixed, ite_eq_left rfl]
      rfl
    rw [he]
  · intro j _ hji
    rw [map_smul, ← smul_add]
    have he : annihilate i (create j ψ) + create j (annihilate i ψ) = 0 := by
      change (annihilate i * create j + create j * annihilate i) ψ = 0
      rw [car_mixed, ite_eq_right (Ne.symm hji)]
      rfl
    rw [he, smul_zero]
  · exact fun h => (h (Finset.mem_univ i)).elim

theorem orbital_car (u v : ι → ℂ) (ψ : Space ι) :
    annihilator u (creator v ψ) + creator v (annihilator u ψ) =
      (∑ i, conj (u i) * v i) • ψ := by
  rw [annihilator_apply, annihilator_apply, map_sum, ← Finset.sum_add_distrib,
    Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, ← smul_add, mode_orbital_car, smul_smul]

theorem orbital_exchange (u v : ι → ℂ) (ψ : Space ι) :
    creator u (creator v ψ) = -(creator v (creator u ψ)) := by
  rw [creator_apply, creator_apply v (creator u ψ)]
  simp_rw [creator_apply, map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [exchange_pair, smul_neg, smul_neg, smul_comm]

theorem orbital_exclusion (u : ι → ℂ) (ψ : Space ι) : creator u (creator u ψ) = 0 := by
  have h := orbital_exchange u u ψ
  apply (smul_right_inj (two_ne_zero : (2 : ℂ) ≠ 0)).mp
  rw [two_smul, smul_zero]
  exact eq_neg_iff_add_eq_zero.mp h

theorem number_creator (u : ι → ℂ) (ψ : Space ι) :
    number ι (creator u ψ) = creator u (number ι ψ) + creator u ψ := by
  rw [creator_apply, creator_apply, map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, ← smul_add]
  have he : number ι (create i ψ) - create i (number ι ψ) = create i ψ :=
    congrArg (fun A : Op ι => A ψ) (number_create i)
  rw [sub_eq_iff_eq_add'.mp he]

end QM.Fermion
end
