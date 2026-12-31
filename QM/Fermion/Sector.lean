module

public import QM.Fermion.Configuration
public import QM.Dynamics

/-!
# Fixed particle number

The n-particle sector is spanned by the configurations of size n,
equivalently by n-orbital Slater products. A bounded Hamiltonian
commuting with total number preserves the full distribution of the
number measurement.
-/

@[expose] public section
noncomputable section
namespace QM.Fermion

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

def sectorSpace (k : Count ι) : Submodule ℂ (Space ι) :=
  LinearMap.range (sector k).toLinearMap

theorem mem_sectorSpace (k : Count ι) (ψ : Space ι) :
    ψ ∈ sectorSpace k ↔ sector k ψ = ψ := by
  constructor
  · rintro ⟨v, rfl⟩
    exact Projective.project_twice (sector_projection k) v
  · intro h
    exact ⟨ψ, h⟩

theorem sector_support (k : Count ι) (ψ : Space ι) :
    ψ ∈ sectorSpace k ↔ ∀ s : Finset ι, s.card ≠ k.val → ψ s = 0 := by
  rw [mem_sectorSpace]
  constructor
  · intro h s hs
    have hk : count s ≠ k := fun e => hs (congrArg Fin.val e)
    rw [← h, sector_apply, ite_eq_right hk]
  · intro h
    apply PiLp.ext
    intro s
    rw [sector_apply]
    by_cases he : count s = k
    · rw [ite_eq_left he]
    · rw [ite_eq_right he, h s (fun e => he (Fin.ext e))]

theorem sector_eigenspace (k : Count ι) (ψ : Space ι) :
    ψ ∈ sectorSpace k ↔ number ι ψ = (k.val : ℂ) • ψ := by
  constructor
  · intro h
    have he := number_sector k ψ
    rwa [(mem_sectorSpace k ψ).mp h] at he
  · intro h
    apply (sector_support k ψ).mpr
    intro s hs
    have hψ := congrArg (fun v : Space ι => v s) h
    change number ι ψ s = ((k.val : ℂ) • ψ) s at hψ
    rw [number_apply, PiLp.smul_apply, smul_eq_mul] at hψ
    by_contra hn
    exact hs (Nat.cast_injective (mul_right_cancel₀ hn hψ))

theorem sector_span (k : Count ι) :
    sectorSpace k = Submodule.span ℂ
      (Set.range (fun s : {s : Finset ι // s.card = k.val} => ket s.val)) := by
  apply le_antisymm
  · intro ψ h
    rw [← (EuclideanSpace.basisFun (Finset ι) ℂ).sum_repr' ψ]
    apply Submodule.sum_mem
    intro s _
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one, one_mul]
    by_cases he : s.card = k.val
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨s, he⟩, rfl⟩)
    · rw [(sector_support k ψ).mp h s he, zero_smul]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    rw [SetLike.mem_coe, mem_sectorSpace, sector_ket, ite_eq_left (Fin.ext s.property)]

theorem sector_dimension (k : Count ι) :
    Module.finrank ℂ (sectorSpace k) = Nat.choose (Fintype.card ι) k.val := by
  let f : {s : Finset ι // s.card = k.val} → Finset ι := Subtype.val
  have hi := (ket_orthonormal.comp f Subtype.val_injective).linearIndependent
  rw [sector_span]
  exact (finrank_span_eq_card hi).trans (Fintype.card_finset_len k.val)

theorem sector_slater_span (k : Count ι) :
    sectorSpace k = Submodule.span ℂ
      (Set.range (fun u : Fin k.val → ι → ℂ => slater u)) := by
  apply le_antisymm
  · rw [sector_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨s, hs⟩, rfl⟩
    apply Submodule.subset_span
    refine ⟨localized (s.orderEmbOfFin hs), ?_⟩
    change slater (localized (s.orderEmbOfFin hs)) = ket s
    rw [slater_localized _ (s.orderEmbOfFin hs).strictMono, sites,
      Finset.image_orderEmbOfFin_univ]
  · apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    exact (mem_sectorSpace k _).mpr (slater_sector u k rfl)

theorem commute_sector {A : Op ι} (ha : Commute (number ι) A) (k : Count ι) :
    Commute (sector k) A := by
  apply op_ext
  intro s
  have he : sector (count s) (A (ket s)) = A (ket s) := by
    rw [← mem_sectorSpace, sector_eigenspace]
    change (number ι * A) (ket s) = _
    rw [ha.eq, mul_apply_eq_comp, number_ket, map_smul]
    rfl
  rw [mul_apply_eq_comp, mul_apply_eq_comp, sector_ket]
  by_cases hk : count s = k
  · subst k
    rw [ite_eq_left rfl, he]
  · rw [ite_eq_right hk, map_zero]
    have hz : sector k * sector (count s) = 0 :=
      (numberMeasurement ι).orthogonal k (count s) (Ne.symm hk)
    rw [← he]
    exact congrArg (fun B : Op ι => B (A (ket s))) hz

theorem sector_probability_conserved (h : Hbar) (A : Op ι) (ha : IsSelfAdjoint A)
    (hc : Commute (number ι) A) (k : Count ι) (ψ : Space ι) (t : ℝ) :
    Projective.weight (sector k) (Bounded.evolve h A t ψ) =
      Projective.weight (sector k) ψ := by
  apply Complex.ofReal_injective
  rw [← Projective.expectation (sector_projection k), ← Projective.expectation (sector_projection k),
    ← Bounded.pictures_agree, Bounded.conserved h A ha (commute_sector hc k)]

end QM.Fermion
end
