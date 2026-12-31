module

public import QM.Fermion.CAR

/-!
# Ideal occupation measurements

The probability of detecting a particle in mode i is the weight of the
corresponding configurations. The same probability is the squared norm
of the state after applying the annihilator. In particular the simultaneous
kernel of all annihilators consists exactly of vacuum multiples.
-/

@[expose] public section
noncomputable section
namespace QM.Fermion

open scoped InnerProductSpace

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

def diagonal (f : Finset ι → ℝ) : Op ι :=
  (Matrix.toEuclideanCLM (n := Finset ι) (𝕜 := ℂ))
    (Matrix.diagonal fun s => (f s : ℂ))

theorem diagonal_apply (f : Finset ι → ℝ) (ψ : Space ι) (s : Finset ι) :
    diagonal f ψ s = (f s : ℂ) * ψ s :=
  Matrix.mulVec_diagonal (fun s => (f s : ℂ)) ψ.ofLp s

theorem diagonal_ket (f : Finset ι → ℝ) (s : Finset ι) :
    diagonal f (ket s) = (f s : ℂ) • ket s := by
  apply PiLp.ext
  intro t
  by_cases h : t = s <;> simp [diagonal_apply, ket_apply, h]

theorem diagonal_selfAdjoint (f : Finset ι → ℝ) : IsSelfAdjoint (diagonal f) := by
  unfold diagonal
  apply IsSelfAdjoint.map (Matrix.toEuclideanCLM (n := Finset ι) (𝕜 := ℂ))
  rw [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose]
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j
    simp
  · simp [h, Ne.symm h]

theorem occupation_diagonal (i : ι) :
    occupation i = diagonal (fun s => if i ∈ s then 1 else 0) := by
  apply op_ext
  intro s
  by_cases h : i ∈ s <;> simp [diagonal_ket, occupation_ket, h]

theorem occupation_apply (i : ι) (ψ : Space ι) (s : Finset ι) :
    occupation i ψ s = if i ∈ s then ψ s else 0 := by
  rw [occupation_diagonal, diagonal_apply]
  by_cases h : i ∈ s <;> simp [h]

theorem occupation_weight (i : ι) (ψ : Space ι) :
    Projective.weight (occupation i) ψ =
      ∑ s : Finset ι, if i ∈ s then ‖ψ s‖ ^ 2 else 0 := by
  rw [Projective.weight, EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : i ∈ s <;> simp [occupation_apply, h]

theorem occupation_probability (i : ι) {ψ : Space ι} (hψ : ‖ψ‖ = 1) :
    Projective.weight (occupation i) ψ ∈ Set.Icc (0 : ℝ) 1 :=
  Projective.probability (occupation_projection i) hψ

theorem occupation_repeat (i : ι) (ψ : Space ι) (h : 0 < Projective.weight (occupation i) ψ) :
    Projective.weight (occupation i) (Projective.select (occupation i) ψ h) = 1 :=
  Projective.certain_on_repeat (occupation_projection i) ψ h

theorem annihilation_weight (i : ι) (ψ : Space ι) :
    ‖annihilate i ψ‖ ^ 2 = Projective.weight (occupation i) ψ := by
  apply Complex.ofReal_injective
  rw [← Projective.expectation (occupation_projection i)]
  change _ = ⟪ψ, create i (annihilate i ψ)⟫_ℂ
  rw [← star_annihilate, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]

theorem creation_weight (i : ι) (ψ : Space ι) :
    ‖create i ψ‖ ^ 2 = Projective.weight (1 - occupation i) ψ := by
  apply Complex.ofReal_injective
  rw [← Projective.expectation (occupation_projection i).one_sub, ← vacancy]
  change _ = ⟪ψ, annihilate i (create i ψ)⟫_ℂ
  rw [← adjoint_pairing, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]

theorem ladder_balance (i : ι) (ψ : Space ι) :
    ‖annihilate i ψ‖ ^ 2 + ‖create i ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [annihilation_weight, creation_weight]
  exact Projective.weight_add_complement (occupation_projection i) ψ

theorem occupation_certain (i : ι) {ψ : Space ι} (hn : ‖ψ‖ = 1) :
    Projective.weight (occupation i) ψ = 1 ↔ create i ψ = 0 := by
  have h := ladder_balance i ψ
  rw [annihilation_weight, hn, one_pow] at h
  rw [← h, eq_comm, add_eq_left, sq_eq_zero_iff, norm_eq_zero]

theorem vacuum_iff (ψ : Space ι) :
    (∀ i : ι, annihilate i ψ = 0) ↔ ∃ c : ℂ, ψ = c • vacuum ι := by
  constructor
  · intro h
    refine ⟨ψ ∅, ?_⟩
    apply PiLp.ext
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [vacuum, ket_apply]
    obtain ⟨i, hi⟩ := hs
    have he : occupation i ψ = 0 := by
      change create i (annihilate i ψ) = _
      rw [h, map_zero]
    have hz := congrArg (fun v : Space ι => v s) he
    change occupation i ψ s = (0 : ℂ) at hz
    rw [occupation_apply, ite_eq_left hi] at hz
    simp [vacuum, ket_apply, Finset.ne_empty_of_mem hi, hz]
  · rintro ⟨c, rfl⟩ i
    rw [map_smul, annihilate_vacuum, smul_zero]

end QM.Fermion
end
