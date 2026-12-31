module

public import QM.WaveOperators.Range

/-!
# Scattering operator

The scattering operator `Ω₊* Ω₋` is a contraction. The exact missing
probability is a squared distance to the outgoing range. Equality of
the two ranges is equivalent to unitarity, without any assumption that
either wave operator is surjective.
-/

@[expose] public section
noncomputable section

open scoped ComplexInnerProductSpace

namespace QM.WaveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {V V₀ : Dynamics H}

namespace WaveOperator
variable {d e : Direction} (Ω : WaveOperator V V₀ d) (Λ : WaveOperator V V₀ e)

/-- Comparison of the free asymptotes associated with two directions. -/
def transfer : H →L[ℂ] H := Ω.back.comp Λ.W.toContinuousLinearMap

theorem transfer_apply (x : H) : Ω.transfer Λ x = Ω.back (Λ.W x) := rfl

@[simp] theorem transfer_self : Ω.transfer Ω = 1 := Ω.W.adjoint_comp_self

@[simp] theorem transfer_star : star (Ω.transfer Λ) = Λ.transfer Ω := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  simp only [transfer, back, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

theorem transfer_defect (x : H) :
    ‖Λ.W x - Ω.W (Ω.transfer Λ x)‖ ^ 2 = ‖x‖ ^ 2 - ‖Ω.transfer Λ x‖ ^ 2 := by
  rw [Ω.transfer_apply, Ω.back_defect, Λ.W.norm_map]

theorem transfer_norm_le (x : H) : ‖Ω.transfer Λ x‖ ≤ ‖x‖ := by
  rw [Ω.transfer_apply]
  exact (Ω.back_norm_le _).trans_eq (Λ.W.norm_map _)

theorem transfer_isometry_iff :
    (∀ x, ‖Ω.transfer Λ x‖ = ‖x‖) ↔ Λ.range ≤ Ω.range := by
  constructor
  · intro h y hy
    obtain ⟨x, rfl⟩ := (Λ.mem_range y).mp hy
    rw [← Ω.back_norm_eq_iff, Λ.W.norm_map]
    exact h x
  · intro h x
    have hm : Λ.W x ∈ Ω.range := h ((Λ.mem_range _).mpr ⟨x, rfl⟩)
    rw [Ω.transfer_apply, (Ω.back_norm_eq_iff _).mpr hm, Λ.W.norm_map]

theorem transfer_left_inverse (h : Λ.range ≤ Ω.range) : Λ.transfer Ω * Ω.transfer Λ = 1 := by
  ext x
  change Λ.back (Ω.W (Ω.back (Λ.W x))) = x
  rw [(Ω.back_reconstructs_iff _).mpr (h ((Λ.mem_range _).mpr ⟨x, rfl⟩)), Λ.back_apply]

theorem transfer_unitary_iff :
    Ω.transfer Λ ∈ unitary (H →L[ℂ] H) ↔ Ω.range = Λ.range := by
  constructor
  · intro h
    have hs : Λ.transfer Ω ∈ unitary (H →L[ℂ] H) := by
      rw [← Ω.transfer_star Λ, Unitary.mem_iff, star_star]
      exact ⟨(Unitary.mem_iff.mp h).2, (Unitary.mem_iff.mp h).1⟩
    exact le_antisymm ((Λ.transfer_isometry_iff Ω).mp
      (ContinuousLinearMap.norm_map_of_mem_unitary hs))
      ((Ω.transfer_isometry_iff Λ).mp (ContinuousLinearMap.norm_map_of_mem_unitary h))
  · intro h
    rw [Unitary.mem_iff, Ω.transfer_star]
    exact ⟨Ω.transfer_left_inverse Λ h.ge, Λ.transfer_left_inverse Ω h.le⟩

end WaveOperator

variable (outgoing : WaveOperator V V₀ .outgoing) (incoming : WaveOperator V V₀ .incoming)

/-- The scattering operator `S = Ω₊* Ω₋` on the reference space. -/
abbrev scattering : H →L[ℂ] H := outgoing.transfer incoming

theorem scattering_contraction : ‖scattering outgoing incoming‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact outgoing.transfer_norm_le incoming x

theorem scattering_amplitude (x y : H) :
    ⟪y, scattering outgoing incoming x⟫ = ⟪outgoing.W y, incoming.W x⟫ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

/-- Free time translation commutes with scattering, even without
coincidence of the two ranges. -/
theorem scattering_commutes (t : ℝ) (x : H) :
    scattering outgoing incoming (V₀.U t x) = V₀.U t (scattering outgoing incoming x) := by
  simp only [scattering, WaveOperator.transfer_apply,
    ← incoming.intertwines, outgoing.back_intertwines]

theorem scattering_unitary_iff :
    scattering outgoing incoming ∈ unitary (H →L[ℂ] H) ↔ outgoing.range = incoming.range :=
  outgoing.transfer_unitary_iff incoming

/-- If the incoming state admits an outgoing asymptote then the
scattering operator returns that asymptote exactly. -/
theorem scattering_asymptote_iff (x : H) :
    Filter.Tendsto (fun t => ‖V.U t (incoming.W x) -
      V₀.U t (scattering outgoing incoming x)‖) Filter.atTop (nhds 0) ↔
      incoming.W x ∈ outgoing.range :=
  (outgoing.asymptote_iff _ _).trans (outgoing.back_reconstructs_iff _)

end QM.WaveOperators
