module

public import QM.Dilation.Basic

/-!
# Unitary implementation with a ready position

Give the register a separate ready coordinate. The input is placed there
by J. The isometry V writes the square-root amplitudes to the other ports.
The reflection I − (J−V)(J−V)† exchanges the two orthogonal copies of the
system. This formula needs no choice of bases or dimension comparison.
-/

@[expose] public section
noncomputable section
namespace QM.Dilation

open ContinuousLinearMap

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A reflection along an operator whose squared length is twice the identity. -/
def reflect (D : H →L[ℂ] K) : K →L[ℂ] K := 1 - D.comp (adjoint D)

theorem reflect_apply (D : H →L[ℂ] K) (y : K) :
    reflect D y = y - D (adjoint D y) := rfl

theorem reflect_selfAdjoint (D : H →L[ℂ] K) : IsSelfAdjoint (reflect D) := by
  change star _ = _
  rw [star_eq_adjoint, reflect, map_sub, adjoint_one, adjoint_comp, adjoint_adjoint]

theorem reflect_twice (D : H →L[ℂ] K) (hD : ∀ x, adjoint D (D x) = x + x) :
    reflect D * reflect D = 1 := by
  apply ContinuousLinearMap.ext
  intro y
  have hneg (x : H) : reflect D (D x) = -D x := by
    rw [reflect_apply, hD, map_add, ← sub_sub, sub_self, zero_sub]
  change reflect D (reflect D y) = y
  rw [reflect_apply D y, map_sub, hneg, reflect_apply, sub_neg_eq_add, sub_add_cancel]

namespace Observable

variable {ι : Type*} [Fintype ι] (M : Observable ι H)

/-- The register starts in the empty coordinate. -/
def ready (ι : Type*) [Fintype ι] : H →L[ℂ] Register (Option ι) H := slot none

def amplitudes : Option ι → H →L[ℂ] H
  | none => 0
  | some i => M.root i

def record : H →L[ℂ] Register (Option ι) H := stack M.amplitudes

theorem record_adjoint_comp : (adjoint M.record).comp M.record = 1 := by
  rw [record, stack_gram, Fintype.sum_option]
  simp only [amplitudes, map_zero, zero_comp, zero_add, adjoint_root]
  change ∑ i, M.root i * M.root i = 1
  simp_rw [M.root_mul_root, M.complete]

theorem ready_record (x : H) : adjoint (ready ι) (M.record x) = 0 := by
  rw [ready, adjoint_slot, record, coord_stack]
  rfl

theorem record_ready (x : H) : adjoint M.record (ready ι x) = 0 := by
  rw [ready, record, adjoint_stack_slot]
  simp [amplitudes]

theorem difference_gram (x : H) :
    adjoint (ready ι - M.record) ((ready (H := H) ι - M.record) x) = x + x := by
  have h : adjoint M.record (M.record x) = x := DFunLike.congr_fun M.record_adjoint_comp x
  have hj : adjoint (ready ι) (ready ι x) = x := by rw [ready, adjoint_slot, coord_slot]
  rw [map_sub, sub_apply, sub_apply, map_sub, map_sub, h, hj, M.record_ready, M.ready_record,
    sub_zero, zero_sub, sub_neg_eq_add]

/-- A single fixed interaction, independent of the input vector. -/
def coupling : Register (Option ι) H →L[ℂ] Register (Option ι) H :=
  reflect (ready ι - M.record)

theorem coupling_twice : M.coupling * M.coupling = 1 :=
  reflect_twice _ M.difference_gram

theorem coupling_unitary : M.coupling ∈ unitary (Register (Option ι) H →L[ℂ] Register (Option ι) H) := by
  have h : IsSelfAdjoint M.coupling := reflect_selfAdjoint _
  rw [Unitary.mem_iff, h.star_eq]
  exact ⟨M.coupling_twice, M.coupling_twice⟩

theorem coupling_ready (x : H) : M.coupling (ready ι x) = M.record x := by
  have hj : adjoint (ready ι) (ready ι x) = x := by rw [ready, adjoint_slot, coord_slot]
  have h : adjoint (ready ι - M.record) (ready ι x) = x := by
    rw [map_sub, sub_apply, hj, M.record_ready, sub_zero]
  rw [coupling, reflect_apply, h, sub_apply, sub_sub_cancel]

theorem empty_port (x : H) : test none (M.coupling (ready ι x)) = 0 := by
  rw [coupling_ready, record, test_stack]
  simp [amplitudes]

theorem output_port (i : ι) (x : H) :
    test (some i) (M.coupling (ready ι x)) = slot (some i) (M.root i x) := by
  rw [coupling_ready, record, test_stack]
  rfl

/-- Read the pointer and identify the surviving coordinate with the original space. -/
theorem kraus_port (i : ι) :
    (coord (some i)).comp ((test (some i)).comp (M.coupling.comp (ready ι))) = M.root i := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [comp_apply, M.output_port, coord_slot]

theorem coupling_probability (i : ι) (x : H) (hx : ‖x‖ = 1) :
    Projective.weight (test (some i)) (M.coupling (ready ι x)) =
      Measurement.born (Measurement.ketDensity x hx).toState (M.effect i) := by
  classical
  rw [Projective.weight, M.output_port, slot_apply, PiLp.norm_single, M.root_probability i x hx]

end Observable
end QM.Dilation
