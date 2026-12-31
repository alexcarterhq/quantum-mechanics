module

public import QM.Instrument
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# An orthogonal outcome register

The finite Hilbert sum has one copy of the system space for each outcome.
Inserting a vector at one port is adjoint to reading that coordinate.
The system itself need not be finite dimensional.
-/

@[expose] public section
noncomputable section
namespace QM.Dilation

open ContinuousLinearMap
open scoped InnerProductSpace

abbrev Register (ι H : Type*) := PiLp 2 (fun _ : ι => H)

variable {ι H K : Type*} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def coord (i : ι) : Register ι H →L[ℂ] H :=
  PiLp.proj 2 (fun _ : ι => H) i

def slot (i : ι) : H →L[ℂ] Register ι H := adjoint (coord i)

@[simp] theorem adjoint_slot (i : ι) : adjoint (slot (H := H) i) = coord i :=
  adjoint_adjoint _

theorem slot_apply [DecidableEq ι] (i : ι) (x : H) :
    slot i x = PiLp.single 2 i x := by
  apply ext_inner_left ℂ
  intro y
  rw [slot, adjoint_inner_right, PiLp.inner_apply, Finset.sum_eq_single i]
  · rw [PiLp.single_eq_same]
    rfl
  · intro j _ hji
    rw [PiLp.single_eq_of_ne _ hji, inner_zero_right]
  · simp

@[simp] theorem coord_slot (i : ι) (x : H) : coord i (slot i x) = x := by
  classical
  rw [slot_apply]
  exact PiLp.single_eq_same (β := fun _ : ι => H) 2 i x

theorem coord_slot_ne {i j : ι} (h : i ≠ j) (x : H) :
    coord i (slot j x) = 0 := by
  classical
  rw [slot_apply]
  exact PiLp.single_eq_of_ne (β := fun _ : ι => H) 2 h x

/-- A sharp test for a single classical outcome. -/
def test (i : ι) : Register ι H →L[ℂ] Register ι H := (slot i).comp (coord i)

theorem test_projection (i : ι) : IsStarProjection (test (H := H) i) := by
  rw [isStarProjection_iff']
  constructor
  · apply ContinuousLinearMap.ext
    intro x
    change slot i (coord i (slot i (coord i x))) = _
    rw [coord_slot]
    rfl
  · rw [star_eq_adjoint, test, adjoint_comp, adjoint_slot]
    rfl

theorem test_orthogonal (i j : ι) (h : i ≠ j) :
    test (H := H) i * test j = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  change slot i (coord i (slot j (coord j x))) = 0
  rw [coord_slot_ne h, map_zero]

theorem test_complete : ∑ i : ι, test (H := H) i = 1 := by
  classical
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro j
  change coord j ((∑ i, test i) x) = coord j x
  rw [_root_.sum_apply, map_sum, Finset.sum_eq_single j]
  · exact coord_slot _ _
  · intro i _ hij
    exact coord_slot_ne (Ne.symm hij) _
  · simp

def pointer (ι H : Type*) [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : Projective.Family ι (Register ι H) where
  event := test
  projection := test_projection
  orthogonal := test_orthogonal
  complete := test_complete

/-- Stack a finite family of maps in the orthogonal sum of their target spaces. -/
def stack (A : ι → H →L[ℂ] K) : H →L[ℂ] Register ι K :=
  ∑ i, (slot i).comp (A i)

omit [CompleteSpace H] in
@[simp] theorem coord_stack (A : ι → H →L[ℂ] K) (i : ι) (x : H) :
    coord i (stack A x) = A i x := by
  classical
  rw [stack, _root_.sum_apply, map_sum, Finset.sum_eq_single i]
  · exact coord_slot i _
  · intro j _ hji
    exact coord_slot_ne (Ne.symm hji) _
  · simp

omit [CompleteSpace H] in
@[simp] theorem test_stack (A : ι → H →L[ℂ] K) (i : ι) (x : H) :
    test i (stack A x) = slot i (A i x) := by
  rw [test, comp_apply, coord_stack]

@[simp] theorem adjoint_stack_slot (A : ι → H →L[ℂ] K) (i : ι) (y : K) :
    adjoint (stack A) (slot i y) = adjoint (A i) y := by
  apply ext_inner_left ℂ
  intro x
  rw [adjoint_inner_right, slot, adjoint_inner_right, coord_stack, adjoint_inner_right]

theorem stack_gram (A B : ι → H →L[ℂ] K) :
    (adjoint (stack A)).comp (stack B) = ∑ i, (adjoint (A i)).comp (B i) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [comp_apply, adjoint_inner_right, PiLp.inner_apply, _root_.sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⟪coord i (stack A y), coord i (stack B x)⟫_ℂ = _
  rw [coord_stack, coord_stack, comp_apply, adjoint_inner_right]

end QM.Dilation
