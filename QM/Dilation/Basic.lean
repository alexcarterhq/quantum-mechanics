module

public import QM.Dilation.Register
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances

/-!
# Finite-outcome Naimark dilation

A finite family of positive operators adding to the identity can be
measured by orthogonal projections on an enlarged space. The embedding
is obtained by stacking the positive square roots. No commutation of the
effects, lower bound on their ranks or dimension assumption is needed.
-/

@[expose] public section
noncomputable section
namespace QM.Dilation
open ContinuousLinearMap QuantumMechanics
open scoped ComplexOrder InnerProductSpace

/-- The singleton effects of a finite POVM. -/
structure Observable (ι H : Type*) [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  op : ι → H →L[ℂ] H
  positive : ∀ i, 0 ≤ op i
  complete : ∑ i, op i = 1

variable {ι H K : Type*} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

namespace Observable
variable (M : Observable ι H)

theorem le_one (i : ι) : M.op i ≤ 1 :=
  (Finset.single_le_sum (f := M.op) (fun j _ => M.positive j) (Finset.mem_univ i)).trans_eq M.complete

def effect (i : ι) : (ProbabilisticTheory.quantum H).Effect :=
  ⟨⟨M.op i, IsSelfAdjoint.of_nonneg (M.positive i)⟩, M.positive i, M.le_one i⟩

def root (i : ι) : H →L[ℂ] H := CFC.sqrt (M.op i)

theorem root_nonneg (i : ι) : 0 ≤ M.root i := CFC.sqrt_nonneg _

theorem root_selfAdjoint (i : ι) : IsSelfAdjoint (M.root i) :=
  IsSelfAdjoint.of_nonneg (M.root_nonneg i)

@[simp] theorem adjoint_root (i : ι) : adjoint (M.root i) = M.root i := by
  rw [← star_eq_adjoint, (M.root_selfAdjoint i).star_eq]

@[simp] theorem root_mul_root (i : ι) : M.root i * M.root i = M.op i :=
  CFC.sqrt_mul_sqrt_self _ (M.positive i)

@[simp] theorem root_apply_root (i : ι) (x : H) : M.root i (M.root i x) = M.op i x :=
  DFunLike.congr_fun (M.root_mul_root i) x

theorem root_of_sharp (i : ι) (h : IsStarProjection (M.op i)) : M.root i = M.op i :=
  CFC.sqrt_unique h.isIdempotentElem.eq (M.positive i)

def ofProjective (P : Projective.Family ι H) : Observable ι H where
  op := P.event
  positive i := (P.projection i).nonneg
  complete := P.complete

/-- A coherent encoding of the state before the outcome is read. -/
def encode : H →L[ℂ] Register ι H := stack M.root

theorem port (i : ι) (x : H) : coord i (M.encode x) = M.root i x := coord_stack _ i x

theorem compressed (i : ι) : (adjoint M.encode).comp ((test i).comp M.encode) = M.op i := by
  apply ContinuousLinearMap.ext
  intro x
  rw [comp_apply, comp_apply, encode, test_stack, adjoint_stack_slot, adjoint_root, root_apply_root]

end Observable

/-- A realization of the specified effects on a Hilbert space K. Isometry
of the preparation follows from the two completeness relations. -/
structure Realization (M : Observable ι H) (K : Type*) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] where
  V : H →L[ℂ] K
  P : Projective.Family ι K
  compression : ∀ i, (adjoint V).comp ((P.event i).comp V) = M.op i

namespace Realization
variable {M : Observable ι H} (R : Realization M K)

theorem compress_apply (i : ι) (x : H) :
    adjoint R.V (R.P.event i (R.V x)) = M.op i x := DFunLike.congr_fun (R.compression i) x

theorem adjoint_comp : (adjoint R.V).comp R.V = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  calc
    _ = adjoint R.V ((∑ i, R.P.event i) (R.V x)) := by rw [R.P.complete]; rfl
    _ = (∑ i, M.op i) x := by
      rw [_root_.sum_apply, map_sum, _root_.sum_apply]
      exact Finset.sum_congr rfl fun i _ => R.compress_apply i x
    _ = _ := by rw [M.complete]

theorem isometry : Isometry R.V := R.V.isometry_iff_adjoint_comp_self.mpr R.adjoint_comp

theorem norm_map (x : H) : ‖R.V x‖ = ‖x‖ :=
  R.V.norm_map_iff_adjoint_comp_self.mpr R.adjoint_comp x

theorem weight (i : ι) (x : H) :
    (Projective.weight (R.P.event i) (R.V x) : ℂ) = ⟪x, M.op i x⟫_ℂ := by
  rw [← Projective.expectation (R.P.projection i), ← R.compress_apply i x, adjoint_inner_right]

theorem born (i : ι) (x : H) (hx : ‖x‖ = 1) :
    Measurement.born (Measurement.ketDensity x hx).toState (M.effect i) =
      Projective.weight (R.P.event i) (R.V x) := by
  rw [Measurement.born_ketDensity, ← Complex.ofReal_re (Projective.weight _ _), R.weight]
  rfl

/-- The pointer probabilities exhaust the input norm, including zero branches. -/
theorem weights_sum (x : H) : ∑ i, Projective.weight (R.P.event i) (R.V x) = ‖x‖ ^ 2 := by
  rw [R.P.weights_sum, R.norm_map]

theorem born_density (i : ι) (ρ : DensityOperator H) :
    Measurement.born ρ.toState (M.effect i) =
      (ρ.val.mulRight ((adjoint R.V).comp ((R.P.event i).comp R.V))).trace.re := by
  rw [R.compression]
  exact Measurement.born_density _ _

end Realization

namespace Observable
variable (M : Observable ι H)

def naimark : Realization M (Register ι H) where
  V := M.encode
  P := pointer ι H
  compression := M.compressed

theorem encode_adjoint_comp : (adjoint M.encode).comp M.encode = 1 :=
  M.naimark.adjoint_comp

theorem encode_isometry : Isometry M.encode := M.naimark.isometry

theorem root_probability (i : ι) (x : H) (hx : ‖x‖ = 1) :
    Measurement.born (Measurement.ketDensity x hx).toState (M.effect i) = ‖M.root i x‖ ^ 2 := by
  rw [Measurement.born_ketDensity]
  change (⟪x, M.op i x⟫_ℂ).re = _
  rw [← M.root_apply_root i x]
  have h := adjoint_inner_right (M.root i) x (M.root i x)
  rw [M.adjoint_root] at h
  rw [h, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re]

end Observable
end QM.Dilation
