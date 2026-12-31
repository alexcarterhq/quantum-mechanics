module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Tactic.NormNum

/-!
# The bosonic occupation representation

For finitely many modes, configurations are arbitrary natural-number
occupations of each mode. No upper bound is imposed. The Hilbert space
is ℓ² of this whole set. The span of the number states is a dense algebraic
domain on which products of creation and annihilation maps are defined.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

abbrev Occupation (ι : Type*) := ι → ℕ

abbrev Space (ι : Type*) := ℓ²(Occupation ι, ℂ)

variable {ι : Type*}

theorem mem_two_iff (f : Occupation ι → ℂ) :
    Memℓp f 2 ↔ Summable (fun n => ‖f n‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
    show (2 : ℝ≥0∞).toReal = 2 by norm_num]
  simp only [Real.rpow_two]

theorem norm_sq_hasSum (v : Space ι) :
    HasSum (fun n => ‖v n‖ ^ 2) (‖v‖ ^ 2) := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) v
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num] at h
  simp only [Real.rpow_two] at h
  rw [h]
  exact ((mem_two_iff _).mp v.memℓp).hasSum

variable [Fintype ι]

def ket (n : Occupation ι) : Space ι := lp.single 2 n 1

def vacuum (ι : Type*) [Fintype ι] : Space ι := ket 0

@[simp] theorem ket_apply (n m : Occupation ι) : ket n m = if n = m then 1 else 0 := by
  rw [ket, lp.single_apply, Pi.single_apply]
  by_cases h : n = m
  · subst m
    rfl
  rw [ite_eq_right (Ne.symm h), ite_eq_right h]

@[simp] theorem norm_ket (n : Occupation ι) : ‖ket n‖ = 1 := by
  rw [ket, lp.norm_single (by norm_num), norm_one]

@[simp] theorem norm_vacuum : ‖vacuum ι‖ = 1 := norm_ket _

@[simp] theorem inner_ket_left (n : Occupation ι) (x : Space ι) :
    ⟪ket n, x⟫_ℂ = x n := by
  rw [ket, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]

@[simp] theorem inner_ket_right (n : Occupation ι) (x : Space ι) :
    ⟪x, ket n⟫_ℂ = conj (x n) := by
  rw [ket, lp.inner_single_right, RCLike.inner_apply, one_mul]

theorem ket_orthonormal : Orthonormal ℂ (ket (ι := ι)) := by
  rw [orthonormal_iff_ite]
  intro n m
  rw [inner_ket_left, ket_apply]
  by_cases h : n = m
  · subst m
    rfl
  rw [ite_eq_right (Ne.symm h), ite_eq_right h]

theorem sum_kets (x : Space ι) : HasSum (fun n => x n • ket n) x := by
  refine (lp.hasSum_single ENNReal.ofNat_ne_top x).congr_fun ?_
  intro n
  rw [ket, ← lp.single_smul, smul_eq_mul, mul_one]

/-- Finite superpositions, without a single cutoff shared by all vectors. -/
def core (ι : Type*) [Fintype ι] : Submodule ℂ (Space ι) :=
  Submodule.span ℂ (Set.range ket)

theorem ket_mem_core (n : Occupation ι) : ket n ∈ core ι :=
  Submodule.subset_span (Set.mem_range_self _)

theorem core_dense : Dense (core ι : Set (Space ι)) := by
  intro x
  exact mem_closure_of_tendsto (sum_kets x) (Filter.Eventually.of_forall
    fun s => (core ι).sum_mem fun n _ => (core ι).smul_mem _ (ket_mem_core n))

def basis (ι : Type*) [Fintype ι] : Module.Basis (Occupation ι) ℂ (core ι) :=
  Module.Basis.span ket_orthonormal.linearIndependent

/-- The number state regarded as an element of the algebraic domain. -/
def e (n : Occupation ι) : core ι := basis ι n

@[simp] theorem coe_e (n : Occupation ι) : (e n : Space ι) = ket n := by
  exact congrArg Subtype.val (Module.Basis.span_apply ket_orthonormal.linearIndependent n)

@[simp] theorem inner_e (n m : Occupation ι) :
    ⟪e n, e m⟫_ℂ = if n = m then 1 else 0 := by
  change ⟪(e n : Space ι), (e m : Space ι)⟫_ℂ = _
  rw [coe_e, coe_e]
  exact orthonormal_iff_ite.mp ket_orthonormal n m

abbrev CoreOp (ι : Type*) [Fintype ι] := Module.End ℂ (core ι)

/-- Specify a linear operator by its columns on the algebraic basis. -/
def onBasis (f : Occupation ι → core ι) : CoreOp ι :=
  (basis ι).constr ℂ f

@[simp] theorem onBasis_e (f : Occupation ι → core ι) (n : Occupation ι) :
    onBasis f (e n) = f n := (basis ι).constr_basis ℂ f n

theorem coreOp_ext {A B : CoreOp ι} (h : ∀ n, A (e n) = B (e n)) : A = B :=
  (basis ι).ext h

theorem core_induction {p : core ι → Prop} (x : core ι)
    (he : ∀ n, p (e n)) (hz : p 0)
    (ha : ∀ u v, p u → p v → p (u + v))
    (hs : ∀ (c : ℂ) u, p u → p (c • u)) : p x := by
  have hx : x ∈ Submodule.span ℂ (Set.range (basis ι)) := by
    rw [(basis ι).span_eq]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    exact he n
  | zero => exact hz
  | add x y _ _ h k => exact ha x y h k
  | smul c x _ h => exact hs c x h

end QM.Boson
end
