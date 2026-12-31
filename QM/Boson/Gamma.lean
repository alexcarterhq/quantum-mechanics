module

public import QM.Boson.Adjoint
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Unitary second quantization

Extend the isometry on finite preparations by density. The many-particle
unitary for a one-body unitary is the unique continuous lift acting on
all finite creation products, with no upper bound on particle number.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

open scoped Matrix

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

theorem dense_core_inclusion (ι : Type*) [Fintype ι] : DenseRange (core ι).subtype :=
  core_dense.denseRange_subtypeVal

omit [Fintype κ] in
theorem continuous_ext {f g : Space ι → Space κ} (hf : Continuous f)
    (hg : Continuous g) (he : ∀ x : core ι, f x.val = g x.val) : f = g :=
  (dense_core_inclusion ι).equalizer hf hg (funext he)

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
  {A : Matrix κ ι ℂ} {B : Matrix μ κ ℂ}

/-- The unique isometric lift Γ(A) for an isometric one-particle matrix. -/
def gamma (hA : Aᴴ * A = 1) : Space ι →ₗᵢ[ℂ] Space κ :=
  ((core κ).subtype.comp (gammaCore A)).extendOfIsometry
    (dense_core_inclusion ι) (gammaCore_norm hA)

theorem gamma_core (hA : Aᴴ * A = 1) (x : core ι) :
    gamma hA x.val = (gammaCore A x).val :=
  LinearMap.extendOfIsometry_eq ((core κ).subtype.comp (gammaCore A))
    (dense_core_inclusion ι) (gammaCore_norm hA) x

theorem gamma_prepare (hA : Aᴴ * A = 1) (l : List (ι → ℂ)) :
    gamma hA (prepare l : Space ι) = (prepare (l.map A.mulVec) : Space κ) := by
  rw [gamma_core, gammaCore_prepare]

theorem gamma_vacuum (hA : Aᴴ * A = 1) : gamma hA (vacuum ι) = vacuum κ := by
  simpa only [prepare, List.map_nil, coe_e, vacuum] using gamma_prepare hA []

theorem gamma_ket (hA : Aᴴ * A = 1) (n : Occupation ι) :
    gamma hA (ket n) =
      (normalizer n)⁻¹ • (prepare ((labels n).map (A.mulVec ∘ port)) : Space κ) := by
  rw [← coe_e, gamma_core, gammaCore_e, Submodule.coe_smul]

theorem gamma_unique (hA : Aᴴ * A = 1) (T : Space ι →L[ℂ] Space κ)
    (ht : ∀ l : List (ι → ℂ), T (prepare l : Space ι) =
      (prepare (l.map A.mulVec) : Space κ)) :
    T = (gamma hA).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  refine congrFun (continuous_ext T.continuous (gamma hA).continuous ?_)
  intro x
  change T x.val = gamma hA x.val
  induction x using core_induction with
  | he n =>
    have he := ht ((labels n).map port)
    rw [prepare_ports, counts_labels, Submodule.coe_smul, coe_e, map_smul, List.map_map] at he
    rw [coe_e, gamma_ket, ← he, inv_smul_smul₀ (normalizer_ne_zero _)]
  | hz => simp
  | ha x y hx hy => rw [Submodule.coe_add, map_add, map_add, hx, hy]
  | hs c x hx => rw [Submodule.coe_smul, map_smul, map_smul, hx]

theorem gamma_one (h : (1 : Matrix ι ι ℂ)ᴴ * 1 = 1) (x : Space ι) : gamma h x = x := by
  refine congrFun (continuous_ext (gamma h).continuous continuous_id ?_) x
  intro y
  rw [gamma_core, gammaCore_one]
  rfl

omit [Fintype ι] [DecidableEq μ] in
theorem isometry_mul (hB : Bᴴ * B = 1) (hA : Aᴴ * A = 1) :
    (B * A)ᴴ * (B * A) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ, hB, Matrix.one_mul, hA]

theorem gamma_mul (hB : Bᴴ * B = 1) (hA : Aᴴ * A = 1) (x : Space ι) :
    gamma (isometry_mul hB hA) x = gamma hB (gamma hA x) := by
  refine congrFun (continuous_ext (gamma (isometry_mul hB hA)).continuous
    ((gamma hB).continuous.comp (gamma hA).continuous) ?_) x
  intro y
  rw [Function.comp_apply, gamma_core, gamma_core, gamma_core, gammaCore_mul]

theorem gamma_inverse (hA : Aᴴ * A = 1) (hB : (Aᴴ)ᴴ * Aᴴ = 1) (x : Space ι) :
    gamma hB (gamma hA x) = x := by
  refine congrFun (continuous_ext ((gamma hB).continuous.comp (gamma hA).continuous)
    continuous_id ?_) x
  intro y
  rw [Function.comp_apply, gamma_core, gamma_core, ← gammaCore_mul, hA, gammaCore_one]
  rfl

/-- A two-sided unitary lift. Both one-body inverse identities are explicit
so that the same construction applies to different mode label types. -/
def gammaUnitary (hA : Aᴴ * A = 1) (hB : A * Aᴴ = 1) : Space ι ≃ₗᵢ[ℂ] Space κ :=
  let hC : (Aᴴ)ᴴ * Aᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose, hB]
  LinearIsometryEquiv.ofLinearIsometry (gamma hA) (gamma hC).toLinearMap
    (LinearMap.ext fun x => by
      change gamma hA (gamma hC x) = x
      refine congrFun (continuous_ext ((gamma hA).continuous.comp (gamma hC).continuous)
        continuous_id ?_) x
      intro y
      rw [Function.comp_apply, gamma_core, gamma_core, ← gammaCore_mul, hB, gammaCore_one]
      rfl)
    (LinearMap.ext fun x => gamma_inverse hA hC x)

theorem gammaUnitary_apply (hA : Aᴴ * A = 1) (hB : A * Aᴴ = 1) (x : Space ι) :
    gammaUnitary hA hB x = gamma hA x := rfl

theorem gammaUnitary_inverse (hA : Aᴴ * A = 1) (hB : A * Aᴴ = 1) (y : Space κ) :
    (gammaUnitary hA hB).symm y =
      gamma (show (Aᴴ)ᴴ * Aᴴ = 1 by rw [Matrix.conjTranspose_conjTranspose, hB]) y := rfl

end QM.Boson
end
