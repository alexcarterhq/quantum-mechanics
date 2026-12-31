module

public import QM.Lindblad.Structure.Split
public import QM.Lindblad.Evolution
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-!
# Recovering a Lindblad representation

Trace annihilation fixes the Hermitian part of the drift. Its
skew-adjoint part defines an energy matrix for any positive ℏ.
The reconstructed jumps may be indexed by pairs of basis labels.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Structure

variable {d : Type*} [Fintype d] [DecidableEq d]

def energy (hbar : Hbar) (D : Super d) : Mat d :=
  ((hbar.val : ℂ) * Complex.I / 2) • (driftOf D - (driftOf D)ᴴ)

theorem energy_hermitian (hbar : Hbar) (D : Super d) :
    (energy hbar D).IsHermitian := by
  change (energy hbar D)ᴴ = _
  rw [energy, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
  simp only [star_div₀, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
    map_ofNat]
  module

def recover (hbar : Hbar) (D : Super d) (K : d × d → Mat d) : Model d (d × d) where
  hbar := hbar
  H := energy hbar D
  hermitian := energy_hermitian _ _
  jump := K

theorem recover_drift (hbar : Hbar) {D : Super d} (h : Conditions D)
    {K : d × d → Mat d} (hK : ∀ X, noise D X = ∑ i, K i * X * (K i)ᴴ) :
    (recover hbar D K).drift = driftOf D := by
  have hh : (hbar.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbar.property.ne'
  have hs : (-Complex.I / (hbar.val : ℂ)) * ((hbar.val : ℂ) * Complex.I / 2) =
      (2 : ℂ)⁻¹ := by
    field_simp
    simp [Complex.I_sq]
  have hl : (recover hbar D K).loss = -(driftOf D + (driftOf D)ᴴ) := by
    rw [drift_sum h hK, neg_neg]
    rfl
  rw [Model.drift, hl]
  change (-Complex.I / (hbar.val : ℂ)) • energy hbar D -
    (2 : ℂ)⁻¹ • -(driftOf D + (driftOf D)ᴴ) = _
  rw [energy, smul_smul, hs]
  module

theorem recover_generator (hbar : Hbar) {D : Super d} (h : Conditions D)
    {K : d × d → Mat d} (hK : ∀ X, noise D X = ∑ i, K i * X * (K i)ᴴ) :
    (recover hbar D K).generator = D := by
  apply ContinuousLinearMap.ext
  intro X
  rw [Model.generator_apply, recover_drift hbar h hK, Model.gain_apply, drift_noise_apply h, hK]
  rfl

theorem represent (hbar : Hbar) {D : Super d} (h : Conditions D) :
    ∃ M : Model d (d × d), M.hbar = hbar ∧ M.generator = D := by
  obtain ⟨K,hK⟩ := noise_kraus h
  exact ⟨recover hbar D K, rfl, recover_generator hbar h hK⟩

private theorem exp_slope {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (D : A) :
    Tendsto (fun t : ℝ => t⁻¹ • (exp (t • D) - 1)) (𝓝[>] 0) (𝓝 D) := by
  simpa only [zero_add, zero_smul, exp_zero, one_mul] using
    (hasDerivAt_exp_smul_const D (0:ℝ)).tendsto_slope_zero_right

theorem conditions_of_exponential [Nonempty d] {D : Super d}
    (h : ∀ t : ℝ, 0 ≤ t → CP (exp (t • D)) ∧ TP (exp (t • D))) : Conditions D := by
  apply tangent_conditions (F := fun t : ℝ => exp (t • D)) (exp_slope D)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h t (show 0 < t from ht).le

theorem conditions_of_model [Nonempty d] {ι : Type*} [Fintype ι] (M : Model d ι) :
    Conditions M.generator :=
  conditions_of_exponential fun t ht => ⟨M.flow_cp ht, M.flow_tp t⟩

theorem exponential_iff [Nonempty d] (hbar : Hbar) (D : Super d) :
    (∀ t : ℝ, 0 ≤ t → CP (exp (t • D)) ∧ TP (exp (t • D))) ↔
    ∃ M : Model d (d × d), M.hbar = hbar ∧ M.generator = D := by
  refine ⟨fun h => represent hbar (conditions_of_exponential h), ?_⟩
  rintro ⟨M, -, rfl⟩ t ht
  exact ⟨M.flow_cp ht, M.flow_tp t⟩

end Structure

end QM.Lindblad
end
