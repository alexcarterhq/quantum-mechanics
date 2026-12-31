module

public import QM.Coulomb.Kinetic
public import Physlib.SpaceAndTime.Space.Integrals.CoulombBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Self-adjoint Coulomb dynamics in three dimensions

The maximal operator used here is determined by its values on Schwartz
functions. The Hardy estimate gives an arbitrarily small relative bound for
multiplication by the Coulomb potential. Kato–Rellich then identifies the
adjoint on which the explicit bound states were constructed with the unique
self-adjoint extension of the original operator.
-/

@[expose] public section
noncomputable section

namespace QM.Coulomb

open QuantumMechanics SpaceDHilbertSpace Space MeasureTheory Constants
open scoped SchwartzMap Laplacian LineDeriv InnerProductSpace

variable {d : ℕ}

/-- The positive coefficient of the negative Laplacian. -/
def coefficient (Q : SpaceDQuantumSystem d) : ℝ := (2 * Q.m)⁻¹ * (ℏ : ℝ) ^ 2

theorem coefficient_pos (Q : SpaceDQuantumSystem d) : 0 < coefficient Q :=
  mul_pos (inv_pos.mpr (mul_pos two_pos Q.hm)) (pow_pos ℏ_pos 2)

theorem kinetic_laplacian (Q : SpaceDQuantumSystem d) (f : 𝓢(Space d, ℂ))
    (hf : schwartzIncl volume f ∈ Q.kineticOperator.domain) :
    Q.kineticOperator ⟨_, hf⟩ =
      ((-coefficient Q : ℝ) : ℂ) • schwartzIncl volume (Δ f) := by
  rw [kinetic_action Q f hf, ← map_smul]
  apply congrArg (schwartzIncl volume)
  ext x
  have hΔ : Δ f x = ∑ i, ∂[i] (∂[i] ⇑f) x := by
    rw [SchwartzMap.laplacian_apply]
    exact laplacian_eq_sum_deriv_deriv _ x
      (((f.smooth 2).fderiv_right (m := 1) le_rfl).differentiable (by simp) x)
  rw [_root_.smul_apply, _root_.smul_apply, _root_.sum_apply, hΔ,
    smul_eq_mul, smul_eq_mul, coefficient]
  simp only [PhyslibAlpha.Hydrogen.momentumCLM_momentumCLM_apply, ← Finset.mul_sum]
  push_cast
  ring

theorem l2_norm (x : SpaceDHilbertSpace d) :
    ‖x‖ ^ 2 = ∫ y, ‖x y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

theorem norm_schwartz_sq (f : 𝓢(Space d, ℂ)) :
    ‖schwartzIncl volume f‖ ^ 2 = ∫ y, ‖f y‖ ^ 2 := by
  rw [l2_norm]
  apply integral_congr_ae
  filter_upwards [SchwartzSubmodule.schwartzEquiv_coe_ae (μ := volume) f] with y hy
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hy

variable (H : HydrogenAtom 3)

/-- In three dimensions every Schwartz vector belongs to the potential domain. -/
theorem kinetic_le_potential : H.kineticOperator.domain ≤ H.potentialOperator.domain := by
  have h := H.polyBddSchwartzSubmodule_le_hamiltonianOperator_domain
  have hz : ⌊1 - ((3 : ℕ) : ℝ) / 2 - (-1 : ℝ)⌋.toNat = 0 := by norm_num
  rw [hz, Nat.cast_zero, PolyBddSchwartzSubmodule.of_zero_eq] at h
  rw [kinetic_domain]
  exact fun _ hx => (Submodule.mem_inf.mp (h hx)).2

theorem potential_norm_sq (f : 𝓢(Space 3, ℂ))
    (hf : schwartzIncl volume f ∈ H.potentialOperator.domain) :
    ‖H.potentialOperator ⟨_, hf⟩‖ ^ 2 =
      H.k ^ 2 * ∫ y, (‖y‖ ^ 2)⁻¹ * ‖f y‖ ^ 2 := by
  rw [l2_norm, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [PhyslibAlpha.Hydrogen.potentialOperator_apply_ae H ⟨_, hf⟩,
    SchwartzSubmodule.schwartzEquiv_coe_ae (μ := volume) f] with y hB hf'
  have hf'' : schwartzIncl volume f y = f y := hf'
  change ‖H.potentialOperator ⟨_, hf⟩ y‖ ^ 2 = _
  change H.potentialOperator ⟨_, hf⟩ y = (H.potential y : ℂ) * schwartzIncl volume f y at hB
  rw [hB, hf'', HydrogenAtom.potential_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, mul_pow, neg_sq, inv_pow, mul_assoc]

private theorem hardy_algebra (k c a D N : ℝ) (hc : 0 < c) (ha : 0 < a) (hD : 0 ≤ D)
    (hN : 0 ≤ N) :
    let s := (a * c) ^ 2 / (2 * (k ^ 2 + 1))
    k ^ 2 * (4 * (s / 2 * D ^ 2 + s⁻¹ * (1 / 2) * N ^ 2)) ≤
      (a * (c * D) + 2 * (k ^ 2 + 1) / (a * c) * N) ^ 2 := by
  intro s
  have hs : 0 < s := by unfold s; positivity
  calc
    _ ≤ (k ^ 2 + 1) * (4 * (s / 2 * D ^ 2 + s⁻¹ * (1 / 2) * N ^ 2)) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ = (a * (c * D)) ^ 2 + (2 * (k ^ 2 + 1) / (a * c) * N) ^ 2 := by
      unfold s
      have hk : 0 < k ^ 2 + 1 := by positivity
      field_simp
      ring
    _ ≤ _ := by
      rw [add_sq]
      exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

/-- Infinitesimal relative boundedness with an explicit constant for every
positive choice of the relative bound. No attractive sign is required. -/
theorem potential_relative_bound (a : ℝ) (ha : 0 < a)
    (x : SpaceDHilbertSpace 3) (hx : x ∈ H.kineticOperator.domain) :
    ‖H.potentialOperator ⟨x, kinetic_le_potential H hx⟩‖ ≤
      a * ‖H.kineticOperator ⟨x, hx⟩‖ +
        2 * (H.k ^ 2 + 1) / (a * coefficient H.toSpaceDQuantumSystem) * ‖x‖ := by
  have hx' : x ∈ SchwartzSubmodule 3 := (kinetic_domain _ ▸ hx)
  obtain ⟨f, rfl⟩ : ∃ f, schwartzIncl volume f = x := hx'
  let c := coefficient H.toSpaceDQuantumSystem
  have hc : 0 < c := coefficient_pos _
  let s := (a * c) ^ 2 / (2 * (H.k ^ 2 + 1))
  have hs : 0 < s := by unfold s; positivity
  have h := integral_inv_normSq_mul_normSq_le (d := 3) (by norm_num) f hs
  norm_num at h
  rw [← norm_schwartz_sq (Δ f), ← norm_schwartz_sq f] at h
  have hnorm : ‖H.kineticOperator ⟨schwartzIncl volume f, hx⟩‖ =
      c * ‖schwartzIncl volume (Δ f)‖ := by
    rw [kinetic_laplacian _ f hx, norm_smul, Complex.norm_real, norm_neg,
      Real.norm_eq_abs, abs_of_pos hc]
  rw [hnorm]
  have hc' : 0 < coefficient H.toSpaceDQuantumSystem := hc
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [potential_norm_sq H f]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg H.k)).trans
    (hardy_algebra H.k c a _ _ hc ha (norm_nonneg _) (norm_nonneg _))

/-- Essential self-adjointness on the Schwartz core by Kato–Rellich. -/
theorem essentially_self_adjoint : H.hamiltonianOperator.IsEssentiallySelfAdjoint := by
  have hs : H.potentialOperator.IsSymmetric := LinearPMap.IsSelfAdjoint.isSymmetric
    (SpaceDQuantumSystem.potentialOperator_isSelfAdjoint H.potential_AESM)
  exact (kinetic_essential H.toSpaceDQuantumSystem).add_of_relBound hs
    (kinetic_le_potential H) (a := 1 / 2) (by norm_num)
    (potential_relative_bound H (1 / 2) (by norm_num))

theorem closure_self_adjoint : IsSelfAdjoint H.hamiltonianOperator.closure :=
  LinearPMap.isEssentiallySelfAdjoint_def.mp (essentially_self_adjoint H)

theorem adjoint_eq_closure : H.hamiltonianOperator.adjoint = H.hamiltonianOperator.closure := by
  rw [← (essentially_self_adjoint H).isUnbounded.adjoint_closure_eq_adjoint]
  exact LinearPMap.isSelfAdjoint_def.mp (closure_self_adjoint H)

theorem unique_extension (T : SpaceDHilbertSpace 3 →ₗ.[ℂ] SpaceDHilbertSpace 3)
    (he : H.hamiltonianOperator ≤ T) (hs : IsSelfAdjoint T) :
    T = H.hamiltonianOperator.closure :=
  (essentially_self_adjoint H).unique_self_adjoint_extension he hs

end QM.Coulomb
