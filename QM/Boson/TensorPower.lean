module

public import QM.Boson.FirstQuantization
import Mathlib.Tactic.Ring

/-!
# Tensor-power propagation of symmetric wavefunctions

The coordinate representation of Γ(A) is A applied independently to
each of the k particle coordinates. The ordered-coordinate tensor power
is defined explicitly as a finite matrix kernel, so its action is
independent of the Fock construction.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

open scoped Matrix
open Equiv

variable {ι κ : Type*} [Fintype ι] {k : ℕ}

/-- The finite ordered-coordinate tensor product A ⊗ ⋯ ⊗ A. -/
def tensorPower (A : Matrix κ ι ℂ) (k : ℕ) : Ordered ι k →ₗ[ℂ] Ordered κ k where
  toFun ψ := WithLp.toLp 2 fun p =>
    ∑ q : Fin k → ι, (∏ i, A (p i) (q i)) * ψ q
  map_add' ψ φ := by
    ext p
    change ∑ q : Fin k → ι, (∏ i, A (p i) (q i)) * (ψ q + φ q) =
      (∑ q : Fin k → ι, (∏ i, A (p i) (q i)) * ψ q) +
       ∑ q : Fin k → ι, (∏ i, A (p i) (q i)) * φ q
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext p
    change ∑ q : Fin k → ι, (∏ i, A (p i) (q i)) * (c * ψ q) =
      c * ∑ q : Fin k → ι, (∏ i, A (p i) (q i)) * ψ q
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem tensorPower_apply (A : Matrix κ ι ℂ) (ψ : Ordered ι k) (p : Fin k → κ) :
    tensorPower A k ψ p = ∑ q : Fin k → ι, (∏ i, A (p i) (q i)) * ψ q := rfl

theorem tensorPower_product (A : Matrix κ ι ℂ) (u : Fin k → ι → ℂ)
    (σ : Perm (Fin k)) (p : Fin k → κ) :
    ∑ q : Fin k → ι, (∏ i, A (p i) (q i)) * Identical.product u σ q =
      Identical.product (A.mulVec ∘ u) σ p := by
  simp only [Identical.product, Function.comp_apply, Matrix.mulVec, dotProduct,
    ← Finset.prod_mul_distrib, Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem tensorPower_wave (A : Matrix κ ι ℂ) (u : Fin k → ι → ℂ) :
    tensorPower A k (wave u) = wave (A.mulVec ∘ u) := by
  ext p
  rw [tensorPower_apply, wave_apply, symmetrize_sum, Finset.mul_sum]
  simp only [wave_apply, symmetrize_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← tensorPower_product, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable [Fintype κ] [DecidableEq ι] [DecidableEq κ] {A : Matrix κ ι ℂ}

theorem gamma_mem_sector (hA : Aᴴ * A = 1) {x : Space ι} (hx : x ∈ sector ι k) :
    gamma hA x ∈ sector κ k := by
  rw [sector_projection, gamma_event hA (measurableSet_singleton _),
    (sector_projection x).mp hx]

theorem coordinates_gamma_ket (hA : Aᴴ * A = 1) {n : Occupation ι} (hn : grade n = k) :
    coordinates κ k (gamma hA (ket n)) = tensorPower A k (coordinates ι k (ket n)) := by
  obtain ⟨c, rfl⟩ := exists_occupancy n hn
  have he := tensorPower_wave A (port ∘ c)
  rw [← coordinates_packet, ← coordinates_packet, ← gamma_packet hA,
    packet_ports, map_smul, map_smul, map_smul, map_smul] at he
  exact (smul_right_injective _ (normalizer_ne_zero _)) he.symm

theorem coordinates_gamma (hA : Aᴴ * A = 1) {x : Space ι} (hx : x ∈ sector ι k) :
    coordinates κ k (gamma hA x) = tensorPower A k (coordinates ι k x) := by
  rw [sector_sum hx]
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun n hn => congrArg (x n • ·)
    (coordinates_gamma_ket hA (n := n) (Finset.mem_piAntidiag.mp hn).1)

/-- The bosonic tensor-power representation, for every state in the sector. -/
theorem firstQuantization_gamma (hA : Aᴴ * A = 1) (x : sector ι k) :
    (firstQuantization κ k ⟨gamma hA x.val, gamma_mem_sector hA x.property⟩).val =
      tensorPower A k (firstQuantization ι k x).val := coordinates_gamma hA x.property

theorem tensorPower_symmetric (hA : Aᴴ * A = 1) (ψ : symmetricSector ι k) :
    tensorPower A k ψ.val ∈ symmetricSector κ k := by
  rw [← coordinates_pack ψ.property, ← coordinates_gamma hA (pack_mem ψ.val)]
  exact coordinates_mem _

theorem tensorPower_symmetric_norm (hA : Aᴴ * A = 1) (ψ : symmetricSector ι k) :
    ‖tensorPower A k ψ.val‖ = ‖ψ.val‖ := by
  rw [← coordinates_pack ψ.property, ← coordinates_gamma hA (pack_mem ψ.val),
    coordinates_norm (gamma_mem_sector hA (pack_mem _)), LinearIsometry.norm_map,
    coordinates_norm (pack_mem _)]

omit [Fintype κ] [DecidableEq κ] in
/-- Passage from spectral Schrödinger evolution to k independent copies
of the one-particle propagator on ordered coordinates. -/
theorem coordinates_evolve {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (h : Hbar) (t : ℝ)
    {x : Space ι} (hx : x ∈ sector ι k) :
    coordinates ι k (Spectral.evolve (dGamma H) (dGamma_selfAdjoint hH) h t x) =
      tensorPower (orbitalMatrix h H t) k (coordinates ι k x) := by
  rw [evolve_eq_gamma hH]
  exact coordinates_gamma (orbitalMatrix_unitary hH h t).1 hx

end QM.Boson
end
