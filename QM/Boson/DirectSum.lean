module

public import QM.Boson.Blocks
public import QM.Boson.Statistics
import Mathlib.Tactic.NormNum

/-!
# The full Hilbert direct sum of symmetric sectors

Occupation Fock space and the Hilbert sum of the first-quantized
symmetric spaces are linearly isometric. The inverse reads the
component at the total number of each occupation. No truncation or
finite-number expectation is needed.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

open scoped Matrix

/-- Hilbert sum of symmetric k-particle wavefunctions over all k ≥ 0. -/
abbrev SymmetricFock (ι : Type*) [Fintype ι] := lp (fun k : ℕ => ↥(symmetricSector ι k)) 2

variable {ι : Type*} [Fintype ι]

theorem symmetric_mem_iff (ψ : ∀ k : ℕ, symmetricSector ι k) :
    Memℓp ψ 2 ↔ Summable (fun k => ‖(ψ k).val‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
    show (2 : ℝ≥0∞).toReal = 2 by norm_num]
  simp only [Real.rpow_two]
  rfl

theorem symmetric_norm_sq (ψ : SymmetricFock ι) :
    HasSum (fun k => ‖(ψ k).val‖ ^ 2) (‖ψ‖ ^ 2) := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ψ
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num] at h
  simp only [Real.rpow_two] at h
  rw [h]
  exact ((symmetric_mem_iff _).mp ψ.memℓp).hasSum

variable [DecidableEq ι]

def decompose (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Space ι →ₗᵢ[ℂ] SymmetricFock ι where
  toFun x := ⟨fun k => ⟨coordinates ι k x, coordinates_mem _⟩,
    (symmetric_mem_iff _).mpr (coordinates_parseval x).summable⟩
  map_add' x y := by
    apply lp.ext
    funext k
    exact Subtype.ext ((coordinates ι k).map_add x y)
  map_smul' c x := by
    apply lp.ext
    funext k
    exact Subtype.ext ((coordinates ι k).map_smul c x)
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (symmetric_norm_sq _).unique (coordinates_parseval x)

theorem decompose_apply (x : Space ι) (k : ℕ) :
    (decompose ι x k).val = coordinates ι k x := rfl

theorem assemble_mem (ψ : SymmetricFock ι) :
    Memℓp (fun n : Occupation ι => pack (ψ (grade n)).val n) 2 := by
  rw [mem_two_iff, summable_by_grade (fun _ => sq_nonneg _)]
  refine (symmetric_norm_sq ψ).summable.congr fun k => ?_
  refine (packed_block_norm (ψ k).property).symm.trans ?_
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [show grade n = k from (Finset.mem_piAntidiag.mp hn).1]

def assemble (ψ : SymmetricFock ι) : Space ι := ⟨_, assemble_mem ψ⟩

theorem assemble_apply (ψ : SymmetricFock ι) (n : Occupation ι) :
    assemble ψ n = pack (ψ (grade n)).val n := rfl

theorem decompose_assemble (ψ : SymmetricFock ι) : decompose ι (assemble ψ) = ψ := by
  apply lp.ext
  funext k
  apply Subtype.ext
  ext p
  rw [decompose_apply, coordinates_apply, assemble_apply, grade_occupancy]
  exact congrArg (fun z : Ordered ι k => z p) (coordinates_pack (ψ k).property)

theorem assemble_decompose (x : Space ι) : assemble (decompose ι x) = x :=
  (decompose ι).injective (decompose_assemble _)

/-- All symmetric sectors simultaneously, with their Hilbert-sum norm. -/
def fockEquivalence (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Space ι ≃ₗᵢ[ℂ] SymmetricFock ι :=
  LinearIsometryEquiv.ofSurjective (decompose ι) (fun ψ => ⟨assemble ψ, decompose_assemble ψ⟩)

theorem fockEquivalence_apply (x : Space ι) (k : ℕ) :
    (fockEquivalence ι x k).val = coordinates ι k x := rfl

theorem fockEquivalence_inverse (ψ : SymmetricFock ι) :
    (fockEquivalence ι).symm ψ = assemble ψ :=
  (fockEquivalence ι).symm_apply_eq.mpr (decompose_assemble ψ).symm

theorem fock_dGamma_domain (H : Matrix ι ι ℂ) (ψ : SymmetricFock ι) :
    (fockEquivalence ι).symm ψ ∈ (dGamma H).domain ↔
      Summable (fun k => ‖tensorSum H k (ψ k).val‖ ^ 2) := by
  simp only [dGamma_domain_coordinates, ← fockEquivalence_apply,
    LinearIsometryEquiv.apply_symm_apply]

theorem fock_dGamma (H : Matrix ι ι ℂ) (x : (dGamma H).domain) (k : ℕ) :
    (fockEquivalence ι (dGamma H x) k).val =
      tensorSum H k (fockEquivalence ι x.val k).val := coordinates_dGamma H x k

theorem fock_gamma {κ : Type*} [Fintype κ] [DecidableEq κ] {A : Matrix κ ι ℂ}
    (hA : Aᴴ * A = 1) (x : Space ι) (k : ℕ) :
    (fockEquivalence κ (gamma hA x) k).val =
      tensorPower A k (fockEquivalence ι x k).val := by
  rw [fockEquivalence_apply, fockEquivalence_apply, ← coordinates_event (gamma hA x),
    gamma_event hA (measurableSet_singleton _),
    coordinates_gamma hA (sector_projection_mem _ _), coordinates_event]

/-- Exact propagation on every block of an arbitrary Hilbert vector. -/
theorem fock_evolve {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (h : Hbar) (t : ℝ)
    (x : Space ι) (k : ℕ) :
    (fockEquivalence ι (Spectral.evolve (dGamma H) (dGamma_selfAdjoint hH) h t x) k).val =
      tensorPower (orbitalMatrix h H t) k (fockEquivalence ι x k).val := by
  rw [evolve_eq_gamma hH]
  exact fock_gamma (orbitalMatrix_unitary hH h t).1 x k

end QM.Boson
end
