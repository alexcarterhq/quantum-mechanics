module

public import QM.Boson.Labels

/-!
# Multiplicative second quantization on finite preparations

A rectangular one-particle matrix A sends the creation product of
u₁,…,uₙ to that of Au₁,…,Auₙ. This is Γ(A), distinguished from the
additive Hamiltonian dΓ(A). No boundedness on the full Hilbert space
is asserted here for an unrestricted A.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]

/-- Algebraic second quantization by columns on normalized occupation states. -/
def gammaCore (A : Matrix κ ι ℂ) : core ι →ₗ[ℂ] core κ :=
  (basis ι).constr ℂ fun n => (normalizer n)⁻¹ •
    prepare ((labels n).map (A.mulVec ∘ port))

theorem gammaCore_e (A : Matrix κ ι ℂ) (n : Occupation ι) :
    gammaCore A (e n) = (normalizer n)⁻¹ • prepare ((labels n).map (A.mulVec ∘ port)) :=
  (basis ι).constr_basis ℂ _ n

theorem gammaCore_ports (A : Matrix κ ι ℂ) (l : List ι) :
    gammaCore A (prepare (l.map port)) = prepare (l.map (A.mulVec ∘ port)) := by
  have hp := (counts_eq_iff (labels (counts l)) l).mp (counts_labels _)
  rw [prepare_ports, map_smul, gammaCore_e, prepare_perm (hp.map _),
    smul_inv_smul₀ (normalizer_ne_zero _)]

@[simp] theorem gammaCore_vacuum (A : Matrix κ ι ℂ) : gammaCore A (e 0) = e 0 :=
  gammaCore_ports A []

/-- Intertwiner for one creation in the input mode i. -/
theorem gammaCore_cre (A : Matrix κ ι ℂ) (i : ι) (x : core ι) :
    gammaCore A (cre i x) = creator (A.mulVec (port i)) (gammaCore A x) := by
  induction x using core_induction with
  | he n =>
    have he : gammaCore A (cre i (prepare ((labels n).map port))) =
        creator (A.mulVec (port i)) (gammaCore A (prepare ((labels n).map port))) := by
      have hh := gammaCore_ports A (i :: labels n)
      rw [List.map_cons, List.map_cons, prepare, prepare, show creator (port i) = cre i from
        creator_single i] at hh
      rw [gammaCore_ports]
      exact hh
    rw [prepare_ports, counts_labels, map_smul, map_smul, map_smul, map_smul] at he
    exact (smul_right_injective _ (normalizer_ne_zero _)) he
  | hz => simp
  | ha u v hu hv => simp only [map_add, hu, hv]
  | hs c u hu => simp only [map_smul, hu]

theorem gammaCore_creator (A : Matrix κ ι ℂ) (u : ι → ℂ) (x : core ι) :
    gammaCore A (creator u x) = creator (A.mulVec u) (gammaCore A x) := by
  rw [creator_apply, map_sum, creator_apply (A.mulVec u)]
  simp only [map_smul, gammaCore_cre, creator_apply, Finset.smul_sum, smul_smul,
    port, Matrix.mulVec_single_one, Matrix.col_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec, dotProduct, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]

theorem gammaCore_prepare (A : Matrix κ ι ℂ) (l : List (ι → ℂ)) :
    gammaCore A (prepare l) = prepare (l.map A.mulVec) := by
  induction l with
  | nil => exact gammaCore_vacuum A
  | cons u l ih => rw [List.map_cons, prepare, prepare, gammaCore_creator, ih]

theorem gammaCore_mul (A : Matrix μ κ ℂ) (B : Matrix κ ι ℂ) (x : core ι) :
    gammaCore (A * B) x = gammaCore A (gammaCore B x) := by
  induction x using core_induction with
  | he n =>
    rw [gammaCore_e, gammaCore_e, map_smul, gammaCore_prepare, List.map_map]
    simp only [Function.comp_def, Matrix.mulVec_mulVec]
  | hz => simp
  | ha u v hu hv => simp only [map_add, hu, hv]
  | hs c u hu => simp only [map_smul, hu]

@[simp] theorem gammaCore_one (x : core ι) : gammaCore (1 : Matrix ι ι ℂ) x = x := by
  induction x using core_induction with
  | he n =>
    rw [gammaCore_e, show (1 : Matrix ι ι ℂ).mulVec ∘ port = port from
      funext fun i => Matrix.one_mulVec _, prepare_ports, counts_labels,
      inv_smul_smul₀ (normalizer_ne_zero _)]
  | hz => simp
  | ha u v hu hv => simp only [map_add, hu, hv]
  | hs c u hu => simp only [map_smul, hu]

end QM.Boson
end
