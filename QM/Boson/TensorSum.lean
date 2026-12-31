module

public import QM.Boson.TensorPower

/-!
# The sum of one-particle Hamiltonians

On ordered coordinates the one-particle matrix H acts in turn on each
particle slot. The total is the generator corresponding to the tensor
power of the one-particle evolution.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

open Equiv

variable {ι : Type*} [Fintype ι] {k : ℕ}

/-- H acting on the specified coordinate of an ordered wavefunction. -/
def actSlot (H : Matrix ι ι ℂ) (i : Fin k) : Ordered ι k →ₗ[ℂ] Ordered ι k where
  toFun ψ := WithLp.toLp 2 fun p => ∑ j, H (p i) j * ψ (Function.update p i j)
  map_add' ψ φ := by
    ext p
    change (∑ j, H (p i) j * (ψ (Function.update p i j) + φ (Function.update p i j))) =
      (∑ j, H (p i) j * ψ (Function.update p i j)) +
        ∑ j, H (p i) j * φ (Function.update p i j)
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext p
    change (∑ j, H (p i) j * (c * ψ (Function.update p i j))) =
      c * ∑ j, H (p i) j * ψ (Function.update p i j)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem actSlot_apply (H : Matrix ι ι ℂ) (i : Fin k) (ψ : Ordered ι k) (p : Fin k → ι) :
    actSlot H i ψ p = ∑ j, H (p i) j * ψ (Function.update p i j) := rfl

def tensorSum (H : Matrix ι ι ℂ) (k : ℕ) : Ordered ι k →ₗ[ℂ] Ordered ι k :=
  ∑ i, actSlot H i

theorem tensorSum_apply (H : Matrix ι ι ℂ) (ψ : Ordered ι k) (p : Fin k → ι) :
    tensorSum H k ψ p = ∑ i, ∑ j, H (p i) j * ψ (Function.update p i j) := by
  rw [tensorSum, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => actSlot_apply H i ψ p

/-- Transform only the i-th orbital in a list. -/
def actOrbital (H : Matrix ι ι ℂ) (u : Fin k → ι → ℂ) (i : Fin k) : Fin k → ι → ℂ :=
  Function.update u i (H.mulVec (u i))

theorem actSlot_product (H : Matrix ι ι ℂ) (u : Fin k → ι → ℂ) (σ : Perm (Fin k))
    (p : Fin k → ι) (i : Fin k) :
    ∑ j, H (p i) j * Identical.product u σ (Function.update p i j) =
      Identical.product (actOrbital H u (σ i)) σ p := by
  have h₁ (j : ι) : Identical.product u σ (Function.update p i j) =
      u (σ i) j * ∏ l ∈ Finset.univ.erase i, u (σ l) (p l) := by
    rw [Identical.product, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]
  have h₂ : Identical.product (actOrbital H u (σ i)) σ p =
      H.mulVec (u (σ i)) (p i) * ∏ l ∈ Finset.univ.erase i, u (σ l) (p l) := by
    rw [Identical.product, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      actOrbital, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun l hl => ?_
    rw [Function.update_of_ne (σ.injective.ne (Finset.mem_erase.mp hl).1)]
  simp only [h₁, h₂, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

theorem tensorSum_wave (H : Matrix ι ι ℂ) (u : Fin k → ι → ℂ) :
    tensorSum H k (wave u) = ∑ i, wave (actOrbital H u i) := by
  ext p
  rw [tensorSum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [wave_apply, symmetrize_sum, Finset.mul_sum]
  calc
    _ = ∑ σ : Perm (Fin k), ∑ i, Identical.normalizer (Fin k) *
        Identical.product (actOrbital H u (σ i)) σ p := by
      rw [Finset.sum_comm (s := Finset.univ (α := Perm (Fin k)))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← actSlot_product, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    _ = ∑ σ : Perm (Fin k), ∑ i, Identical.normalizer (Fin k) *
        Identical.product (actOrbital H u i) σ p :=
      Finset.sum_congr rfl fun σ _ => Equiv.sum_comp σ (fun i =>
        Identical.normalizer (Fin k) * Identical.product (actOrbital H u i) σ p)
    _ = _ := Finset.sum_comm

variable [DecidableEq ι]

theorem packet_act_first (H : Matrix ι ι ℂ) (u : Fin (k + 1) → ι → ℂ) :
    packet (actOrbital H u 0) = creator (H.mulVec (u 0)) (packet (u ∘ Fin.succ)) := by
  rw [packet_succ, actOrbital, Function.update_self]
  have he : Function.update u 0 (H.mulVec (u 0)) ∘ Fin.succ = u ∘ Fin.succ := by
    funext j
    exact Function.update_of_ne (Fin.succ_ne_zero j) _ _
  rw [he]

theorem packet_act_later (H : Matrix ι ι ℂ) (u : Fin (k + 1) → ι → ℂ) (i : Fin k) :
    packet (actOrbital H u i.succ) =
      creator (u 0) (packet (actOrbital H (u ∘ Fin.succ) i)) := by
  rw [packet_succ, actOrbital, Function.update_of_ne (Ne.symm (Fin.succ_ne_zero _))]
  have he : Function.update u i.succ (H.mulVec (u i.succ)) ∘ Fin.succ =
      actOrbital H (u ∘ Fin.succ) i := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [actOrbital]
    simp [actOrbital, hj]
  rw [he]

/-- One summand per particle, including every copy of a repeated orbital. -/
theorem dGammaCore_packet (H : Matrix ι ι ℂ) (u : Fin k → ι → ℂ) :
    dGammaCore H (packet u) = ∑ i, packet (actOrbital H u i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [packet_succ, dGamma_creator, ih, map_sum, Fin.sum_univ_succ, packet_act_first,
      add_comm]
    simp only [packet_act_later]

theorem coordinates_dGamma_packet (H : Matrix ι ι ℂ) (u : Fin k → ι → ℂ) :
    coordinates ι k (dGammaCore H (packet u) : Space ι) =
      tensorSum H k (coordinates ι k (packet u : Space ι)) := by
  rw [dGammaCore_packet, Submodule.coe_sum, map_sum, coordinates_packet, tensorSum_wave]
  simp only [coordinates_packet]

end QM.Boson
end
