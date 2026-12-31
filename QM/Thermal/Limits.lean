module

public import QM.Thermal.Ground
public import QM.Thermal.Temperature
import Mathlib.Tactic.Ring

/-!
# Cold and hot limits of a finite quantum system

Subtracting the ground energy before exponentiation removes a common
factor, which is essential when the ground energy is negative. The
limiting matrix is the normalized projector onto the entire ground
eigenspace. The entropy retains the exact degeneracy contribution.
-/

@[expose] public section
noncomputable section
namespace QM.Thermal

open Filter Topology
open scoped RealInnerProductSpace

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

def reducedWeight (H : HermitianMat d ℂ) (β : ℝ) (i : d) : ℝ :=
  Real.exp (-(β * (level H i - groundEnergy H)))

def reducedPartition (H : HermitianMat d ℂ) (β : ℝ) : ℝ :=
  ∑ i, reducedWeight H β i

theorem reducedWeight_eq (H : HermitianMat d ℂ) (β : ℝ) (i : d) :
    reducedWeight H β i = Real.exp (-β * level H i) * Real.exp (β * groundEnergy H) := by
  rw [reducedWeight, ← Real.exp_add]
  congr 1
  ring

theorem reducedPartition_eq (H : HermitianMat d ℂ) (β : ℝ) :
    reducedPartition H β = partition H β * Real.exp (β * groundEnergy H) := by
  simp only [reducedPartition, reducedWeight_eq, ← Finset.sum_mul, partition_sum]

theorem boltzmann_reduced (H : HermitianMat d ℂ) (β : ℝ) (i : d) :
    boltzmann H β i = reducedWeight H β i / reducedPartition H β := by
  rw [reducedWeight_eq, reducedPartition_eq, mul_div_mul_right _ _ (Real.exp_pos _).ne']
  rfl

theorem reducedWeight_limit (H : HermitianMat d ℂ) (i : d) :
    Tendsto (fun β => reducedWeight H β i) atTop
      (𝓝 (if level H i = groundEnergy H then 1 else 0)) := by
  rcases (ground_le H i).eq_or_lt with he | h
  · simp [reducedWeight, he.symm]
  · rw [ite_eq_right h.ne']
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_mul_const (sub_pos.mpr h))

theorem reducedPartition_limit (H : HermitianMat d ℂ) :
    Tendsto (reducedPartition H) atTop (𝓝 (degeneracy H : ℝ)) := by
  have h := tendsto_finsetSum Finset.univ (fun i _ => reducedWeight_limit H i)
  rw [Finset.sum_boole] at h
  exact h

theorem boltzmann_cold (H : HermitianMat d ℂ) (i : d) :
    Tendsto (fun β => boltzmann H β i) atTop
      (𝓝 (if level H i = groundEnergy H then (degeneracy H : ℝ)⁻¹ else 0)) := by
  simp only [boltzmann_reduced]
  have he := (reducedWeight_limit H i).div (reducedPartition_limit H) (degeneracy_pos H).ne'
  simp only [ite_div, one_div, zero_div] at he
  exact he

theorem gibbs_cold (H : HermitianMat d ℂ) :
    Tendsto (gibbs H) atTop (𝓝 (groundState H)) := by
  rw [MState.toMat_IsEmbedding.tendsto_nhds_iff, groundState_expansion]
  simp only [Function.comp_def, gibbs_expansion]
  exact tendsto_finsetSum Finset.univ fun i _ => (boltzmann_cold H i).smul tendsto_const_nhds

theorem energy_cold (H : HermitianMat d ℂ) :
    Tendsto (internalEnergy H) atTop (𝓝 (groundEnergy H)) := by
  rw [← groundState_energy H]
  have h := MState.toMat_IsEmbedding.tendsto_nhds_iff.mp (gibbs_cold H)
  exact h.inner tendsto_const_nhds

theorem entropy_cold (H : HermitianMat d ℂ) :
    Tendsto (fun β => Sᵥₙ (gibbs H β)) atTop (𝓝 (Real.log (degeneracy H))) := by
  rw [← residual_entropy H]
  exact (Sᵥₙ_continuous.tendsto _).comp (gibbs_cold H)

theorem freeEnergy_cold (H : HermitianMat d ℂ) :
    Tendsto (fun β => freeEnergy H β (gibbs H β)) atTop (𝓝 (groundEnergy H)) := by
  have h := (energy_cold H).sub ((entropy_cold H).div_atTop tendsto_id)
  rw [sub_zero] at h
  exact h

theorem gibbs_continuous (H : HermitianMat d ℂ) : Continuous (gibbs H) := by
  apply continuous_iff_continuousAt.mpr
  intro β
  rw [ContinuousAt, MState.toMat_IsEmbedding.tendsto_nhds_iff]
  simp only [Function.comp_def, gibbs_expansion]
  exact tendsto_finsetSum Finset.univ fun i _ =>
    (boltzmann_deriv H β i).continuousAt.tendsto.smul tendsto_const_nhds

theorem gibbs_hot (H : HermitianMat d ℂ) :
    Tendsto (gibbs H) (𝓝 0) (𝓝 MState.uniform) := by
  rw [← gibbs_zero H]
  exact (gibbs_continuous H).tendsto 0

theorem inverseTemperature_cold {k : ℝ} (hk : 0 < k) :
    Tendsto (inverseTemperature k) (𝓝[>] 0) atTop := by
  unfold inverseTemperature
  simp only [mul_inv]
  exact tendsto_inv_nhdsGT_zero.const_mul_atTop (inv_pos.mpr hk)

theorem inverseTemperature_hot {k : ℝ} (hk : 0 < k) :
    Tendsto (inverseTemperature k) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop hk)

theorem zero_temperature (H : HermitianMat d ℂ) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun T => gibbs H (inverseTemperature k T)) (𝓝[>] 0) (𝓝 (groundState H)) :=
  (gibbs_cold H).comp (inverseTemperature_cold hk)

theorem infinite_temperature (H : HermitianMat d ℂ) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun T => gibbs H (inverseTemperature k T)) atTop (𝓝 MState.uniform) :=
  (gibbs_hot H).comp (inverseTemperature_hot hk)

theorem entropy_zero_temperature (H : HermitianMat d ℂ) {k : ℝ} (hk : 0 < k) :
    Tendsto (entropyAt H k) (𝓝[>] 0) (𝓝 (k * Real.log (degeneracy H))) :=
  ((entropy_cold H).comp (inverseTemperature_cold hk)).const_mul k

theorem entropy_infinite_temperature (H : HermitianMat d ℂ) {k : ℝ} (hk : 0 < k) :
    Tendsto (entropyAt H k) atTop (𝓝 (k * Real.log (Fintype.card d))) := by
  rw [← (entropy_dimension_eq_iff (MState.uniform (d := d))).mpr rfl]
  exact ((Sᵥₙ_continuous.tendsto _).comp (infinite_temperature H hk)).const_mul k

end QM.Thermal
end
