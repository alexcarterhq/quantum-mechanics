module

public import QM.Coulomb.SturmAtom
public import QM.Coulomb.Compact.Relative
public import QM.WaveOperators.Detection

/-!
# Bounded position measurements on the Coulomb graph
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics SpaceDHilbertSpace MeasureTheory Filter Constants
open scoped InnerProductSpace Topology

open WaveOperators
local notation "X" => SpaceDHilbertSpace 3
variable (H : HydrogenAtom 3) {E : Set (Space 3)} (hE : MeasurableSet E)

/-- Use the auxiliary coupling one, including when the actual coupling
vanishes. On every ball its absolute value is bounded away from zero
apart from the null set at the origin. -/
theorem detector_bound {R : ℝ} (hR : 0 < R) (he : E ⊆ Metric.closedBall 0 R)
    (u : (recouple H 1).potentialOperator.domain) :
    ‖detector hE u.val‖ ≤ R * ‖(recouple H 1).potentialOperator u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [detector_ae hE (u : X),
    PhyslibAlpha.Hydrogen.potentialOperator_apply_ae (recouple H 1) u,
    show ∀ᵐ x : Space 3 ∂volume, x ≠ 0 by simp [ae_iff]] with x hx hv hn
  rw [hx]
  by_cases h : x ∈ E
  · rw [Set.indicator_of_mem h]
    change (recouple H 1).potentialOperator u x =
      (((recouple H 1).potential x) : ℂ) * (u : X) x at hv
    rw [hv, norm_mul, Complex.norm_real, Real.norm_eq_abs, HydrogenAtom.potential_eq]
    change ‖(u : X) x‖ ≤ R * (|- (1 : ℝ) * ‖x‖⁻¹| * ‖(u : X) x‖)
    rw [neg_one_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), ← mul_assoc]
    have hb : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using he h
    exact le_mul_of_one_le_left (norm_nonneg _) (by
      rw [← div_eq_mul_inv]; exact (one_le_div (norm_pos_iff.mpr hn)).mpr hb)
  rw [Set.indicator_of_notMem h,norm_zero]
  exact mul_nonneg hR.le (norm_nonneg _)

theorem detector_compact (he : Bornology.IsBounded E)
    (u : ℕ → (hamiltonian H).domain) {A B : ℝ}
    (ha : ∀ n, ‖(u n : X)‖ ≤ A) (hb : ∀ n, ‖hamiltonian H (u n)‖ ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (fun n => detector hE (u (φ n)).val) := by
  obtain ⟨R,hR⟩ := he.subset_closedBall 0
  obtain ⟨r,hr⟩ := exists_gt (max R 0)
  have hr' : 0 < r := (le_max_right R 0).trans_lt hr
  have hEr := hR.trans (Metric.closedBall_subset_closedBall ((le_max_left R 0).trans hr.le))
  let v := fun n => Submodule.inclusion (domain_eq_kinetic H).le (u n)
  have hk : ∀ n, ‖(recouple H 1).kineticOperator.closure (v n)‖ ≤
      2 * (B + Compact.relativeConst H * A) :=
    fun n => (Compact.kineticPart_bound H (u n)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hb n)
        (mul_le_mul_of_nonneg_left (ha n) (Compact.relativeConst_pos H).le)) (by norm_num))
  obtain ⟨φ,hφ,hc⟩ := Compact.relative_kinetic (recouple H 1) v _ _ ha hk
  refine ⟨φ,hφ,Metric.cauchySeq_iff.mpr fun ε hε => ?_⟩
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc (ε/r) (div_pos hε hr')
  refine ⟨N,fun m hm n hn => ?_⟩
  let w := fun i => Submodule.inclusion (Compact.domain_inclusion (recouple H 1)) (v (φ i))
  have h := hN m hm n hn
  rw [dist_eq_norm_sub] at h ⊢
  have hd := detector_bound H hE hr' hEr (w m - w n)
  rw [Submodule.coe_sub, map_sub, LinearPMap.map_sub] at hd
  exact hd.trans_lt ((lt_div_iff₀' hr').mp h)

end QM.Coulomb
