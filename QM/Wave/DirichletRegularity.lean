module

public import QM.Wave.DirichletGraph
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# The second derivative on the closed Dirichlet domain

Lebesgue differentiation of the integrated equation gives a classical
second derivative almost everywhere. Its L² class, times the kinetic
coefficient, is precisely the action of the self-adjoint Hamiltonian.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace QM.Wave.Well

variable (Q : Well)

theorem state_integrable (χ : Q.State) : IntegrableOn (⇑χ) (Ioc 0 Q.length) volume := by
  let _ : IsFiniteMeasure Q.measure := ⟨by
    rw [measure, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact measure_Ioc_lt_top⟩
  exact (Lp.memLp χ).integrable (by norm_num)

private theorem ae_primitive_derivative (χ : Q.State) :
    ∀ᵐ x ∂Q.measure, x ∈ Ioo 0 Q.length ∧
      HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, χ t) (χ x) x := by
  have hi : IntervalIntegrable (⇑χ) volume 0 Q.length :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Q.length_pos.le).mpr (Q.state_integrable χ)
  have hd := hi.ae_hasDerivAt_integral
  rw [uIcc_of_le Q.length_pos.le] at hd
  apply (ae_restrict_iff' (μ := volume) (s := Ioc 0 Q.length) measurableSet_Ioc).mpr
  filter_upwards [hd, show ∀ᵐ x : ℝ ∂volume, x ≠ Q.length by simp [ae_iff]] with x hx hne h
  exact ⟨⟨h.1, lt_of_le_of_ne h.2 hne⟩, hx (Ioc_subset_Icc_self h) 0
    (left_mem_Icc.mpr Q.length_pos.le)⟩

private theorem primitive_formula (ψ : Q.hamiltonian.op.domain) {x : ℝ}
    (hx : x ∈ Icc 0 Q.length) :
    deriv (Q.representative ψ) x = Q.kineticFactor⁻¹ *
      (∫ y in (0 : ℝ)..x, Q.hamiltonian.op ψ y) + deriv (Q.representative ψ) 0 := by
  rw [← Q.representative_primitive ψ hx, inv_mul_cancel_left₀ Q.kineticFactor_ne_zero,
    sub_add_cancel]

/-- The second derivative exists at almost every point of the interval and
equals the unscaled Hamiltonian image. -/
theorem representative_second_derivative (ψ : Q.hamiltonian.op.domain) :
    ∀ᵐ x ∂Q.measure, HasDerivAt (deriv (Q.representative ψ))
      (Q.kineticFactor⁻¹ * Q.hamiltonian.op ψ x) x := by
  filter_upwards [Q.ae_primitive_derivative (Q.hamiltonian.op ψ)] with x hx
  have hd := (hx.2.const_mul Q.kineticFactor⁻¹).add_const (deriv (Q.representative ψ) 0)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1.1 hx.1.2] with y hy
  exact Q.primitive_formula ψ (Ioo_subset_Icc_self hy)

/-- The differential expression acts on the canonical representative
throughout the closed domain. -/
theorem hamiltonian_differential_ae (ψ : Q.hamiltonian.op.domain) :
    ⇑(Q.hamiltonian.op ψ) =ᵐ[Q.measure] Q.differential (Q.representative ψ) := by
  filter_upwards [Q.representative_second_derivative ψ] with x hx
  change _ = Q.kineticFactor * deriv (deriv (Q.representative ψ)) x
  rw [hx.deriv, mul_inv_cancel_left₀ Q.kineticFactor_ne_zero]

theorem representative_second_memLp (ψ : Q.hamiltonian.op.domain) :
    MemLp (deriv (deriv (Q.representative ψ))) 2 Q.measure := by
  refine ((Lp.memLp (Q.hamiltonian.op ψ)).const_mul Q.kineticFactor⁻¹).ae_eq ?_
  filter_upwards [Q.representative_second_derivative ψ] with x hx
  exact hx.deriv.symm

private theorem primitive_ac (χ : Q.State) :
    AbsolutelyContinuousOnInterval (fun x => ∫ y in (0 : ℝ)..x, χ y) 0 Q.length := by
  have hi : Integrable (⇑χ) Q.measure := Q.state_integrable χ
  have hr : IntervalIntegrable (fun x => (χ x).re) volume 0 Q.length :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Q.length_pos.le).mpr hi.re
  have hm : IntervalIntegrable (fun x => (χ x).im) volume 0 Q.length :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Q.length_pos.le).mpr hi.im
  have hr' := Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval
    (hr.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  have hm' := Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval
    (hm.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  refine (hr'.add (hm'.const_smul Complex.I)).congr ?_
  rw [uIcc_of_le Q.length_pos.le]
  intro x hx
  change ((∫ y in (0 : ℝ)..x, (χ y).re : ℝ) : ℂ) +
    Complex.I * ((∫ y in (0 : ℝ)..x, (χ y).im : ℝ) : ℂ) = ∫ y in (0 : ℝ)..x, χ y
  simp only [intervalIntegral.integral_of_le hx.1]
  have hix : IntegrableOn (⇑χ) (Ioc 0 x) volume :=
    (Q.state_integrable χ).mono_set (Ioc_subset_Ioc_right hx.2)
  have hre : (∫ y in Ioc 0 x, (χ y).re) = (∫ y in Ioc 0 x, χ y).re := integral_re hix
  have him : (∫ y in Ioc 0 x, (χ y).im) = (∫ y in Ioc 0 x, χ y).im := integral_im hix
  rw [hre, him, mul_comm Complex.I, Complex.re_add_im]

private theorem ac_ae_differentiable {g : ℝ → ℂ}
    (hg : AbsolutelyContinuousOnInterval g 0 Q.length) :
    ∀ᵐ x ∂Q.measure, DifferentiableAt ℝ g x := by
  have hr := (Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hg).ae_differentiableAt
  have hm := (Complex.imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hg).ae_differentiableAt
  rw [uIcc_of_le Q.length_pos.le] at hr hm
  apply (ae_restrict_iff' (μ := volume) (s := Ioc 0 Q.length) measurableSet_Ioc).mpr
  filter_upwards [hr, hm] with x hx hy h
  have hre := Complex.ofRealCLM.differentiableAt.comp x (hx (Ioc_subset_Icc_self h))
  have him := Complex.ofRealCLM.differentiableAt.comp x (hy (Ioc_subset_Icc_self h))
  have he : (fun y => ((g y).re : ℂ) + ((g y).im : ℂ) * Complex.I) = g :=
    funext fun y => Complex.re_add_im _
  rw [← he]
  exact hre.add (him.mul_const Complex.I)

/-- The classical boundary and regularity conditions on a representative of
the given L² class. Absolute continuity rules out singular derivatives. -/
def RegularRepresentative (ψ : Q.State) (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ 1 f ∧ ⇑ψ =ᵐ[Q.measure] f ∧ f 0 = 0 ∧ f Q.length = 0 ∧
    AbsolutelyContinuousOnInterval (deriv f) 0 Q.length

theorem representative_regular (ψ : Q.hamiltonian.op.domain) :
    Q.RegularRepresentative (ψ : Q.State) (Q.representative ψ) := by
  refine ⟨Q.representative_C1 ψ, Q.representative_ae ψ, Q.representative_left ψ,
    Q.representative_right ψ, ?_⟩
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => deriv (Q.representative ψ) 0)
      0 Q.length := contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  have hp := (Q.primitive_ac (Q.hamiltonian.op ψ)).const_smul Q.kineticFactor⁻¹
  refine (hp.add hc).congr ?_
  rw [uIcc_of_le Q.length_pos.le]
  exact fun _ hx => (Q.primitive_formula ψ hx).symm

private theorem regular_differential_pair {ψ χ : Q.State} {f : ℝ → ℂ}
    (hf : Q.RegularRepresentative ψ f) (hχ : ⇑χ =ᵐ[Q.measure] Q.differential f) :
    Q.DifferentialPair ψ χ := by
  obtain ⟨hC, hψ, h₀, hL, hac⟩ := hf
  refine ⟨f, hC, hψ, h₀, hL, ?_⟩
  let V := fun x => Q.kineticFactor * deriv f x - ∫ t in (0 : ℝ)..x, χ t
  have hv : AbsolutelyContinuousOnInterval V 0 Q.length :=
    (hac.const_smul Q.kineticFactor).sub (Q.primitive_ac χ)
  have hd : ∀ᵐ x ∂Q.measure, HasDerivAt V 0 x := by
    filter_upwards [Q.ae_primitive_derivative χ, Q.ac_ae_differentiable hac, hχ]
      with x hx hy he
    have h := (hy.hasDerivAt.const_mul Q.kineticFactor).sub hx.2
    change χ x = Q.kineticFactor * deriv (deriv f) x at he
    rw [← he, sub_self] at h
    exact h
  have hd' : ∀ᵐ x ∂volume, x ∈ uIcc 0 Q.length → HasDerivAt V 0 x := by
    rw [uIcc_of_le Q.length_pos.le]
    have h := (ae_restrict_iff' (μ := volume) (s := Ioc 0 Q.length) measurableSet_Ioc).mp hd
    filter_upwards [h, show ∀ᵐ x : ℝ ∂volume, x ≠ 0 by simp [ae_iff]] with x hx hne hmem
    exact hx ⟨lt_of_le_of_ne hmem.1 hne.symm, hmem.2⟩
  obtain ⟨C, hC⟩ := hv.const_of_ae_hasDerivAt_zero hd'
  rw [uIcc_of_le Q.length_pos.le] at hC
  intro x hx
  have he := (hC x hx).trans (hC 0 (left_mem_Icc.mpr Q.length_pos.le)).symm
  unfold V at he
  rw [intervalIntegral.integral_same] at he
  rw [mul_sub, sub_eq_sub_iff_sub_eq_sub.mp he, sub_zero]

/-- The graph of the self-adjoint square-well Hamiltonian, stated using
ordinary derivatives of representatives. The second derivative is interpreted
almost everywhere, and the boundary conditions hold pointwise. -/
theorem graph_iff_regular (ψ χ : Q.State) :
    (ψ, χ) ∈ Q.hamiltonian.op.graph ↔
      ∃ f : ℝ → ℂ, Q.RegularRepresentative ψ f ∧ ⇑χ =ᵐ[Q.measure] Q.differential f := by
  constructor
  · intro hg
    have hψ := LinearPMap.mem_domain_of_mem_graph hg
    rw [(LinearPMap.image_iff hψ).mpr hg]
    exact ⟨_, Q.representative_regular ⟨ψ, hψ⟩, Q.hamiltonian_differential_ae _⟩
  · rintro ⟨f, hf, hχ⟩
    exact (Q.graph_iff_differential_pair ψ χ).mpr (Q.regular_differential_pair hf hχ)

/-- Exact Dirichlet domain. There is a C¹ representative vanishing at the
walls whose derivative is absolutely continuous on the closed interval
and whose second derivative belongs to L². -/
theorem domain_iff_regular (ψ : Q.State) :
    ψ ∈ Q.hamiltonian.op.domain ↔
      ∃ f : ℝ → ℂ, Q.RegularRepresentative ψ f ∧ MemLp (deriv (deriv f)) 2 Q.measure := by
  constructor
  · intro hψ
    exact ⟨_, Q.representative_regular ⟨ψ, hψ⟩, Q.representative_second_memLp _⟩
  · rintro ⟨f, hf, hm⟩
    have hd : MemLp (Q.differential f) 2 Q.measure := hm.const_mul Q.kineticFactor
    exact LinearPMap.mem_domain_of_mem_graph
      ((Q.graph_iff_regular ψ (hd.toLp _)).mpr ⟨f, hf, hd.coeFn_toLp⟩)

end QM.Wave.Well
