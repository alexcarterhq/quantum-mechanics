module

public import QM.Coulomb.Domain
public import QM.Coulomb.Homogeneity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The Coulomb virial theorem without a dilation-generator assumption

A finite change of scale maps the Hamiltonian domain into itself. Pair
the scaled equation with an eigenvector and cancel the factor s − 1
before taking a strong limit. No derivative of the eigenvector under
dilations is required.
-/

@[expose] public section
noncomputable section

namespace QM.Coulomb

open QuantumMechanics SpaceDHilbertSpace Space Filter MeasureTheory
open scoped InnerProductSpace SchwartzMap Topology

variable (H : HydrogenAtom 3) {s E : ℝ}

private theorem dilate_core (hs : 0 < s) (u : H.hamiltonianOperator.domain) :
    ∃ v : H.hamiltonianOperator.domain,
      (v : SpaceDHilbertSpace 3) = dilation s (u : SpaceDHilbertSpace 3) ∧
      H.hamiltonianOperator v = (s : ℂ)^2 • dilation s (H.hamiltonianOperator u) +
        ((s : ℂ) - (s : ℂ)^2) • dilation s
          (H.potentialOperator (Submodule.inclusion (core_le_potential H) u)) := by
  obtain ⟨x,hx⟩ := u
  have hx' : x ∈ H.kineticOperator.domain := hx.1
  have hxx : x ∈ SchwartzSubmodule 3 := kinetic_domain _ ▸ hx'
  obtain ⟨f,rfl⟩ : ∃ f, schwartzIncl volume f = x := hxx
  have h₁ := schwartz_kinetic H.toSpaceDQuantumSystem (rescale hs f)
  have h₂ := kinetic_le_potential H h₁
  have he := dilation_schwartz hs f
  have hm : dilation s (schwartzIncl volume f) ∈ H.potentialOperator.domain := he.symm ▸ h₂
  have hv : H.potentialOperator ⟨_,h₂⟩ =
      (s : ℂ) • dilation s (H.potentialOperator ⟨schwartzIncl volume f,hx.2⟩) := by
    exact (congrArg H.potentialOperator.toFun
      (show (⟨_,h₂⟩ : H.potentialOperator.domain) = ⟨_,hm⟩ from Subtype.ext he.symm)).trans
        (potential_dilation H hs ⟨_,hx.2⟩ hm)
  refine ⟨⟨_,h₁,h₂⟩, he.symm, ?_⟩
  change H.kineticOperator ⟨_,h₁⟩ + H.potentialOperator ⟨_,h₂⟩ =
    (s : ℂ)^2 • dilation s (H.kineticOperator ⟨_,hx'⟩ +
      H.potentialOperator ⟨schwartzIncl volume f,hx.2⟩) +
    ((s : ℂ) - (s : ℂ)^2) • dilation s (H.potentialOperator ⟨_,hx.2⟩)
  rw [kinetic_dilation _ hs f, hv, map_add, smul_add, sub_smul, add_assoc,
    add_sub_cancel]

/-- Exact finite dilation identity on the full domain of the self-adjoint operator. -/
theorem dilated_hamiltonian (hs : 0 < s) (u : (hamiltonian H).domain)
    (hu : (u : SpaceDHilbertSpace 3) ∈ H.potentialOperator.domain) :
    ∃ hd : dilation s (u : SpaceDHilbertSpace 3) ∈ (hamiltonian H).domain,
      hamiltonian H ⟨_,hd⟩ = (s : ℂ)^2 • dilation s (hamiltonian H u) +
        ((s : ℂ) - (s : ℂ)^2) • dilation s (H.potentialOperator ⟨_,hu⟩) := by
  obtain ⟨v, hv, hx, hy, hz⟩ := core_sequence H u
  choose w hw hq using fun n => dilate_core H hs (v n)
  have hd := (dilation s (d := 3)).continuous
  refine graph_closure_limit (essentially_self_adjoint H).isClosable (v := w) ?_ ?_
  · exact ((hd.tendsto _).comp hx).congr fun n => (hw n).symm
  · have ht := (tendsto_const_nhds (x := (s:ℂ)^2)).smul ((hd.tendsto _).comp hy)
    have hk := (tendsto_const_nhds (x := (s:ℂ)-(s:ℂ)^2)).smul ((hd.tendsto _).comp hz)
    exact (ht.add hk).congr fun n => (hq n).symm

theorem dilation_domain (hs : 0 < s) (u : (hamiltonian H).domain) :
    dilation s (u : SpaceDHilbertSpace 3) ∈ (hamiltonian H).domain := by
  obtain ⟨_,hv,_⟩ := separate_terms H u
  exact (dilated_hamiltonian H hs u hv).choose

/-- Difference quotient with the factor s − 1 cancelled exactly. -/
theorem virial_finite (v u : (hamiltonian H).domain)
    (hev : hamiltonian H v = (E : ℂ) • (v : SpaceDHilbertSpace 3))
    (he : hamiltonian H u = (E : ℂ) • (u : SpaceDHilbertSpace 3))
    (hu : (u : SpaceDHilbertSpace 3) ∈ H.potentialOperator.domain) (hs : 1 < s) :
    ((s:ℂ)+1) * (E:ℂ) * ⟪(v : SpaceDHilbertSpace 3), dilation s u⟫_ℂ =
      (s:ℂ) * ⟪(v : SpaceDHilbertSpace 3), dilation s (H.potentialOperator ⟨_,hu⟩)⟫_ℂ := by
  obtain ⟨hd,hv⟩ := dilated_hamiltonian H (zero_lt_one.trans hs) u hu
  have hh := LinearPMap.IsSelfAdjoint.isSymmetric (closure_self_adjoint H) v ⟨_, hd⟩
  change ⟪hamiltonian H v, dilation s (u : SpaceDHilbertSpace 3)⟫_ℂ =
    ⟪(v : SpaceDHilbertSpace 3), hamiltonian H ⟨_,hd⟩⟫_ℂ at hh
  rw [hv, hev, he, map_smul, inner_smul_left, Complex.conj_ofReal, inner_add_right,
    inner_smul_right, inner_smul_right, inner_smul_right] at hh
  have hn : (s:ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs.ne')
  apply mul_left_cancel₀ hn
  linear_combination -hh

/-- Within an eigenspace the matrix elements of the potential equal twice the energy times the overlaps. -/
theorem virial_pair (v u : (hamiltonian H).domain)
    (hev : hamiltonian H v = (E : ℂ) • (v : SpaceDHilbertSpace 3))
    (he : hamiltonian H u = (E : ℂ) • (u : SpaceDHilbertSpace 3))
    (hu : (u : SpaceDHilbertSpace 3) ∈ H.potentialOperator.domain) :
    ⟪(v : SpaceDHilbertSpace 3), H.potentialOperator ⟨_,hu⟩⟫_ℂ =
      2 * (E:ℂ) * ⟪(v : SpaceDHilbertSpace 3), (u : SpaceDHilbertSpace 3)⟫_ℂ := by
  let x := (u : SpaceDHilbertSpace 3)
  let y := H.potentialOperator ⟨_,hu⟩
  have hs : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 1) (𝓝 (1:ℂ)) := by
    simpa using (Complex.continuous_ofReal.tendsto (1:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have hu' := tendsto_const_nhds (f := 𝓝[>] (1:ℝ)) (x := (v : SpaceDHilbertSpace 3))
  have hl := ((hs.add_const 1).mul_const (E:ℂ)).mul (hu'.inner (𝕜 := ℂ) (dilation_limit x))
  have hr := hs.mul (hu'.inner (𝕜 := ℂ) (dilation_limit y))
  have hid := tendsto_nhds_unique hr (hl.congr' (by
    filter_upwards [self_mem_nhdsWithin] with s h
    exact virial_finite H v u hev he hu h))
  rwa [one_mul, one_add_one_eq_two] at hid

/-- Twice the energy times the squared norm is the potential expectation. -/
theorem virial_potential (u : (hamiltonian H).domain)
    (he : hamiltonian H u = (E : ℂ) • (u : SpaceDHilbertSpace 3))
    (hu : (u : SpaceDHilbertSpace 3) ∈ H.potentialOperator.domain) :
    ⟪(u : SpaceDHilbertSpace 3), H.potentialOperator ⟨_,hu⟩⟫_ℂ =
      2 * (E:ℂ) * (‖(u : SpaceDHilbertSpace 3)‖ : ℂ) ^ 2 := by
  rw [virial_pair H u u he he hu, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal]

end QM.Coulomb
