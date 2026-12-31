module

public import QM.Coulomb.Compact.Range
public import QM.Coulomb.Compact.Relative

/-!
# Negative shifts of the Coulomb Hamiltonian

The Fourier symbol of K − E is bounded below by −E when E < 0.
Consequently, a bounded sequence whose full residual (H − E)u tends
to zero has a strongly convergent subsequence. The argument on the
closed domain requires no pointwise representative of u.
-/

@[expose] public section
noncomputable section

namespace QM.Coulomb.Compact

open QuantumMechanics SpaceDHilbertSpace Space MeasureTheory Filter Constants
open scoped SchwartzMap FourierTransform InnerProductSpace Topology

variable (Q : SpaceDQuantumSystem 3) {E : ℝ}

theorem schwartz_shift_bound (hE : E < 0) (f : 𝓢(Space 3, ℂ)) :
    ‖schwartzIncl volume f‖ ≤ (-E)⁻¹ *
      ‖Q.kineticOperator ⟨_, schwartz_kinetic Q f⟩ - (E : ℂ) • schwartzIncl volume f‖ := by
  obtain ⟨g, hg, hsym⟩ := kinetic_symbol Q f
  rw [hg, ← (fourierUnitary 3).norm_map (_ - _),
    ← (fourierUnitary 3).norm_map (schwartzIncl volume f), map_sub, map_smul,
    fourierUnitary_apply, fourierUnitary_apply, schwartzIncl_fourier_eq,
    schwartzIncl_fourier_eq, ← map_smul, ← map_sub]
  apply schwartz_norm_mono (inv_nonneg.mpr (neg_nonneg.mpr hE.le))
  intro p
  rw [_root_.sub_apply, _root_.smul_apply, smul_eq_mul, hsym, ← sub_mul,
    ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    le_inv_mul_iff₀ (neg_pos.mpr hE)]
  have hl : -E ≤ kineticValue Q p - E := by
    rw [sub_eq_add_neg]
    exact le_add_of_nonneg_left (symbol_nonneg Q p)
  exact mul_le_mul_of_nonneg_right (hl.trans (le_abs_self _)) (norm_nonneg _)

theorem kinetic_core_shift_bound (hE : E < 0) (u : Q.kineticOperator.domain) :
    ‖(u : SpaceDHilbertSpace 3)‖ ≤ (-E)⁻¹ *
      ‖Q.kineticOperator u - (E : ℂ) • (u : SpaceDHilbertSpace 3)‖ := by
  obtain ⟨f, hf⟩ : ∃ f, schwartzIncl volume f = (u : SpaceDHilbertSpace 3) :=
    (kinetic_domain Q).le u.property
  have hu : (⟨_, schwartz_kinetic Q f⟩ : Q.kineticOperator.domain) = u := Subtype.ext hf
  have h := schwartz_shift_bound Q hE f
  rw [hu, hf] at h
  exact h

/-- The inverse estimate survives graph closure. -/
theorem kinetic_shift_bound (hE : E < 0) (u : Q.kineticOperator.closure.domain) :
    ‖(u : SpaceDHilbertSpace 3)‖ ≤ (-E)⁻¹ *
      ‖Q.kineticOperator.closure u - (E : ℂ) • (u : SpaceDHilbertSpace 3)‖ := by
  obtain ⟨v, hx, hy⟩ := graph_approximation (kinetic_essential Q).isClosable u
  exact le_of_tendsto_of_tendsto' hx.norm
    ((hy.sub (hx.const_smul (E : ℂ))).norm.const_mul ((-E)⁻¹))
    (fun n => kinetic_core_shift_bound Q hE (v n))

theorem kinetic_shift_cauchy (hE : E < 0) (u : ℕ → Q.kineticOperator.closure.domain)
    (hc : CauchySeq (fun n =>
      Q.kineticOperator.closure (u n) - (E : ℂ) • (u n : SpaceDHilbertSpace 3))) :
    CauchySeq (fun n => (u n : SpaceDHilbertSpace 3)) := by
  have ht := (cauchySeq_iff_tendsto_dist_atTop_0.mp hc).const_mul ((-E)⁻¹)
  rw [mul_zero] at ht
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => dist_nonneg) (fun ij => ?_)
  have h := kinetic_shift_bound Q hE (u ij.1 - u ij.2)
  rw [Submodule.coe_sub, LinearPMap.map_sub, smul_sub, sub_sub_sub_comm] at h
  simpa only [dist_eq_norm_sub] using h

variable (H : HydrogenAtom 3)

/-- If the residuals for a negative energy are Cauchy, preimages bounded
in Hilbert norm have a strongly convergent subsequence. -/
theorem preimage_subsequence (hE : E < 0) (u : ℕ → (hamiltonian H).domain)
    {R : ℝ} (hu : ∀ n, ‖(u n : SpaceDHilbertSpace 3)‖ ≤ R)
    (hc : CauchySeq (fun n =>
      hamiltonian H (u n) - (E : ℂ) • (u n : SpaceDHilbertSpace 3))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (fun n => (u (φ n) : SpaceDHilbertSpace 3)) := by
  obtain ⟨S, hs⟩ := hc.isBounded_range.exists_norm_le
  have hb (n : ℕ) : ‖hamiltonian H (u n)‖ ≤ S + ‖(E : ℂ)‖ * R := by
    let x := (u n : SpaceDHilbertSpace 3)
    have h : ‖hamiltonian H (u n) - (E : ℂ) • x‖ ≤ S := hs _ ⟨n, rfl⟩
    have hw := norm_add_le (hamiltonian H (u n) - (E : ℂ) • x) ((E : ℂ) • x)
    rw [sub_add_cancel, norm_smul] at hw
    exact hw.trans (add_le_add h (mul_le_mul_of_nonneg_left (hu n) (norm_nonneg _)))
  obtain ⟨φ, hφ, hv⟩ := relative_hamiltonian H u R _ hu hb
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (hc.comp_tendsto hφ.tendsto_atTop)
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hv
  refine ⟨φ, hφ, kinetic_shift_cauchy H.toSpaceDQuantumSystem hE
    (fun n => Submodule.inclusion (domain_eq_kinetic H).le (u (φ n))) ?_⟩
  suffices h : Tendsto (fun n => kineticPart H (u (φ n)) -
      (E : ℂ) • (u (φ n) : SpaceDHilbertSpace 3)) atTop (𝓝 (y - z)) from h.cauchySeq
  refine (hy.sub hz).congr fun n => ?_
  change hamiltonian H (u (φ n)) - _ - potentialPart H (u (φ n)) = _
  rw [decompose, sub_right_comm, add_sub_cancel_right]

theorem negative_compactAtZero (hE : E < 0) :
    CompactAtZero (hamiltonian H - (E : ℂ) • 1) := by
  intro u hu ht
  exact preimage_subsequence H hE (fun n => ⟨(u n).val, (u n).property.1⟩) hu ht.cauchySeq

end QM.Coulomb.Compact

end
