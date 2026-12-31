module

public import QM.Wave.Kinetic
public import QM.Wave.Plancherel

/-!
# Distributional domains of momentum and free kinetic energy

For any real continuous Fourier multiplier containing the Schwartz space
in its domain, testing in position space against Schwartz vectors determines
the maximal graph. Momentum and the free Hamiltonian then give the first
and second distributional derivatives with all physical constants.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter SchwartzMap FourierTransform
open scoped ComplexInnerProductSpace ComplexConjugate ContDiff

namespace QM.Wave

/-- The Hilbert pairing against a specified representative is an absolutely
convergent integral, independent of the choices of representatives. -/
theorem test_integral {v : Hilbert} {f : ℝ → ℂ} (hv : ⇑v =ᵐ[volume] f) (ψ : Hilbert) :
    Integrable (fun x => conj (f x) * ψ x) ∧
    ⟪v, ψ⟫ = ∫ x, conj (f x) * ψ x := by
  have he : (fun x => ⟪v x, ψ x⟫) =ᵐ[volume] fun x => conj (f x) * ψ x := by
    filter_upwards [hv] with x hx
    rw [hx, RCLike.inner_apply, mul_comm]
  exact ⟨(L2.integrable_inner (𝕜 := ℂ) v ψ).congr he, (L2.inner_def _ _).trans
    (integral_congr_ae he)⟩

/-- Schwartz tests determine a maximal continuous real Fourier multiplier.
The initial state need not be in the operator domain. -/
theorem fourier_multiplier_graph_iff {T : Hilbert →ₗ.[ℂ] Hilbert}
    (ht : T.IsSymmetric) {g : ℝ → ℝ} (hg : Continuous g)
    (hdom : ∀ ψ : Hilbert, ψ ∈ T.domain ↔
      MemLp (fun k => (g k : ℂ) * fourier ψ k) 2 volume)
    (hact : ∀ (ψ : Hilbert) (hψ : ψ ∈ T.domain),
      ⇑(fourier (T ⟨ψ, hψ⟩)) =ᵐ[volume] fun k => (g k : ℂ) * fourier ψ k)
    (htest : ∀ f : 𝓢(ℝ, ℂ), f.toLp 2 volume ∈ T.domain) (ψ χ : Hilbert) :
    (ψ, χ) ∈ T.graph ↔
      ∀ f : 𝓢(ℝ, ℂ), ⟪T ⟨_, htest f⟩, ψ⟫ = ⟪f.toLp 2 volume, χ⟫ := by
  constructor
  · intro h f
    have hψ := LinearPMap.mem_domain_of_mem_graph h
    rw [(LinearPMap.image_iff hψ).mpr h]
    exact ht ⟨_, htest f⟩ ⟨ψ, hψ⟩
  · intro h
    have he : ⇑(fourier χ) =ᵐ[volume] fun k => (g k : ℂ) * fourier ψ k := by
      refine ae_eq_of_integral_contDiff_smul_eq
        ((Lp.memLp _).locallyIntegrable (by norm_num))
        (LocallyIntegrable.continuous_mul (Complex.continuous_ofReal.comp hg)
          ((Lp.memLp _).locallyIntegrable (by norm_num))) ?_
      intro u hu hs
      have hs' : HasCompactSupport (Complex.ofRealCLM ∘ u) := hs.comp_left rfl
      have hu' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ u) := by fun_prop
      let v := hs'.toSchwartzMap hu'
      let f : 𝓢(ℝ, ℂ) := 𝓕⁻ v
      let y := f.toLp 2 volume
      have hv : ⇑(fourier y) =ᵐ[volume] fun k => (u k : ℂ) := by
        have hf : fourier y = (𝓕 f).toLp 2 volume := SchwartzMap.toLp_fourier_eq f
        rw [hf, show 𝓕 f = v from fourier_fourierInv_eq v]
        exact v.coeFn_toLp two_ne_zero volume
      have hT : ⇑(fourier (T ⟨_, htest f⟩)) =ᵐ[volume]
          fun k => (g k : ℂ) * (u k : ℂ) := by
        refine (hact y (htest f)).trans ?_
        filter_upwards [hv] with k hk
        rw [hk]
      have hF : ⟪fourier (T ⟨_, htest f⟩), fourier ψ⟫ = ⟪fourier y, fourier χ⟫ := by
        rw [fourier.inner_map_map, fourier.inner_map_map]
        exact h f
      rw [(test_integral hT (fourier ψ)).2, (test_integral hv (fourier χ)).2] at hF
      simp only [Complex.real_smul]
      simpa only [map_mul, Complex.conj_ofReal, mul_assoc, mul_left_comm] using hF.symm
    have hm := (hdom _).mpr ((Lp.memLp _).ae_eq he)
    exact (LinearPMap.image_iff hm).mp (fourier.injective (Lp.ext
      (he.trans (hact ψ hm).symm)))

namespace FreeParticle

variable (P : FreeParticle)

theorem momentum_schwartz_ae (f : 𝓢(ℝ, ℂ)) :
    ⇑(P.momentumOperator ⟨_, P.momentum_mem_schwartz f⟩) =ᵐ[volume]
      fun x => (-Complex.I * P.hbar) * deriv f x := by
  rw [P.momentum_schwartz]
  exact (P.momentumSchwartz f).coeFn_toLp two_ne_zero volume

/-- The first derivative in the sense of distributions characterizes the
maximal self-adjoint momentum graph on the line. -/
theorem momentum_graph_iff_distributional (ψ χ : Hilbert) :
    (ψ, χ) ∈ P.momentumOperator.graph ↔
      ∀ f : 𝓢(ℝ, ℂ), (∫ x, conj ((-Complex.I * P.hbar) * deriv f x) * ψ x) =
        ∫ x, conj (f x) * χ x := by
  rw [fourier_multiplier_graph_iff
    (LinearPMap.IsSelfAdjoint.isSymmetric P.momentumOperator_selfAdjoint)
    P.momentum_continuous (fun _ => P.mem_momentum_domain_iff)
    (fun _ => P.fourier_momentum_ae) P.momentum_mem_schwartz]
  apply forall_congr'
  intro f
  rw [(test_integral (P.momentum_schwartz_ae f) ψ).2,
    (test_integral (f.coeFn_toLp two_ne_zero volume) χ).2]

/-- The distributional second derivative alone determines the free
Hamiltonian graph. No first derivative is assumed a priori. -/
theorem kinetic_graph_iff_distributional (ψ χ : Hilbert) :
    (ψ, χ) ∈ P.hamiltonian.op.graph ↔
      ∀ f : 𝓢(ℝ, ℂ), (∫ x, conj (-(P.hbar : ℂ) ^ 2 / (2 * P.mass) *
        deriv (deriv f) x) * ψ x) = ∫ x, conj (f x) * χ x := by
  rw [fourier_multiplier_graph_iff
    (LinearPMap.IsSelfAdjoint.isSymmetric P.hamiltonian.isSelfAdjoint_op)
    P.energy_continuous (fun _ => P.mem_hamiltonian_domain_iff)
    (fun _ => P.fourier_hamiltonian_ae) P.hamiltonian_mem_schwartz]
  apply forall_congr'
  intro f
  rw [(test_integral (P.kinetic_schwartz f) ψ).2,
    (test_integral (f.coeFn_toLp two_ne_zero volume) χ).2]

end FreeParticle
end QM.Wave
