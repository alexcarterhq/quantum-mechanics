/-
The maximal momentum and energy observables and the free Schrödinger equation.
-/
module

public import QM.Wave.Fourier
public import Physlib.QuantumMechanics.Hamiltonian.Basic
public import Physlib.QuantumMechanics.Operators.SpaceD.Multiplication
public import Physlib.QuantumMechanics.Operators.SpectralTheory.SelfAdjoint

/-!
# The free self-adjoint Hamiltonian

The position operator multiplies by the coordinate. Physical momentum and
kinetic energy multiply by real functions in Fourier space. We use the maximal
L² domains for all three and obtain self-adjointness by unitary transport of
Physlib's multiplication theorem. The earlier explicit free propagator then
solves the Schrödinger equation in Hilbert norm on the Hamiltonian domain.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics

namespace QM.Wave

/-- Identify L² on the real line with L² on Physlib's one-dimensional space. -/
def coordinates : Hilbert ≃ₗᵢ[ℂ] SpaceDHilbertSpace 1 where
  __ := Lp.compMeasurePreservingₗ (E := ℂ) (p := 2) ℂ Space.oneEquiv
    Space.oneEquiv_measurePreserving
  invFun := Lp.compMeasurePreserving Space.oneEquiv.symm Space.oneEquiv_symm_measurePreserving
  left_inv ψ := by
    change Lp.compMeasurePreserving _ Space.oneEquiv_symm_measurePreserving
      (Lp.compMeasurePreserving _ Space.oneEquiv_measurePreserving ψ) = ψ
    rw [← Lp.compMeasurePreserving_comp_apply]
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving _ _).trans ?_
    filter_upwards with x
    simp
  right_inv ψ := by
    change Lp.compMeasurePreserving _ Space.oneEquiv_measurePreserving
      (Lp.compMeasurePreserving _ Space.oneEquiv_symm_measurePreserving ψ) = ψ
    rw [← Lp.compMeasurePreserving_comp_apply]
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving _ _).trans ?_
    filter_upwards with x
    simp
  norm_map' ψ := Lp.norm_compMeasurePreserving ψ Space.oneEquiv_measurePreserving

theorem coordinates_ae (ψ : Hilbert) :
    coordinates ψ =ᵐ[volume] ψ ∘ Space.oneEquiv :=
  Lp.coeFn_compMeasurePreserving ψ Space.oneEquiv_measurePreserving

theorem coordinates_symm_ae (ψ : SpaceDHilbertSpace 1) :
    coordinates.symm ψ =ᵐ[volume] ψ ∘ Space.oneEquiv.symm :=
  Lp.coeFn_compMeasurePreserving ψ Space.oneEquiv_symm_measurePreserving

/-- Multiplication by a real-valued function on its maximal L² domain. -/
def diagonal (g : ℝ → ℝ) : Hilbert →ₗ.[ℂ] Hilbert :=
  coordinates.symm.unitaryConj (SpaceDHilbertSpace.mulOperator volume
    (fun x : Space 1 => (g (Space.oneEquiv x) : ℂ)))

theorem diagonal_selfAdjoint {g : ℝ → ℝ} (hg : Continuous g) :
    IsSelfAdjoint (diagonal g) := by
  apply LinearPMap.unitaryConj_isSelfAdjoint
  apply SpaceDHilbertSpace.mulOperator_isSelfAdjoint_ofReal
  · exact (Complex.continuous_ofReal.comp (hg.comp Space.oneEquiv.continuous)).aestronglyMeasurable
  · funext x
    simp

/-- Domain membership is precisely square integrability of the product. -/
theorem mem_diagonal_iff {g : ℝ → ℝ} {ψ : Hilbert} :
    ψ ∈ (diagonal g).domain ↔ MemLp (fun x => (g x : ℂ) * ψ x) 2 volume := by
  change MemLp (fun x : Space 1 => (g (Space.oneEquiv x) : ℂ) * coordinates ψ x) 2 volume ↔ _
  have he : (fun x : Space 1 => (g (Space.oneEquiv x) : ℂ) * coordinates ψ x) =ᵐ[volume]
      (fun x => (g x : ℂ) * ψ x) ∘ Space.oneEquiv := by
    filter_upwards [coordinates_ae ψ] with x hx
    simp only [hx, Function.comp_apply]
  rw [memLp_congr_ae he]
  constructor
  · intro h
    refine (h.comp_measurePreserving Space.oneEquiv_symm_measurePreserving).ae_eq ?_
    filter_upwards with x
    simp
  · intro h
    exact h.comp_measurePreserving Space.oneEquiv_measurePreserving

theorem diagonal_apply_ae {g : ℝ → ℝ} (ψ : Hilbert) (hψ : ψ ∈ (diagonal g).domain) :
    diagonal g ⟨ψ, hψ⟩ =ᵐ[volume] fun x => (g x : ℂ) * ψ x := by
  let M := SpaceDHilbertSpace.mulOperator volume (fun x : Space 1 => (g (Space.oneEquiv x) : ℂ))
  let v : M.domain := ⟨coordinates ψ, hψ⟩
  have hM : M v =ᵐ[volume] (fun x => (g x : ℂ) * ψ x) ∘ Space.oneEquiv := by
    refine (SpaceDHilbertSpace.mulOperator_apply_ae v).trans ?_
    filter_upwards [coordinates_ae ψ] with x hx
    change (g (Space.oneEquiv x) : ℂ) * coordinates ψ x = _
    simp only [hx, Function.comp_apply]
  refine (coordinates_symm_ae (M v)).trans ?_
  refine (Space.oneEquiv_symm_measurePreserving.quasiMeasurePreserving.ae_eq_comp hM).trans ?_
  filter_upwards with x
  simp

/-- The position observable on the maximal domain of multiplication by `x`. -/
def position : Hilbert →ₗ.[ℂ] Hilbert := diagonal id

theorem position_selfAdjoint : IsSelfAdjoint position := diagonal_selfAdjoint continuous_id

namespace FreeParticle

variable (P : QM.Wave.FreeParticle)

/-- The self-adjoint momentum observable on position-space L². -/
def momentumOperator : Hilbert →ₗ.[ℂ] Hilbert :=
  fourier.symm.unitaryConj (diagonal P.momentum)

theorem momentumOperator_selfAdjoint : IsSelfAdjoint P.momentumOperator :=
  LinearPMap.unitaryConj_isSelfAdjoint (diagonal_selfAdjoint P.momentum_continuous) _

theorem mem_momentum_domain_iff {ψ : Hilbert} :
    ψ ∈ P.momentumOperator.domain ↔
      MemLp (fun k => (P.momentum k : ℂ) * fourier ψ k) 2 volume :=
  mem_diagonal_iff

/-- The free Hamiltonian with the full domain of the Fourier multiplier `p²/(2m)`. -/
def hamiltonian : Hamiltonian Hilbert where
  op := fourier.symm.unitaryConj (diagonal P.energy)
  isSelfAdjoint_op := LinearPMap.unitaryConj_isSelfAdjoint
    (diagonal_selfAdjoint P.energy_continuous) _

theorem mem_hamiltonian_domain_iff {ψ : Hilbert} :
    ψ ∈ P.hamiltonian.op.domain ↔
      MemLp (fun k => (P.energy k : ℂ) * fourier ψ k) 2 volume :=
  mem_diagonal_iff

theorem fourier_hamiltonian_ae {ψ : Hilbert} (hψ : ψ ∈ P.hamiltonian.op.domain) :
    fourier (P.hamiltonian.op ⟨ψ, hψ⟩) =ᵐ[volume]
      fun k => (P.energy k : ℂ) * fourier ψ k := by
  change fourier (fourier.symm (diagonal P.energy ⟨fourier ψ, hψ⟩)) =ᵐ[volume] _
  rw [fourier.apply_symm_apply]
  exact diagonal_apply_ae _ _

theorem packet_mem_momentum_domain (K : ℝ) : packet K ∈ P.momentumOperator.domain := by
  rw [mem_momentum_domain_iff, fourier_packet]
  exact bandVector_mul_memLp K (Complex.continuous_ofReal.comp P.momentum_continuous)

theorem packet_mem_hamiltonian_domain (K : ℝ) : packet K ∈ P.hamiltonian.op.domain := by
  rw [mem_hamiltonian_domain_iff, fourier_packet]
  exact bandVector_mul_memLp K (Complex.continuous_ofReal.comp P.energy_continuous)

/-- Free evolution leaves the maximal Hamiltonian domain invariant. -/
theorem propagator_mem_domain {ψ : Hilbert} (hψ : ψ ∈ P.hamiltonian.op.domain) (t : ℝ) :
    P.propagator t ψ ∈ P.hamiltonian.op.domain := by
  rw [mem_hamiltonian_domain_iff, fourier_propagator]
  refine (P.evolve_memLp t (P.mem_hamiltonian_domain_iff.mp hψ)).ae_eq ?_
  filter_upwards [P.frequencyFlow_ae t (fourier ψ)] with k hk
  simp only [hk, evolve, mul_left_comm]

/-- The strong derivative of an orbit on the operator domain is `(-i/ℏ) H ψ(t)`. -/
theorem propagator_derivative {ψ : Hilbert} (hψ : ψ ∈ P.hamiltonian.op.domain) (t : ℝ) :
    HasDerivAt (fun u => P.propagator u ψ)
      ((-Complex.I / P.hbar) • P.hamiltonian.op ⟨P.propagator t ψ, P.propagator_mem_domain hψ t⟩)
      t := by
  have hv : MemLp (P.velocity (fourier ψ)) 2 volume :=
    (P.mem_hamiltonian_domain_iff.mp hψ).const_mul (-Complex.I / (P.hbar : ℂ))
  let χ := P.hamiltonian.op ⟨P.propagator t ψ, P.propagator_mem_domain hψ t⟩
  have he : fourier.symm (P.frequencyFlow t (hv.toLp (P.velocity (fourier ψ)))) =
      (-Complex.I / P.hbar) • χ := by
    apply fourier.injective
    rw [fourier.apply_symm_apply, map_smul]
    apply Lp.ext
    have hχ : fourier χ =ᵐ[volume] fun k =>
        (P.energy k : ℂ) * fourier (P.propagator t ψ) k :=
      P.fourier_hamiltonian_ae (P.propagator_mem_domain hψ t)
    filter_upwards [P.frequencyFlow_ae t (hv.toLp (P.velocity (fourier ψ))), hv.coeFn_toLp,
      Lp.coeFn_smul (-Complex.I / (P.hbar : ℂ)) (fourier χ), hχ, P.frequencyFlow_ae t (fourier ψ)]
      with k h₁ h₂ h₃ h₄ h₅
    simp only [h₁, h₃, Pi.smul_apply, smul_eq_mul, h₄, fourier_propagator, h₅, evolve, h₂,
      velocity]
    ring
  exact he ▸ P.propagator_hasDerivAt ψ hv t

/-- The free Schrödinger equation in L², with the sign and units explicit. -/
theorem schrodinger {ψ : Hilbert} (hψ : ψ ∈ P.hamiltonian.op.domain) (t : ℝ) :
    (Complex.I * P.hbar) • deriv (fun u => P.propagator u ψ) t =
      P.hamiltonian.op ⟨P.propagator t ψ, P.propagator_mem_domain hψ t⟩ := by
  rw [(P.propagator_derivative hψ t).deriv, smul_smul]
  have hh : (P.hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hbar_pos.ne'
  have he : (Complex.I * P.hbar) * (-Complex.I / P.hbar) = 1 := by
    rw [← mul_div_assoc]
    apply (div_eq_one_iff_eq hh).mpr
    calc
      _ = -(Complex.I ^ 2) * P.hbar := by ring
      _ = _ := by rw [Complex.I_sq, neg_neg, one_mul]
  rw [he, one_smul]

end FreeParticle
end QM.Wave

end
