module

public import QM.Coulomb.SharpBound
public import QM.Coulomb.Hydrogen
public import Physlib.QuantumMechanics.Operators.SpectralTheory.SelfAdjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The lowest energy of the Coulomb Hamiltonian

A quadratic form bound on a core extends by graph closure. It excludes
lower energies even in the continuous spectrum. Existence of the first
bound state turns the lower bound into a minimum.
-/

@[expose] public section
noncomputable section

namespace QM.Coulomb

open QuantumMechanics SpaceDHilbertSpace Space MeasureTheory Constants
open scoped InnerProductSpace SchwartzMap Laplacian LineDeriv

variable {d : ℕ}

/-- The expectation of kinetic energy on a Schwartz vector, without normalization. -/
theorem kinetic_form (Q : SpaceDQuantumSystem d) (f : 𝓢(Space d, ℂ))
    (hf : schwartzIncl volume f ∈ Q.kineticOperator.domain) :
    (⟪schwartzIncl volume f, Q.kineticOperator ⟨_, hf⟩⟫_ℂ).re =
      coefficient Q * ∑ i, ∫ x, ‖∂[i] f x‖ ^ 2 := by
  have h :
      ⟪schwartzIncl volume f, schwartzIncl volume (Δ f)⟫_ℂ =
        ∫ x, starRingEnd ℂ (f x) * Δ f x := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [SchwartzSubmodule.schwartzEquiv_coe_ae (μ := volume) f,
      SchwartzSubmodule.schwartzEquiv_coe_ae (μ := volume) (Δ f)] with x h₁ h₂
    have h₁' : schwartzIncl volume f x = f x := h₁
    have h₂' : schwartzIncl volume (Δ f) x = Δ f x := h₂
    rw [h₁', h₂', RCLike.inner_apply, mul_comm]
  rw [kinetic_laplacian Q f hf, inner_smul_right, h,
    sum_integral_norm_deriv_sq_eq_schwartzMap, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

variable (H : HydrogenAtom 3)

theorem potential_form (f : 𝓢(Space 3, ℂ))
    (hf : schwartzIncl volume f ∈ H.potentialOperator.domain) :
    ⟪schwartzIncl volume f, H.potentialOperator ⟨_, hf⟩⟫_ℂ =
      ((-H.k * ∫ x, ‖x‖⁻¹ * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  rw [MeasureTheory.L2.inner_def, ← integral_const_mul, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [PhyslibAlpha.Hydrogen.potentialOperator_apply_ae H ⟨_, hf⟩,
    SchwartzSubmodule.schwartzEquiv_coe_ae (μ := volume) f] with x h₁ h₂
  change H.potentialOperator ⟨_, hf⟩ x = (H.potential x : ℂ) * schwartzIncl volume f x at h₁
  have h₂' : schwartzIncl volume f x = f x := h₂
  rw [h₁, h₂', RCLike.inner_apply, mul_assoc, Complex.mul_conj', HydrogenAtom.potential_eq]
  push_cast
  ring

theorem core_form (f : 𝓢(Space 3, ℂ)) (hf : schwartzIncl volume f ∈ H.hamiltonianOperator.domain) :
    (⟪schwartzIncl volume f, H.hamiltonianOperator ⟨_, hf⟩⟫_ℂ).re =
      coefficient H.toSpaceDQuantumSystem * (∑ i, ∫ x, ‖∂[i] f x‖ ^ 2) -
        H.k * ∫ x, ‖x‖⁻¹ * ‖f x‖ ^ 2 := by
  have h := Submodule.mem_inf.mp (show schwartzIncl volume f ∈
    H.kineticOperator.domain ⊓ H.potentialOperator.domain from hf)
  have hop : H.hamiltonianOperator ⟨_, hf⟩ =
      H.kineticOperator ⟨_, h.1⟩ + H.potentialOperator ⟨_, h.2⟩ := rfl
  rw [hop, inner_add_right, Complex.add_re, kinetic_form _ f, potential_form H f,
    Complex.ofReal_re]
  ring

private theorem balance {k c N D V : ℝ} (hk : 0 < k) (hc : 0 < c)
    (h : 2 * V ≤ k / (2 * c) * N + (k / (2 * c))⁻¹ * D) :
    -(k ^ 2 / (4 * c)) * N ≤ c * D - k * V := by
  have hb := mul_le_mul_of_nonneg_left h (div_pos hk two_pos).le
  have he : k / 2 * (k / (2 * c) * N + (k / (2 * c))⁻¹ * D) =
      k ^ 2 / (4 * c) * N + c * D := by
    field_simp
    ring
  rw [he] at hb
  linarith

theorem rydberg_coefficient :
    H.rydbergEnergy = H.k ^ 2 / (4 * coefficient H.toSpaceDQuantumSystem) := by
  have hℏ := ℏ_pos
  have hm := H.hm
  rw [HydrogenAtom.rydbergEnergy_eq, coefficient]
  field_simp
  ring

theorem core_lower_bound (hk : 0 < H.k) (u : H.hamiltonianOperator.domain) :
    -H.rydbergEnergy * ‖(u : SpaceDHilbertSpace 3)‖ ^ 2 ≤
      (⟪(u : SpaceDHilbertSpace 3), H.hamiltonianOperator u⟫_ℂ).re := by
  obtain ⟨x, hx⟩ := u
  have hx' : x ∈ H.kineticOperator.domain :=
    (Submodule.mem_inf.mp (show x ∈ H.kineticOperator.domain ⊓ H.potentialOperator.domain
      from hx)).1
  have hx'' : x ∈ SchwartzSubmodule 3 := kinetic_domain _ ▸ hx'
  obtain ⟨f, rfl⟩ : ∃ f, schwartzIncl volume f = x := hx''
  change -H.rydbergEnergy * ‖schwartzIncl volume f‖ ^ 2 ≤
    (⟪schwartzIncl volume f, H.hamiltonianOperator ⟨_, hx⟩⟫_ℂ).re
  rw [core_form H f, norm_schwartz_sq, rydberg_coefficient]
  have hc := coefficient_pos H.toSpaceDQuantumSystem
  exact balance hk hc (coulomb_form_estimate f (div_pos hk (mul_pos two_pos hc)))

/-- A bound on a core extends to the entire operator domain in the graph topology. -/
theorem lower_bound_closure {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {T : K →ₗ.[ℂ] K} (hc : T.IsClosable) (b : ℝ)
    (hb : ∀ u : T.domain, b * ‖(u : K)‖ ^ 2 ≤ (⟪(u : K), T u⟫_ℂ).re)
    (v : T.closure.domain) :
    b * ‖(v : K)‖ ^ 2 ≤ (⟪(v : K), T.closure v⟫_ℂ).re := by
  let S := {p : K × K | b * ‖p.1‖ ^ 2 ≤ (⟪p.1, p.2⟫_ℂ).re}
  have hs : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  have hi : (T.graph : Set (K × K)) ⊆ S := by
    intro p hp
    obtain ⟨u, rfl⟩ := T.mem_graph_iff'.mp hp
    exact hb u
  have hcl : (T.closure.graph : Set (K × K)) ⊆ S := by
    rw [← hc.graph_closure_eq_closure_graph, Submodule.topologicalClosure_coe]
    exact closure_minimal hi hs
  exact hcl (T.closure.mem_graph v)

theorem lower_bound (hk : 0 < H.k) (v : (hamiltonian H).domain) :
    -H.rydbergEnergy * ‖(v : SpaceDHilbertSpace 3)‖ ^ 2 ≤
      (⟪(v : SpaceDHilbertSpace 3), hamiltonian H v⟫_ℂ).re :=
  lower_bound_closure (essentially_self_adjoint H).isClosable _ (core_lower_bound H hk) v

/-- Each analytically constructed level really belongs to the point spectrum. -/
theorem level_eigenvector (hk : 0 < H.k) (n : ℕ) :
    ∃ v : (hamiltonian H).domain, ‖v‖ = 1 ∧
      (hamiltonian H).IsEigenvector v (H.energyLevel n) := by
  obtain ⟨w, _, hw⟩ := sharp_spectrum_line H hk n
  obtain ⟨hn, hμ⟩ := hw 0
  rw [← energy_formula H n] at hμ
  obtain ⟨hd, he⟩ := (Spectral.law_dirac_iff _ _ _ _ _).mp hμ
  exact ⟨⟨_, hd⟩, hn, he, norm_ne_zero_iff.mp (hn ▸ one_ne_zero)⟩

theorem level_mem_pointSpectrum (hk : 0 < H.k) (n : ℕ) :
    (H.energyLevel n : ℂ) ∈ (hamiltonian H).pointSpectrum := by
  obtain ⟨_, _, he⟩ := level_eigenvector H hk n
  exact he.mem_pointSpectrum

theorem energy_zero_level : H.energyLevel 0 = -H.rydbergEnergy := by
  simp [energy_formula]

/-- The infimum of expectation values is attained. -/
theorem ground_variational (hk : 0 < H.k) :
    IsLeast (LinearPMap.IsSymmetric.realNumericalRange (hamiltonian H)) (-H.rydbergEnergy) := by
  obtain ⟨v, hv, he⟩ := level_eigenvector H hk 0
  constructor
  · refine ⟨_, ⟨v, hv, rfl⟩, ?_⟩
    have hv' : ‖(v : SpaceDHilbertSpace 3)‖ = 1 := hv
    dsimp only
    rw [he.apply_eq, inner_smul_right, inner_self_eq_norm_sq_to_K, hv', energy_zero_level]
    simp
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have hu' : ‖(u : SpaceDHilbertSpace 3)‖ = 1 := hu
    simpa only [hu', one_pow, mul_one] using lower_bound H hk u

/-- No point of the spectrum lies below the first Bohr level. -/
theorem spectrum_bound (hk : 0 < H.k) :
    (hamiltonian H).spectrum ⊆ Complex.ofReal '' Set.Ici (-H.rydbergEnergy) := by
  intro z hz
  obtain ⟨E, rfl⟩ := LinearPMap.IsSelfAdjoint.spectrum_real (closure_self_adjoint H) hz
  refine ⟨E, ?_, rfl⟩
  apply le_of_not_gt
  intro hlt
  have hs := LinearPMap.IsSelfAdjoint.isSymmetric (closure_self_adjoint H)
  have hreg := hs.Iio_subset_regularityDomain (ground_variational H hk).2
    (show (E : ℂ) ∈ Complex.ofReal '' Set.Iio (-H.rydbergEnergy) from ⟨E, hlt, rfl⟩)
  rw [LinearPMap.spectrum_eq, LinearPMap.IsSelfAdjoint.resolventSet'_eq_regularityDomain
    (closure_self_adjoint H)] at hz
  exact hz hreg

/-- The lower spectral endpoint is itself an eigenvalue of the same Hamiltonian. -/
theorem ground_spectrum (hk : 0 < H.k) :
    IsLeast {E : ℝ | (E : ℂ) ∈ (hamiltonian H).spectrum} (-H.rydbergEnergy) := by
  constructor
  · rw [← energy_zero_level H]
    exact (hamiltonian H).pointSpectrum_subset_spectrum (level_mem_pointSpectrum H hk 0)
  · intro E hE
    obtain ⟨F, hF, hFE⟩ := spectrum_bound H hk hE
    exact Complex.ofReal_injective hFE ▸ hF

end QM.Coulomb
