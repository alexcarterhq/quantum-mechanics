module

public import QM.Coulomb.Packets
public import QM.Coulomb.Hydrogen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonnegative spectral energies of the three-dimensional Coulomb Hamiltonian

For any target energy choose a narrow Fourier profile around a suitable
momentum. Recentering the profile at zero leaves the position density
unchanged. The free kinetic energy of this recentered packet can be made
arbitrarily small, so the Hardy estimate makes the potential term small
as well. This constructs approximate eigenvectors in the Schwartz core.
-/

@[expose] public section
noncomputable section

namespace QM.Coulomb

open QuantumMechanics SpaceDHilbertSpace Space MeasureTheory Constants
open scoped SchwartzMap FourierTransform InnerProductSpace Topology

theorem kineticValue_surjective {d : ℕ} [NeZero d] (Q : SpaceDQuantumSystem d)
    {E : ℝ} (hE : 0 ≤ E) : ∃ p, kineticValue Q p = E := by
  let u := Real.sqrt (2 * Q.m * E) / (2 * Real.pi * (ℏ : ℝ))
  refine ⟨u • basis (0 : Fin d), ?_⟩
  have hm := Q.hm
  have hh := ℏ_pos
  have hd : 2 * Real.pi * (ℏ : ℝ) ≠ 0 := by positivity
  unfold kineticValue
  rw [Finset.sum_eq_single (0 : Fin d)]
  · rw [momentumValue, inner_basis, Space.smul_apply, basis_self, mul_one,
      show 2 * Real.pi * (ℏ : ℝ) * u = Real.sqrt (2 * Q.m * E) from mul_div_cancel₀ _ hd,
      Real.sq_sqrt (by positivity)]
    field_simp
  · intro i _ hi
    simp [momentumValue, Space.smul_apply, basis_apply, Ne.symm hi]
  · simp

private theorem small_packet (Q : SpaceDQuantumSystem 3) (p : Space 3)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ f g : 𝓢(Space 3, ℂ), 0 < ‖schwartzIncl volume f‖ ∧
      (∀ x, ‖g x‖ = ‖f x‖) ∧
      ‖Q.kineticOperator ⟨_, schwartz_kinetic Q f⟩ -
          (kineticValue Q p : ℂ) • schwartzIncl volume f‖ ≤ a * ‖schwartzIncl volume f‖ ∧
      ‖Q.kineticOperator ⟨_, schwartz_kinetic Q g⟩‖ ≤ b * ‖schwartzIncl volume g‖ := by
  let S := {ξ | |kineticValue Q ξ - kineticValue Q p| < a ∧
    |kineticValue Q (ξ-p) - 0| < b}
  have hc := kineticValue_continuous Q
  have hs : S ∈ 𝓝 p := by
    apply IsOpen.mem_nhds
    · exact (isOpen_lt (hc.sub continuous_const).abs continuous_const).inter
        (isOpen_lt ((hc.comp (continuous_id.sub continuous_const)).sub
          continuous_const).abs continuous_const)
    · simpa [S] using And.intro ha hb
  obtain ⟨u, hu, hcomp, hsup⟩ := local_profile p hs
  obtain ⟨v, hv, hnorm⟩ := translate_profile u hcomp p
  refine ⟨𝓕⁻ u, 𝓕⁻ v, ?_, hnorm,
    packet_residual _ _ _ ha.le (fun ξ hξ => (hsup hξ).1.le), ?_⟩
  · apply norm_pos_iff.mpr
    intro hz
    have he : 𝓕⁻ u = 0 :=
      schwartz_injective (hz.trans (map_zero (schwartzIncl volume)).symm)
    have hzero : u = 0 := by
      have hi := congrArg (fun w : 𝓢(Space 3, ℂ) => 𝓕 w) he
      simpa using hi
    simp [hzero] at hu
  · have hh : ∀ ξ ∈ Function.support (⇑v), |kineticValue Q ξ - 0| ≤ b := by
      intro ξ hξ
      have hm : ξ + p ∈ Function.support (⇑u) := by
        change u (ξ+p) ≠ 0
        rw [← hv]
        exact hξ
      simpa only [add_sub_cancel_right] using (hsup hm).2.le
    simpa using packet_residual Q v 0 hb.le hh

variable (H : HydrogenAtom 3)

private theorem potential_modulus (f g : 𝓢(Space 3, ℂ)) (he : ∀ x, ‖g x‖ = ‖f x‖)
    (hf : schwartzIncl volume f ∈ H.potentialOperator.domain)
    (hg : schwartzIncl volume g ∈ H.potentialOperator.domain) :
    ‖H.potentialOperator ⟨_, hf⟩‖ = ‖H.potentialOperator ⟨_, hg⟩‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [potential_norm_sq, potential_norm_sq]
  simp_rw [he]

theorem core_approximation {E ε : ℝ} (hE : 0 ≤ E) (hε : 0 < ε) :
    ∃ u : H.hamiltonianOperator.domain, 0 < ‖(u : SpaceDHilbertSpace 3)‖ ∧
      ‖H.hamiltonianOperator u - (E : ℂ) • (u : SpaceDHilbertSpace 3)‖ ≤
        ε * ‖(u : SpaceDHilbertSpace 3)‖ := by
  let Q := H.toSpaceDQuantumSystem
  let a := 6 * (H.k ^ 2 + 1) / (ε * coefficient Q)
  have hc := coefficient_pos Q
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨p, hE'⟩ := kineticValue_surjective Q hE
  obtain ⟨f,g,hf,he,hk,hg⟩ := small_packet Q p
    (show 0 < ε/3 by positivity) (show 0 < ε/(3*a) by positivity)
  rw [hE'] at hk
  have h₁ := schwartz_kinetic Q f
  have h₂ := kinetic_le_potential H h₁
  have h₃ := schwartz_kinetic Q g
  have h₄ := kinetic_le_potential H h₃
  refine ⟨⟨_, h₁, h₂⟩, hf, ?_⟩
  have hn : ‖schwartzIncl volume g‖ = ‖schwartzIncl volume f‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_schwartz_sq, norm_schwartz_sq]
    simp_rw [he]
  change ‖Q.kineticOperator ⟨_, h₁⟩ + H.potentialOperator ⟨_, h₂⟩ -
    (E : ℂ) • schwartzIncl volume f‖ ≤ ε * ‖schwartzIncl volume f‖
  rw [add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  rw [potential_modulus H f g he h₂ h₄]
  refine (add_le_add hk ((potential_relative_bound H a ha _ h₃).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hg ha.le) _))).trans ?_
  have heq : 2 * (H.k ^ 2 + 1) / (a * coefficient Q) = ε / 3 := by
    have hpos : 0 < H.k ^ 2 + 1 := by positivity
    unfold a
    field_simp
    ring
  rw [hn, heq]
  exact le_of_eq (by field_simp; ring)

/-- A normalized approximate eigenvector in the domain of the physical
Hamiltonian. In particular this includes the threshold E = 0. -/
theorem approximate_energy {E ε : ℝ} (hE : 0 ≤ E) (hε : 0 < ε) :
    ∃ u : (hamiltonian H).domain, ‖(u : SpaceDHilbertSpace 3)‖ = 1 ∧
      ‖hamiltonian H u - (E : ℂ) • (u : SpaceDHilbertSpace 3)‖ ≤ ε := by
  obtain ⟨v, hv, hres⟩ := core_approximation H hE hε
  obtain ⟨w, he, ha⟩ := LinearPMap.exists_of_le H.hamiltonianOperator.le_closure v
  rw [he] at hv
  rw [he, ha] at hres
  let c := (‖(w : SpaceDHilbertSpace 3)‖⁻¹ : ℝ)
  have hn : ‖(c : ℂ)‖ * ‖(w : SpaceDHilbertSpace 3)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv), inv_mul_cancel₀ hv.ne']
  refine ⟨(c : ℂ) • w, ?_, ?_⟩
  · exact (norm_smul _ _).trans hn
  · change ‖hamiltonian H ((c : ℂ) • w) -
      (E : ℂ) • (c : ℂ) • (w : SpaceDHilbertSpace 3)‖ ≤ ε
    rw [LinearPMap.map_smul, smul_comm (E : ℂ), ← smul_sub, norm_smul]
    refine (mul_le_mul_of_nonneg_left hres (norm_nonneg _)).trans ?_
    rw [mul_left_comm, hn, mul_one]

/-- The closed half-line of scattering energies lies in the spectrum.
This inclusion alone does not rule out point spectrum. -/
theorem nonnegative_spectrum {E : ℝ} (hE : 0 ≤ E) :
    (E : ℂ) ∈ (hamiltonian H).spectrum := by
  rw [LinearPMap.spectrum_eq,
    LinearPMap.IsSelfAdjoint.resolventSet'_eq_regularityDomain (closure_self_adjoint H)]
  rintro ⟨c, hc, hl⟩
  obtain ⟨u, hn, hres⟩ := approximate_energy H hE (half_pos hc)
  have hh : c * ‖(u : SpaceDHilbertSpace 3)‖ ≤
      ‖hamiltonian H u - (E : ℂ) • (u : SpaceDHilbertSpace 3)‖ := hl u
  rw [hn, mul_one] at hh
  exact (half_lt_self hc).not_ge (hh.trans hres)

end QM.Coulomb
