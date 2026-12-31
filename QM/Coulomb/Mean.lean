module

public import QM.Coulomb.Survival
public import QM.Coulomb.Geometric
public import QM.Spectral.Collision

/-!
# Hydrogen survival statistics and the effect of infinitely many occupied levels
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics SpaceDHilbertSpace MeasureTheory Filter Constants
open scoped InnerProductSpace Topology

local notation "X" => SpaceDHilbertSpace 3
variable (H : HydrogenAtom 3) (x : X)

theorem level_collision (hk : 0 < H.k) :
    HasSum (fun n : ℕ => (‖levelFilter H n x‖ ^ 2) ^ 2)
      (Spectral.collision (energyMeasure H x)) := by
  let f := fun E : ℝ => (‖energyFilter H {E} x‖ ^ 2) ^ 2
  have hz (E : ℝ) (he : E ∉ Set.range H.energyLevel) : f E = 0 := by
    have hn : (E : ℂ) ∉ (hamiltonian H).pointSpectrum := by
      rw [point_spectrum H hk]
      rintro ⟨n,hn⟩
      exact he ⟨n,Complex.ofReal_injective hn⟩
    simp [f,energyFilter,Spectral.event_eq_zero_of_not_eigenvalue _ _ E hn]
  exact ((H.energyLevel_strictMono (by decide) hk.ne').injective.hasSum_iff hz).mpr
    (Spectral.mean_survival_sum _ (closure_self_adjoint H) x)

/-- Degenerate orbitals at a fixed principal number share a single
energy. Their probabilities are added before squaring. -/
theorem mean_survival (hk : 0 < H.k) :
    Tendsto (Spectral.timeMean (fun t => ‖⟪x,propagator H t x⟫_ℂ‖ ^ 2))
      (cocompact ℝ) (𝓝 (∑' n : ℕ, (‖levelFilter H n x‖ ^ 2) ^ 2)) := by
  rw [(level_collision H x hk).tsum_eq]
  exact Spectral.survival_mean ℏ _ (closure_self_adjoint H) x

theorem repulsive_mean_survival (hk : H.k ≤ 0) :
    Tendsto (Spectral.timeMean (fun t => ‖⟪x,propagator H t x⟫_ℂ‖ ^ 2))
      (cocompact ℝ) (𝓝 0) := by
  have he : Spectral.collision (energyMeasure H x) = 0 :=
    (Spectral.collision_zero_iff _).mpr fun E =>
      repulsive_ac H x hk (measure_singleton E)
  rw [← he]
  exact Spectral.survival_mean ℏ _ (closure_self_adjoint H) x

theorem geometric_survival (hk : 0 < H.k) {q : ℝ} (hq : 0 < q) (hl : q < 1)
    (hx : ∀ n, ‖levelFilter H n x‖ ^ 2 = (1-q)*q^n) :
    Tendsto (Spectral.timeMean (fun t => ‖⟪x,propagator H t x⟫_ℂ‖ ^ 2))
      (cocompact ℝ) (𝓝 ((1-q)/(1+q))) := by
  have hv : q ^ 2 < 1 := by nlinarith
  have hs := (hasSum_geometric_of_lt_one (sq_nonneg q) hv).mul_left ((1-q)^2)
  have he : (1-q)^2 * (1-q^2)⁻¹ = (1-q)/(1+q) := by
    have h1 : 0 < 1-q^2 := sub_pos.mpr hv
    have h2 : 0 < 1+q := by positivity
    field_simp
    ring
  rw [he] at hs
  have ht := mean_survival H x hk
  simp_rw [hx,mul_pow,show ∀ n : ℕ, (q^n)^2 = (q^2)^n by
    intro n; rw [← pow_mul, Nat.mul_comm, pow_mul]] at ht
  rwa [hs.tsum_eq] at ht

end QM.Coulomb
