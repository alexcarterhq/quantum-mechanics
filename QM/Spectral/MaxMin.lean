module

public import QM.Spectral.MinMax

/-!
# The dual Courant–Fischer principle

Remove a space of dimension less than k. The best lower bound on
the remaining unit vectors is the same energy as the least upper
bound on k-dimensional trial spaces.
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T)

/-- A vector has zero amplitude in a band exactly when it is orthogonal to it. -/
theorem orthogonal_band (s : Set ℝ) (x : H) :
    x ∈ (band T sa s)ᗮ ↔ event T sa s x = 0 := by
  have hp := event_projection T sa s
  rw [Submodule.mem_orthogonal']
  constructor
  · intro hx
    have h := hx (event T sa s x) ⟨x,rfl⟩
    rw [Projective.expectation hp] at h
    exact (Projective.weight_zero_iff _ _).mp (Complex.ofReal_eq_zero.mp h)
  · rintro hx _ ⟨u,rfl⟩
    change ⟪x,event T sa s u⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hp.isSelfAdjoint.star_eq, hx, inner_zero_left]

omit [CompleteSpace H] in
theorem unit_orthogonal_in (V W : Submodule ℂ H) [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] (hr : Module.finrank ℂ W < Module.finrank ℂ V) :
    ∃ x : H, x ∈ V ∧ x ∈ Wᗮ ∧ ‖x‖ = 1 := by
  let f : V →ₗ[ℂ] W := W.orthogonalProjectionOnto.toLinearMap.domRestrict V
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) hr)
  let w : V := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hz : f w = 0 := LinearMap.mem_ker.mp (f.ker.smul_mem _ hv)
  refine ⟨w,w.property,Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hz,?_⟩
  change ‖w‖ = 1
  simp only [w, norm_smul, Complex.norm_real, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

/-- A universal lower bound after imposing fewer than k linear orthogonality constraints. -/
def complementaryBounds (k : ℕ) : Set ℝ :=
  {b | ∃ W : Submodule ℂ H, FiniteDimensional ℂ W ∧ Module.finrank ℂ W < k ∧
    ∀ x : T.domain, x.val ∈ Wᗮ → ‖x.val‖ = 1 → b ≤ meanEnergy T x}

omit [CompleteSpace H] in
theorem weak_duality {k : ℕ} {a b : ℝ}
    (ha : a ∈ complementaryBounds T k) (hb : b ∈ trialBounds T k) : a ≤ b := by
  obtain ⟨W,hw,hrw,ha⟩ := ha
  obtain ⟨V,hv,hrv,hd,hb⟩ := hb
  obtain ⟨x,hx,hox,hn⟩ := unit_orthogonal_in V W (hrv.symm ▸ hrw)
  exact (ha ⟨x,hd hx⟩ hox hn).trans (hb _ hx hn)

theorem maxmin (E : ℝ) [FiniteDimensional ℂ (band T sa (Set.Iio E))]
    [FiniteDimensional ℂ (band T sa (Set.Iic E))]
    (hdom : band T sa (Set.Iic E) ≤ T.domain) {k : ℕ}
    (hlo : Module.finrank ℂ (band T sa (Set.Iio E)) < k)
    (hhi : k ≤ Module.finrank ℂ (band T sa (Set.Iic E))) :
    IsGreatest (complementaryBounds T k) E := by
  constructor
  · exact ⟨_,inferInstance,hlo,fun x hx hn =>
      le_mean_of_event_zero T sa x hn ((orthogonal_band T sa _ _).mp hx)⟩
  · exact fun _ ha => weak_duality T ha (minmax T sa E hdom hlo hhi).1

end QM.Spectral
