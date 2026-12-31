module

public import QM.WaveOperators.DollardPhase

/-!
# Dense frequency tests away from zero velocity

The excluded point has zero Lebesgue measure. Compact smooth tests
supported off that point are total in frequency space. They remain
compact and smooth after multiplication by the Coulomb logarithmic phase.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants
open scoped Topology InnerProductSpace FourierTransform SchwartzMap ContDiff

namespace QM.WaveOperators.Dollard

local notation "H" => SpaceDHilbertSpace 3
local notation "F" => fourierUnitary 3

structure Test where
  f : Space 3 → ℂ
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  away : 0 ∉ tsupport f

theorem ae_nonzero : ∀ᵐ ξ : Space 3 ∂volume, ξ ≠ 0 := by
  rw [ae_iff]
  simp

theorem incl_ae (f : 𝓢(Space 3, ℂ)) : schwartzIncl volume f =ᵐ[volume] f :=
  SchwartzSubmodule.schwartzEquiv_coe_ae f

namespace Test

variable (u : Test)

def schwartz : 𝓢(Space 3, ℂ) := u.compact.toSchwartzMap u.smooth

def vector : H := schwartzIncl volume u.schwartz

def state : H := (F).symm u.vector

theorem vector_ae : u.vector =ᵐ[volume] u.f := incl_ae u.schwartz

theorem fourier_state : F u.state = u.vector := (F).apply_symm_apply _

/-- Vanishing near the singular point suffices to multiply by a symbol
that is smooth only on punctured space. -/
def multiply (g : Space 3 → ℂ) (hg : ∀ ξ, ξ ≠ 0 → ContDiffAt ℝ ∞ g ξ) : Test where
  f := fun ξ => g ξ * u.f ξ
  smooth := by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    by_cases hξ : ξ = 0
    · subst ξ
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp u.away] with x hx
      rw [hx, Pi.zero_apply, mul_zero]
    · exact (hg ξ hξ).mul u.smooth.contDiffAt
  compact := u.compact.mul_left
  away := fun h => u.away (tsupport_mul_subset_right h)

private def ofRealTest (g : Space 3 → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hz : tsupport g ⊆ {0}ᶜ) : Test where
  f := Complex.ofRealCLM ∘ g
  smooth := by fun_prop
  compact := hc.comp_left rfl
  away := fun h => (hz (tsupport_comp_subset (g := Complex.ofRealCLM) rfl g h)) rfl

/-- In physical space use the inverse Fourier transforms of the tests. -/
theorem dense : (Submodule.span ℂ (Set.range state)).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro x hx
  let v := F x
  have hv (u : Test) : ⟪u.vector, v⟫_ℂ = 0 := by
    rw [← u.fourier_state, show v = F x from rfl, LinearIsometryEquiv.inner_map_map]
    exact (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span (Set.mem_range_self u))
  have hzero : ∀ᵐ ξ ∂volume, ξ ∈ ({0} : Set (Space 3))ᶜ → v ξ = 0 := by
    refine isClosed_singleton.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((Lp.memLp v).locallyIntegrable (by norm_num)).locallyIntegrableOn _) ?_
    intro g hg hc hz
    let u := ofRealTest g hg hc hz
    rw [← hv u, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [u.vector_ae] with ξ hξ
    rw [RCLike.inner_apply, hξ]
    change g ξ • v ξ = v ξ * (starRingEnd ℂ) (g ξ : ℂ)
    rw [Complex.conj_ofReal, Complex.real_smul, mul_comm]
  apply (F).injective
  rw [map_zero]
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [hzero, ae_nonzero] with ξ hξ hz
  exact hξ hz

variable (A : HydrogenAtom 3) (d : Direction)
local notation "P" => particle A

def twist (r : ℝ) : Test :=
  u.multiply (fun ξ => phase ℏ r (symbol A ξ)) fun ξ hξ => by
    have hs := symbol_smooth A hξ
    have he : ContDiffAt ℝ ∞ (fun y => (-r * symbol A y / ℏ.val : ℝ)) ξ :=
      (contDiffAt_const.mul hs).div_const _
    exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp ξ he).mul contDiffAt_const).cexp

theorem twist_apply (r : ℝ) (ξ : Space 3) :
    (u.twist A r).f ξ = phase ℏ r (symbol A ξ) * u.f ξ := rfl

theorem twist_vector (r : ℝ) : (u.twist A r).vector = (modifier A).U r u.vector := by
  apply Lp.ext
  refine (u.twist A r).vector_ae.trans (EventuallyEq.trans ?_ (modifier_ae A r u.vector).symm)
  filter_upwards [u.vector_ae] with ξ hξ
  rw [hξ]
  rfl

theorem mem_symbol : u.vector ∈ (multiplier (symbol A)).domain := by
  let v := u.multiply (fun ξ => (symbol A ξ : ℂ)) (fun ξ hξ => by
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp ξ (symbol_smooth A hξ))
  apply (mem_multiplier _).mpr
  refine (Lp.memLp v.vector).ae_eq ?_
  filter_upwards [v.vector_ae, u.vector_ae] with ξ h₁ h₂
  rw [h₁, h₂]
  rfl

theorem mem_profile (t : ℝ) :
    profile A d u.vector t ∈ (multiplier (symbol A)).domain := by
  rw [profile, ← u.twist_vector]
  exact (u.twist A _).mem_symbol A

/-- Screen images of smooth compact frequency profiles are again Schwartz.
This handles both signs of time. -/
theorem screen_core {s : ℝ} (hs : s ≠ 0) :
    (P).screen 3 hs u.vector ∈ ((P).free 3).domain := by
  let a := (P).flight s
  let g := fun q : Space 3 => (P).prefactor 3 s * (chirpFactor a q * u.f (a • q))
  have hc : HasCompactSupport g :=
    (u.compact.comp_smul ((P).flight_ne hs)).mul_left.mul_left
  have hg : ContDiff ℝ ∞ g := by
    have h₁ := u.smooth
    unfold g chirpFactor
    simp only [← Complex.ofReal_pow]
    have hm : ContDiff ℝ ∞ (fun q : Space 3 => u.f (a • q)) := by fun_prop
    have hn : ContDiff ℝ ∞ (fun q : Space 3 => ((‖q‖ ^ 2 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ)
    exact contDiff_const.mul ((contDiff_const.mul hn).cexp.mul hm)
  let f := hc.toSchwartzMap hg
  have he : (P).screen 3 hs u.vector = schwartzIncl volume f := by
    apply Lp.ext
    refine ((P).screen_ae hs u.vector).trans (EventuallyEq.trans ?_ (incl_ae f).symm)
    filter_upwards [(Measure.quasiMeasurePreserving_smul volume
      ((P).flight_ne hs)).ae_eq_comp u.vector_ae] with q hq
    change u.vector ((P).flight s • q) = u.f ((P).flight s • q) at hq
    rw [hq]
    rfl
  rw [he]
  exact (P).mem_free_test f

theorem prepare_core {t : ℝ} (ht : 0 < t) (r : ℝ) :
    prepare A d t ((modifier A).U r u.vector) ∈ ((P).free 3).domain := by
  let v := (P).screen 3 (d.time_ne ht) (u.twist A r).vector
  have hm : v ∈ ((P).free 3).domain := (u.twist A r).screen_core A _
  have hv : ((P).reference 3).U (-(d.time t)) v ∈ ((P).free 3).domain :=
    Spectral.preserves_domain _ ((P).free_selfAdjoint 3) (P).h ⟨v,hm⟩ _
  unfold v at hv
  rw [u.twist_vector, ← prepare_screen A d ht, Dynamics.cancel] at hv
  exact hv

end Test
end QM.WaveOperators.Dollard
