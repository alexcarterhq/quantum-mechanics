module

public import QM.WaveOperators.ChannelPhase
public import QM.WaveOperators.SmallSpectrum
public import QM.Coulomb.SturmPair
public import QM.Coulomb.AllCouplings
import Mathlib.Tactic.Linarith

/-!
# Real resolvents on Coulomb Sturmians

Fix E below both spectra. If φ is a physical orbital at energy E
after changing the Coulomb coupling to k', then
`(E-H)φ = (k-k')φ/r`. The free case has `k=0`. Every term here is an
actual Hilbert-space vector on the physical operator domain.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set QuantumMechanics SpaceDHilbertSpace PhyslibAlpha.Hydrogen QM.Coulomb
open scoped InnerProductSpace

namespace QM.WaveOperators.Dollard

local notation "H" => SpaceDHilbertSpace 3
variable (A : HydrogenAtom 3)
local notation "T" => Coulomb.hamiltonian A
local notation "K" => Particle.free (particle A) 3

/-- A real energy below the spectrum for every sign of the coupling. -/
def anchor : ℝ := -|A.rydbergEnergy| - 1

theorem anchor_negative : anchor A < 0 := by
  unfold anchor
  linarith [abs_nonneg A.rydbergEnergy]

theorem anchor_not_spectrum : (anchor A : ℂ) ∉ (T).spectrum := by
  intro h
  by_cases hk : 0 < A.k
  · obtain ⟨e, he, eq⟩ := spectrum_bound A hk h
    rw [Complex.ofReal_inj] at eq
    rw [mem_Ici, eq, anchor] at he
    linarith [le_abs_self A.rydbergEnergy]
  · rw [repulsive_spectrum A (le_of_not_gt hk)] at h
    obtain ⟨e, he, eq⟩ := h
    rw [Complex.ofReal_inj] at eq
    rw [mem_Ici, eq] at he
    exact not_lt.mpr he (anchor_negative A)

theorem anchor_resolvent : (anchor A : ℂ) ∈ (T).resolventSet := by
  apply not_not.mp
  rw [← LinearPMap.IsClosed.resolventSet'_eq_resolventSet (closure_self_adjoint A).isClosed,
    ← mem_compl_iff, ← LinearPMap.spectrum_eq]
  exact anchor_not_spectrum A

theorem anchor_free : (anchor A : ℂ) ∈ (K).resolventSet := by
  apply not_not.mp
  rw [← LinearPMap.IsClosed.resolventSet'_eq_resolventSet
    ((particle A).free_selfAdjoint 3).isClosed, ← mem_compl_iff,
    ← LinearPMap.spectrum_eq, Particle.free_spectrum]
  rintro ⟨e, he, eq⟩
  rw [Complex.ofReal_inj] at eq
  rw [mem_Ici, eq] at he
  exact not_lt.mpr he (anchor_negative A)

theorem coupling_ne (n : ℕ) : sturmCoupling A (anchor A) n ≠ A.k := by
  intro h
  have hk : 0 < A.k := h ▸ (show 0 < sturmCoupling A (anchor A) n from
    sturm_positive A (anchor_negative A) n)
  have hs := (T).pointSpectrum_subset_spectrum (level_mem_pointSpectrum A hk n)
  rw [level_of_sturm_eq A (anchor_negative A) n h] at hs
  exact anchor_not_spectrum A hs

/-- Multiplication by `1/r` on the atomic graph domain. -/
def quotient (x : (T).domain) : H :=
  let B := recouple A (-1)
  let hx : (x : H) ∈ (hamiltonian B).domain := by
    rw [recouple_domain]
    exact x.2
  B.potentialOperator ⟨_, (separate_terms B ⟨_, hx⟩).choose_spec.choose⟩

theorem quotient_ae (x : (T).domain) :
    quotient A x =ᵐ[volume] fun q => ((‖q‖⁻¹ : ℝ) : ℂ) * (x : H) q := by
  let B := recouple A (-1)
  let hx : (x : H) ∈ (hamiltonian B).domain := by rw [recouple_domain]; exact x.2
  let v : B.potentialOperator.domain := ⟨_, (separate_terms B ⟨_, hx⟩).choose_spec.choose⟩
  refine (potentialOperator_apply_ae B v).trans ?_
  filter_upwards with q
  change (((-(-1 : ℝ)) * ‖q‖⁻¹ : ℝ) : ℂ) * (x : H) q = _
  rw [neg_neg, one_mul]

theorem potential_eq_quotient (k : ℝ) (x : (T).domain)
    (hx : (x : H) ∈ (recouple A k).potentialOperator.domain) :
    (recouple A k).potentialOperator ⟨_,hx⟩ = (-(k : ℂ)) • quotient A x := by
  apply Lp.ext
  filter_upwards [potentialOperator_apply_ae (recouple A k) ⟨_,hx⟩,
    Lp.coeFn_smul (-(k : ℂ)) (quotient A x), quotient_ae A x] with q h₁ h₂ h₃
  rw [h₁, h₂, Pi.smul_apply, smul_eq_mul, h₃]
  change (((-k) * ‖q‖⁻¹ : ℝ) : ℂ) * (x : H) q = _
  rw [Complex.ofReal_mul, Complex.ofReal_neg, mul_assoc]

theorem recoupled_action (k : ℝ) (x : (T).domain)
    (hx : (x : H) ∈ (hamiltonian (recouple A k)).domain)
    (hf : (x : H) ∈ (K).domain) :
    hamiltonian (recouple A k) ⟨_,hx⟩ =
      K ⟨_,hf⟩ - (k : ℂ) • quotient A x := by
  obtain ⟨hk,hv,he⟩ := separate_terms (recouple A k) ⟨_,hx⟩
  change (x : H) ∈ (recouple A k).potentialOperator.domain at hv
  rw [he, potential_eq_quotient A k x hv, neg_smul, ← sub_eq_add_neg]
  congr 1
  exact @(kinetic_eq_free (recouple A k).toSpaceDQuantumSystem).le.2
    ⟨(x : H), hk⟩ ⟨(x : H), hf⟩ rfl

theorem mem_free (x : (T).domain) : (x : H) ∈ (K).domain := by
  change (x : H) ∈ ((Coulomb.comparison A.toSpaceDQuantumSystem).free 3).domain
  rw [← kinetic_eq_free, ← domain_eq_kinetic]
  exact x.2

theorem action (x : (T).domain) :
    T x = K ⟨_,mem_free A x⟩ - (A.k : ℂ) • quotient A x := by
  have h := recoupled_action A A.k x (by rw [recouple_self]; exact x.2) (mem_free A x)
  have hg := (LinearPMap.image_iff (show (x : H) ∈
    (hamiltonian (recouple A A.k)).domain by rw [recouple_self]; exact x.2)).mp h.symm
  rw [recouple_self] at hg
  exact ((LinearPMap.image_iff x.2).mpr hg).symm

/-- A real resolvent maps a weighted orbital to the original orbital,
up to a nonzero scalar depending on the change in coupling. -/
theorem sturm_resolvent (n : ℕ) (x : (T).domain)
    (hx : (x : H) ∈ (hamiltonian (sturmAtom A (anchor A) n)).domain)
    (he : hamiltonian (sturmAtom A (anchor A) n) ⟨_,hx⟩ = (anchor A : ℂ) • (x : H)) :
    (T).resolventLM (anchor A : ℂ)
      (((A.k : ℂ) - sturmCoupling A (anchor A) n) • quotient A x) = (x : H) ∧
    (K).resolventLM (anchor A : ℂ)
      ((-(sturmCoupling A (anchor A) n : ℂ)) • quotient A x) = (x : H) := by
  have h := recoupled_action A (sturmCoupling A (anchor A) n) x hx (mem_free A x)
  have e := he.symm.trans h
  constructor
  · apply LinearPMap.resolventLM_apply_eq (anchor_resolvent A) x.2
    change (anchor A : ℂ) • (x : H) - T x = _
    rw [e, action, sub_smul]
    abel
  · apply LinearPMap.resolventLM_apply_eq (anchor_free A) (mem_free A x)
    rw [e, neg_smul]
    abel

end QM.WaveOperators.Dollard
