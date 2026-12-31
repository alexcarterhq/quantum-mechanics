module

public import QM.WaveOperators.PhaseCriterion
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Exponential generating packets in a harmonic channel

For `Re z > 0` use `φ(z)=exp(−z r)P(q)` and `u(z)=φ(z)/r`. When
`z=x>0`, a change of coupling turns `φ(x)` into a hydrogenic eigenvector.
The resulting spectral identity applies to both of the distorted
Fourier transforms and to the ordinary one.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants
open PhyslibAlpha PhyslibAlpha.Hydrogen QM.Coulomb
open scoped Topology InnerProductSpace

namespace QM.WaveOperators.Dollard.Laplace

local notation "H" => SpaceDHilbertSpace 3
variable (A : HydrogenAtom 3) {l : ℕ} (P : harmonicSubmodule 3 l)
local notation "T" => Coulomb.hamiltonian A
local notation "K" => Particle.free (particle A) 3
local notation "a" => kineticCoeff A

def kernel (z : ℂ) (q : Space 3) : ℂ :=
  Complex.exp (-(z * (‖q‖ : ℂ))) * (toFun P q : ℂ)

def divided (z : ℂ) (q : Space 3) : ℂ := (‖q‖ : ℂ)⁻¹ * kernel P z q

theorem kernel_continuous (z : ℂ) : Continuous (kernel P z) := by
  have hp : Continuous (toFun P.val) := (contDiff_toFun_infty P.val).continuous
  unfold kernel
  fun_prop

theorem kernel_norm (z : ℂ) (q : Space 3) :
    ‖kernel P z q‖ = Real.exp (-(z.re * ‖q‖)) * ‖(toFun P q : ℂ)‖ := by
  rw [kernel,norm_mul,Complex.norm_exp]
  simp

theorem kernel_real (x : ℝ) (q : Space 3) :
    kernel P x q = ((radialFactor x 0 (2*l+3-2) ‖q‖ * toFun P q : ℝ) : ℂ) := by
  simp [radialFactor, laguerreScaled, laguerre, laguerreCoeff, kernel, Complex.ofReal_exp]

theorem real_eigen {x : ℝ} (hx : 0 < x) :
    ∃ v : (T).domain, (v : H) =ᵐ[volume] kernel P x ∧
      K ⟨_,mem_free A v⟩ =
        (-(a : ℂ) * (x : ℂ) ^ 2) • (v : H) +
          (2 * (a : ℂ) * (x : ℂ) * ((l : ℂ) + 1)) • quotient A v := by
  let E := -(a * x ^ 2)
  have he : E < 0 := neg_neg_of_pos (mul_pos (kineticCoeff_pos A) (sq_pos_of_pos hx))
  have hs : inverseLength A E = x := by
    dsimp only [inverseLength, E, kineticCoeff]
    rw [neg_neg, mul_div_cancel_left₀ _ (coefficient_pos _).ne', Real.sqrt_sq hx.le]
  let B := sturmAtom A E l
  let p : (i : Fin (l + 1)) → harmonicSubmodule 3 i :=
    Pi.single (⟨l, by omega⟩ : Fin (l+1)) P
  let w := boundStateMapHS B (by decide) (sturm_positive A he l) l p
  have hw : (w : Space 3 → ℂ) =ᵐ[volume] fun q => (boundStateMap B l p q : ℂ) :=
    coeFn_mk (memHS_boundStateMap B (by decide) (sturm_positive A he l) l p)
  unfold p at hw
  rw [boundStateMap_single] at hw
  change (w : Space 3 → ℂ) =ᵐ[volume] fun q => (boundState B (l-l) l (toFun P) q : ℂ) at hw
  rw [Nat.sub_self] at hw
  unfold boundState B at hw
  rw [Nat.zero_add, sturm_scale A he, hs] at hw
  obtain ⟨hb,hm⟩ := mode_eigen B (sturm_positive A he l) l p
  change w ∈ (hamiltonian B).domain at hb
  have h : w ∈ (T).domain := by
    rwa [show (T).domain = (hamiltonian B).domain from (recouple_domain A _).symm]
  let v : (T).domain := ⟨w,h⟩
  refine ⟨v, hw.trans (Eventually.of_forall fun q => (kernel_real P x q).symm), ?_⟩
  have heq : K ⟨_,mem_free A v⟩ - (sturmCoupling A E l : ℂ) • quotient A v =
      ((sturmAtom A E l).energyLevel l : ℂ) • (v : H) :=
    (recoupled_action A (sturmCoupling A E l) v hb (mem_free A v)).symm.trans hm
  rw [sturm_energy A he, sturmCoupling, hs] at heq
  have hc : (E : ℂ) = -(a : ℂ) * (x : ℂ) ^ 2 := by
    simp only [E, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow, neg_mul]
  rw [hc] at heq
  push_cast at heq
  exact sub_eq_iff_eq_add.mp heq

include A in
theorem real_mem {x : ℝ} (hx : 0 < x) :
    MemLp (kernel P x) 2 volume ∧ MemLp (divided P x) 2 volume := by
  obtain ⟨v,hv,_⟩ := real_eigen A P hx
  refine ⟨(Lp.memLp (v : H)).ae_eq hv,(Lp.memLp (quotient A v)).ae_eq ?_⟩
  filter_upwards [quotient_ae A v,hv] with q hq hq'
  rw [hq,hq',divided,Complex.ofReal_inv]

include A in
theorem kernel_mem {z : ℂ} (hz : 0 < z.re) : MemLp (kernel P z) 2 volume := by
  refine (real_mem A P hz).1.congr_norm (kernel_continuous P z).aestronglyMeasurable ?_
  exact Eventually.of_forall fun q => by simp only [kernel_norm, Complex.ofReal_re]

include A in
theorem divided_mem {z : ℂ} (hz : 0 < z.re) : MemLp (divided P z) 2 volume := by
  have hm : Measurable (divided P z) := by
    have := (kernel_continuous P z).measurable
    unfold divided
    fun_prop
  refine (real_mem A P hz).2.congr_norm hm.aestronglyMeasurable ?_
  exact Eventually.of_forall fun q => by
    simp only [divided,norm_mul,kernel_norm,Complex.ofReal_re]

def packet (z : ℂ) : H :=
  if h : 0 < z.re then (kernel_mem A P h).toLp _ else 0

def source (z : ℂ) : H :=
  if h : 0 < z.re then (divided_mem A P h).toLp _ else 0

theorem packet_ae {z : ℂ} (hz : 0 < z.re) : packet A P z =ᵐ[volume] kernel P z := by
  rw [packet,dite_eq_left hz]
  exact (kernel_mem A P hz).coeFn_toLp

theorem source_ae {z : ℂ} (hz : 0 < z.re) : source A P z =ᵐ[volume] divided P z := by
  rw [source,dite_eq_left hz]
  exact (divided_mem A P hz).coeFn_toLp

theorem source_anchor : source A P (κ A) = PartialWave.weighted A P 0 := by
  apply Lp.ext
  filter_upwards [source_ae A P (z := κ A) (κ_pos A), PartialWave.weighted_ae A P 0]
    with q hs hw
  rw [hs,hw,divided,kernel_real,PartialWave.shape,radialWeight]
  simp only [Complex.ofReal_mul,Complex.ofReal_inv]

variable (V : RadialTransform A)

theorem transform_real {x : ℝ} (hx : 0 < x) :
    ∀ᵐ ξ ∂volume,
      (((particle A).energy ξ : ℂ) + (a : ℂ) * (x : ℂ) ^ 2) * V.map (packet A P x) ξ =
        (2 * (a : ℂ) * (x : ℂ) * ((l : ℂ) + 1) - (V.k : ℂ)) * V.map (source A P x) ξ := by
  obtain ⟨v,hv,he⟩ := real_eigen A P hx
  have h₁ : (v : H) = packet A P x := Lp.ext (hv.trans (packet_ae A P (z := x) hx).symm)
  have h₂ : quotient A v = source A P x := by
    apply Lp.ext
    filter_upwards [quotient_ae A v,hv,source_ae A P (z := x) hx] with q hq hw hs
    rw [hq,hw,hs,divided,Complex.ofReal_inv]
  have ht := V.spectral v
  rw [he, h₁,h₂, add_sub_assoc, ← sub_smul,map_add,map_smul,map_smul] at ht
  let u := V.map (packet A P x)
  let w := V.map (source A P x)
  let b := -(a : ℂ) * (x : ℂ) ^ 2
  let c := 2 * (a : ℂ) * (x : ℂ) * ((l : ℂ) + 1) - V.k
  filter_upwards [ht,Lp.coeFn_add (b • u) (c • w),Lp.coeFn_smul b u,Lp.coeFn_smul c w]
    with ξ h hb hu hw
  change (b • u + c • w : H) ξ = ((particle A).energy ξ : ℂ) * u ξ at h
  rw [hb, Pi.add_apply, hu, hw, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at h
  change _ * u ξ = c * w ξ
  rw [add_mul,← h]
  unfold b
  ring

end QM.WaveOperators.Dollard.Laplace
