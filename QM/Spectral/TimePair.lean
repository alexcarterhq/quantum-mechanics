module

public import QM.Spectral.Collision
public import QM.Spectral.WeakDecay

/-!
# Time averages of pairs of transition amplitudes
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory Filter PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped InnerProductSpace Topology ComplexConjugate

/-- The average product of two time signals and the sum of the
products of their sharp energy amplitudes have the same value. -/
def TimePair (f a g b : ℝ → ℂ) : Prop :=
  Continuous f ∧ Continuous g ∧ ∃ z : ℂ,
    HasSum (fun E => a E * conj (b E)) z ∧
    Tendsto (fun T : ℝ => ∫ u, f (T*u) * conj (g (T*u)) ∂window)
      (cocompact ℝ) (𝓝 z)

namespace TimePair

variable {f a g b F A : ℝ → ℂ}

theorem swap (h : TimePair f a g b) : TimePair g b f a := by
  obtain ⟨hf,hg,z,hs,ht⟩ := h
  refine ⟨hg,hf,conj z,?_,?_⟩
  · have hm := hs.map (starRingEnd ℂ) Complex.continuous_conj
    simpa only [Function.comp_def,map_mul, starRingEnd_self_apply, mul_comm] using hm
  · have he (T : ℝ) : (∫ u, g (T*u) * conj (f (T*u)) ∂window) =
        conj (∫ u, f (T*u) * conj (g (T*u)) ∂window) := by
      rw [← integral_conj]
      simp only [map_mul,starRingEnd_self_apply,mul_comm]
    simp_rw [he]
    exact ht.conj

theorem scale (h : TimePair f a g b) (c : ℂ) :
    TimePair (fun t => c * f t) (fun E => c * a E) g b := by
  obtain ⟨hf,hg,z,hs,ht⟩ := h
  refine ⟨continuous_const.mul hf,hg,c*z,?_,?_⟩
  · simpa only [mul_assoc] using hs.mul_left c
  · simp_rw [mul_assoc,integral_const_mul]
    exact ht.const_mul _

theorem sub (h : TimePair f a g b) (h' : TimePair F A g b) :
    TimePair (fun t => f t - F t) (fun E => a E - A E) g b := by
  obtain ⟨hf,hg,z,hs,ht⟩ := h
  obtain ⟨hF,_,Z,hS,hT⟩ := h'
  refine ⟨hf.sub hF,hg,z-Z,?_,?_⟩
  · simpa only [sub_mul] using hs.sub hS
  · have hi (φ : ℝ → ℂ) (hc : Continuous φ) (T : ℝ) :
        Integrable (fun u => φ (T*u) * conj (g (T*u))) window :=
      (show Continuous (fun u => φ (T*u) * conj (g (T*u))) by fun_prop).integrableOn_Ioc
    refine (ht.sub hT).congr' (Eventually.of_forall fun T => ?_)
    dsimp only
    simp_rw [sub_mul]
    exact (integral_sub (hi f hf T) (hi F hF T)).symm

theorem square (h : TimePair f a f a) :
    ∃ r : ℝ, HasSum (fun E => ‖a E‖ ^ 2) r ∧
      Tendsto (timeMean (fun t => ‖f t‖ ^ 2)) (cocompact ℝ) (𝓝 r) := by
  obtain ⟨_,_,z,hs,ht⟩ := h
  refine ⟨z.re,?_,?_⟩
  · simpa only [Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re] using
      Complex.hasSum_re hs
  · simp_rw [Complex.mul_conj',← Complex.ofReal_pow,integral_complex_ofReal] at ht
    show Tendsto (fun T : ℝ => ∫ u, ‖f (T*u)‖ ^ 2 ∂window) (cocompact ℝ) (𝓝 z.re)
    simpa only [RCLike.re_eq_complex_re,Complex.ofReal_re] using ht.re

end TimePair

end QM.Spectral
