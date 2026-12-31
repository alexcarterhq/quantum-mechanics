module

public import QM.WaveOperators.BornWeak
import Mathlib.Tactic.LinearCombination

/-!
# Optical identities with only square-integrable decay

The scalar second-order expansion extends the packet optical identity
to the bounded `L²` class. Its proof uses only the individual wave
isometries and finite free contact on probes. The incoming and outgoing
ranges need not be identified.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace
open scoped Topology InnerProductSpace ComplexConjugate

namespace QM.WaveOperators.Localizer

local notation "H" => SpaceDHilbertSpace 3
variable (L : Localizer) (P : Particle) (d : Direction)
variable {x y : H}
local notation "U₀" => P.reference 3

theorem halfBorn_skew (x y : H) :
    conj (L.halfBorn P d y x) = -L.halfBorn P d x y := by
  rw [halfBorn, halfBorn, map_mul, coefficient_conj, ← integral_conj]
  simp only [L.transition_conj, neg_mul]

theorem firstBorn_probe_inner (x : H) (hy : L.Probe P y) :
    L.firstBorn P x y = ⟪x, L.firstScattered P y⟫_ℂ := by
  rw [firstBorn, L.halfBorn_skew, firstScattered, inner_sub_right,
    L.bornVector_one_inner P .outgoing x hy, L.bornVector_one_inner P .incoming x hy]
  ring

theorem firstBorn_probe_skew (x y : H) :
    L.firstBorn P x y + conj (L.firstBorn P y x) = 0 := by
  simp only [firstBorn, L.halfBorn_skew, map_add, map_neg]
  ring

/-- Same-direction conservation of the exact quadratic correction. -/
theorem same_halfSecond {c : ℝ} (hc : c ≠ 0) (hx : L.Probe P x) (hy : L.Probe P y) :
    conj (L.halfSecond P d (P.interacting (L.couple c)) y x) +
      L.halfSecond P d (P.interacting (L.couple c)) x y +
      ⟪L.waveResponse P d c x, L.waveResponse P d c y⟫_ℂ = 0 := by
  have he := (P.wave (L.couple c) d).W.inner_map_map x y
  rw [L.wave_eq_add P d c hx, L.wave_eq_add P d c hy] at he
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal] at he
  rw [← inner_conj_symm (L.waveResponse P d c x) y, L.waveResponse_inner P d c hy hx,
    L.waveResponse_inner P d c hx hy, map_add, map_mul, Complex.conj_ofReal,
    L.halfBorn_skew] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hc))
  linear_combination he

theorem free_halfSecond (hx : L.Probe P x) (hy : L.Probe P y) :
    conj (L.halfSecond P d U₀ y x) + L.halfSecond P d U₀ x y +
      ⟪L.bornVector P d x 1, L.bornVector P d y 1⟫_ℂ = 0 := by
  have ht := ((L.halfSecond_limit P d hy hx).conj.add (L.halfSecond_limit P d hx hy)).add
    ((L.waveResponse_limit P d hx).inner (𝕜 := ℂ) (L.waveResponse_limit P d hy))
  refine tendsto_nhds_unique (ht.mono_left (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact (L.same_halfSecond P d (show c ≠ 0 from hc) hx hy).symm

theorem weak_optical_identity (hx : L.Probe P x) (hy : L.Probe P y) :
    L.weakSecondBorn P x y + conj (L.weakSecondBorn P y x) =
      -⟪L.firstScattered P x, L.firstScattered P y⟫_ℂ := by
  simp only [weakSecondBorn, map_add, starRingEnd_self_apply, inner_conj_symm, firstScattered,
    inner_sub_left, inner_sub_right]
  linear_combination L.free_halfSecond P .incoming hx hy +
    L.free_halfSecond P .outgoing hx hy

theorem weak_optical_forward (hx : L.Probe P x) :
    -2 * (L.weakSecondBorn P x x).re = ‖L.firstScattered P x‖ ^ 2 := by
  have he := congrArg Complex.re (L.weak_optical_identity P hx hx)
  have hi : (⟪L.firstScattered P x, L.firstScattered P x⟫_ℂ).re = ‖L.firstScattered P x‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [Complex.add_re, Complex.conj_re, Complex.neg_re, hi] at he
  linear_combination -he

/-- The same three ordered integrals remain valid for bounded `L²`
potentials with no integrable spatial bound. -/
theorem weakSecondBorn_formula (hx : L.Probe P x) (hy : L.Probe P y) :
    L.weakSecondBorn P x y = (-1 / (P.h.val : ℂ) ^ 2) *
      ((∫ t in Ioi (0 : ℝ), ∫ r in Ioc 0 t,
        ⟪L.interaction P t x, L.interaction P r y⟫_ℂ) +
       (∫ t in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ),
        ⟪L.interaction P t x, L.interaction P (-r) y⟫_ℂ) +
       (∫ t in Ioi (0 : ℝ), ∫ r in Ioc 0 t,
        ⟪L.interaction P (-r) x, L.interaction P (-t) y⟫_ℂ)) := by
  rw [weakSecondBorn, L.halfSecond_formula, L.halfSecond_formula, L.bornVector_one,
    L.bornVector_one, inner_smul_left, inner_smul_right, L.halfLine_inner P hx hy,
    coefficient_conj, map_mul, map_div₀, map_pow, map_neg, map_one, Complex.conj_ofReal]
  simp only [← integral_conj, twoContact, inner_conj_symm, coefficient, Direction.time,
    Complex.ofReal_neg, Complex.ofReal_one]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem weakSecondBorn_eq {M N : Localizer} (h : L.Product M N)
    (hx : M.Probe P x) (hy : M.Probe P y) :
    L.weakSecondBorn P x y = L.secondBorn P x y := by
  rw [L.weakSecondBorn_formula P (L.product_probe P h hx) (L.product_probe P h hy),
    L.secondBorn_formula P h hx hy]

end QM.WaveOperators.Localizer
