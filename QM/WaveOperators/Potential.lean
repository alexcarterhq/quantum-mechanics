module

public import QM.WaveOperators.GraphBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real square-integrable potentials in three dimensions

Approximation of a potential in `L²` by bounded Schwartz functions,
combined with the kinetic graph bound, gives an arbitrarily small
relative bound. No pointwise boundedness or regularity of the potential
is assumed. The free and interacting self-adjoint operators have exactly
the same domain.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter QuantumMechanics SpaceDHilbertSpace
open scoped SchwartzMap

namespace QM.WaveOperators

/-- Real, a.e. measurable, square-integrable potential. Values on null
sets have no effect on the multiplication operator. -/
structure Potential where
  val : Space 3 → ℝ
  square : MemLp val 2 volume

namespace Potential

/-- Bounded potentials of compact support, including discontinuous ones. -/
def compact {v : Space 3 → ℝ} (hs : HasCompactSupport v)
    (hm : AEStronglyMeasurable v volume) (C : ℝ) (hb : ∀ᵐ x ∂volume, ‖v x‖ ≤ C) :
    Potential := ⟨v, hs.memLp_of_bound hm C hb⟩

variable (V : Potential)

abbrev op := multiplier V.val

theorem selfAdjoint : IsSelfAdjoint V.op :=
  multiplier_selfAdjoint V.square.aestronglyMeasurable

/-- The potential itself as a complex `L²` vector. -/
def profile : SpaceDHilbertSpace 3 := (V.square.ofReal (K := ℂ)).toLp _

theorem profile_ae : V.profile =ᵐ[volume] fun x => (V.val x : ℂ) :=
  (V.square.ofReal (K := ℂ)).coeFn_toLp

theorem mem_of_bounded {u : SpaceDHilbertSpace 3} {M : ℝ}
    (hu : ∀ᵐ x ∂volume, ‖u x‖ ≤ M) : u ∈ V.op.domain := by
  apply (mem_multiplier u).mpr
  refine (V.square.ofReal (K := ℂ)).of_le_mul (c := M)
    ((V.square.ofReal (K := ℂ)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) ?_
  filter_upwards [hu] with x hx
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- The estimate used to pass from pointwise dispersion to Cook's criterion. -/
theorem norm_le (u : V.op.domain) {M : ℝ}
    (hu : ∀ᵐ x ∂volume, ‖(u : SpaceDHilbertSpace 3) x‖ ≤ M) :
    ‖V.op u‖ ≤ M * ‖V.profile‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [multiplier_apply u, V.profile_ae, hu] with x hv hp hx
  rw [hv, hp, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

variable (P : Particle)

theorem domain_le : (P.free 3).domain ≤ V.op.domain :=
  fun x hx => V.mem_of_bounded (P.kinetic_bound ⟨x, hx⟩)

private theorem split_bound (u : (P.free 3).domain) (f : 𝓢(Space 3, ℂ)) :
    ‖V.op (Submodule.inclusion (V.domain_le P) u)‖ ≤
      embedConst * (‖(u : SpaceDHilbertSpace 3)‖ + P.scale⁻¹ * ‖P.free 3 u‖) *
        ‖V.profile - schwartzIncl volume f‖ +
      SchwartzMap.seminorm ℝ 0 0 f * ‖(u : SpaceDHilbertSpace 3)‖ := by
  let y : SpaceDHilbertSpace 3 := u
  let z := V.op (Submodule.inclusion (V.domain_le P) u)
  let C := SchwartzMap.seminorm ℝ 0 0 f
  have hm : MemLp (fun x => f x * y x) 2 volume := by
    refine (Lp.memLp y).of_le_mul (c := C)
      (f.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable y)) ?_
    exact Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (f.norm_le_seminorm ℝ _) (norm_nonneg _)
  let w := hm.toLp _
  have h₁ : ‖w‖ ≤ C * ‖y‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [show w x = f x * y x from hx, norm_mul]
    exact mul_le_mul_of_nonneg_right (f.norm_le_seminorm ℝ _) (norm_nonneg _)
  have h₂ : ‖z - w‖ ≤ embedConst * (‖y‖ + P.scale⁻¹ * ‖P.free 3 u‖) *
      ‖V.profile - schwartzIncl volume f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub z w, Lp.coeFn_sub V.profile (schwartzIncl volume f),
      multiplier_apply (Submodule.inclusion (V.domain_le P) u), hm.coeFn_toLp, V.profile_ae,
      SchwartzSubmodule.schwartzEquiv_coe_ae (μ := volume) f, P.kinetic_bound u]
        with x hsub hsub' hv hw hp hf hx
    have hz : z x = (V.val x : ℂ) * y x := hv
    have hsf : schwartzIncl volume f x = f x := hf
    simp only [hsub, hsub', Pi.sub_apply, hz, show w x = f x * y x from hw,
      hp, hsf, ← sub_mul, norm_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  exact (norm_le_norm_sub_add z w).trans (add_le_add h₂ h₁)

/-- Infinitesimal kinetic boundedness for every real `L²(ℝ³)` potential. -/
theorem relative_bound (a : ℝ) (ha : 0 < a) :
    ∃ b : ℝ, ∀ (x : SpaceDHilbertSpace 3) (hx : x ∈ (P.free 3).domain),
      ‖V.op ⟨x, V.domain_le P hx⟩‖ ≤ a * ‖P.free 3 ⟨x, hx⟩‖ + b * ‖x‖ := by
  let D := embedConst * P.scale⁻¹
  have hD : 0 ≤ D := mul_nonneg embedConst_nonneg (inv_nonneg.mpr P.scale_pos.le)
  have hD₁ : 0 < D + 1 := by positivity
  obtain ⟨z, ⟨f, rfl⟩, hf⟩ := (SchwartzSubmodule.dense 3 volume).exists_dist_lt V.profile
    (div_pos ha hD₁)
  let E := ‖V.profile - schwartzIncl volume f‖
  have hE : E * D ≤ a := by
    rw [dist_eq_norm, lt_div_iff₀ hD₁] at hf
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _)).trans hf.le
  refine ⟨embedConst * E + SchwartzMap.seminorm ℝ 0 0 f, fun x hx => ?_⟩
  let u : (P.free 3).domain := ⟨x, hx⟩
  refine (V.split_bound P u f).trans ?_
  calc
    _ = E * D * ‖P.free 3 u‖ + (embedConst * E + SchwartzMap.seminorm ℝ 0 0 f) * ‖x‖ := by
      dsimp [D, E, u]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hE (norm_nonneg _)) le_rfl

theorem perturbation : IsPerturbation (P.free 3) V.op where
  symmetric := LinearPMap.IsSelfAdjoint.isSymmetric V.selfAdjoint
  dom := V.domain_le P
  bound := by
    obtain ⟨b, hb⟩ := V.relative_bound P (1 / 2) (by norm_num)
    exact ⟨1 / 2, b, by norm_num, hb⟩

end Potential

namespace Particle
variable (P : Particle) (V : Potential)

/-- The sum on the common domain, without an arbitrary extension. -/
abbrev total := P.free 3 + V.op

theorem total_selfAdjoint : IsSelfAdjoint (P.total V) :=
  (V.perturbation P).selfAdjoint (P.free_selfAdjoint 3)

theorem total_domain : (P.total V).domain = (P.free 3).domain :=
  (V.perturbation P).domain

abbrev interacting : Dynamics (SpaceDHilbertSpace 3) :=
  Dynamics.ofHamiltonian P.h (P.total V) (P.total_selfAdjoint V)

end Particle

end QM.WaveOperators
