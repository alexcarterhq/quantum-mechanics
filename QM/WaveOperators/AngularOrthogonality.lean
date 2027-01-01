module

public import QM.WaveOperators.RadialFourier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orthogonality of distinct harmonic degrees

The product of two real exponential profiles depends on their sum of
inverse lengths. Redistribute this sum so that the two packets are bound
states of a single auxiliary Coulomb Hamiltonian at distinct energies.
Self-adjointness gives orthogonality. Exponential density extends the
argument to all radial profiles.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set QuantumMechanics SpaceDHilbertSpace Constants
open PhyslibAlpha.Hydrogen
open scoped InnerProductSpace

namespace QM.WaveOperators.Dollard.PartialWave

open Laplace

local notation "H" => SpaceDHilbertSpace 3
variable (A : HydrogenAtom 3) {l m : ℕ} (P : harmonicSubmodule 3 l) (Q : harmonicSubmodule 3 m)
local notation "T" => Coulomb.hamiltonian A
local notation "K" => Particle.free (particle A) 3
local notation "hK" => Particle.free_selfAdjoint (particle A) 3
local notation "a" => kineticCoeff A

theorem quotient_symmetric (u v : (T).domain) :
    ⟪quotient A u,(v : H)⟫_ℂ = ⟪(u : H),quotient A v⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [quotient_ae A u,quotient_ae A v] with q hu hv
  rw [hu,hv,RCLike.inner_apply,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

theorem common_coupling {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v)
    (he : u * ((l : ℝ)+1) = v * ((m : ℝ)+1)) :
    ⟪packet A P u,packet A Q v⟫_ℂ = 0 := by
  obtain ⟨x,hx,he₁⟩ := real_eigen A P hu
  obtain ⟨y,hy,he₂⟩ := real_eigen A Q hv
  have he₃ : (x : H) = packet A P u :=
    Lp.ext (hx.trans (packet_ae A P (z := u) hu).symm)
  have he₄ : (y : H) = packet A Q v :=
    Lp.ext (hy.trans (packet_ae A Q (z := v) hv).symm)
  rw [← he₃,← he₄]
  have hs := LinearPMap.IsSelfAdjoint.isSymmetric hK
    ⟨(x : H),mem_free A x⟩ ⟨(y : H),mem_free A y⟩
  change ⟪K _,(y : H)⟫_ℂ = ⟪(x : H),K _⟫_ℂ at hs
  have hcoef : 2 * (a : ℂ) * (u : ℂ) * ((l : ℂ)+1) =
      2 * (a : ℂ) * (v : ℂ) * ((m : ℂ)+1) := by
    rw [mul_assoc _ (u : ℂ),mul_assoc _ (v : ℂ)]
    congr 1
    exact_mod_cast he
  rw [he₁,he₂,inner_add_left,inner_add_right,inner_smul_left,inner_smul_left,
    inner_smul_right,inner_smul_right,quotient_symmetric,hcoef] at hs
  simp only [map_neg,map_mul,map_pow,map_ofNat,map_natCast,map_add,map_one,
    Complex.conj_ofReal,add_left_inj] at hs
  have hsep : -(a : ℂ) * (u : ℂ)^2 ≠ -(a : ℂ) * (v : ℂ)^2 := by
    apply (mul_right_inj' (neg_ne_zero.mpr
      (Complex.ofReal_ne_zero.mpr (kineticCoeff_pos A).ne'))).not.mpr
    exact_mod_cast (sq_eq_sq₀ hu.le hv.le).not.mpr hne
  exact (mul_eq_zero.mp (show (-(a : ℂ) * (u : ℂ)^2 - -(a : ℂ) * (v : ℂ)^2) *
    ⟪(x : H),(y : H)⟫_ℂ = 0 by rw [sub_mul,hs,sub_self])).resolve_left (sub_ne_zero.mpr hsep)

theorem inner_exponential {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v) (he : x+y = u+v) :
    ⟪packet A P x,packet A Q y⟫_ℂ = ⟪packet A P u,packet A Q v⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [packet_ae A P (z := x) hx,packet_ae A Q (z := y) hy,
    packet_ae A P (z := u) hu,packet_ae A Q (z := v) hv] with q h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,RCLike.inner_apply,RCLike.inner_apply]
  simp only [kernel,map_mul,← Complex.exp_conj,map_neg,Complex.conj_ofReal]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (Complex.exp (-(v * (‖q‖ : ℂ)))),
    ← Complex.exp_add,← Complex.exp_add]
  congr 2
  rw [← neg_add,← neg_add,← add_mul,← add_mul,← Complex.ofReal_add,← Complex.ofReal_add,
    add_comm y x,add_comm v u,he]

theorem packet_orthogonal (hne : l ≠ m) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ⟪packet A P x,packet A Q y⟫_ℂ = 0 := by
  let L := (l : ℝ) + 1
  let M := (m : ℝ) + 1
  have hL : 0 < L := by unfold L; positivity
  have hM : 0 < M := by unfold M; positivity
  let c := (x+y) / (L+M)
  have hc : 0 < c := div_pos (add_pos hx hy) (add_pos hL hM)
  have hs : x + y = c*M + c*L := by
    rw [← mul_add,add_comm M L]
    exact (div_mul_cancel₀ _ (add_pos hL hM).ne').symm
  have hn : c*M ≠ c*L := by
    intro h
    have he := mul_left_cancel₀ hc.ne' h
    apply hne
    exact_mod_cast (add_right_cancel he.symm : (l : ℝ) = m)
  rw [inner_exponential A P Q hx hy (mul_pos hc hM) (mul_pos hc hL) hs]
  exact common_coupling A P Q (mul_pos hc hM) (mul_pos hc hL) hn (mul_right_comm _ _ _)

theorem distinct_orthogonal (hne : l ≠ m) : space A P ≤ (space A Q)ᗮ := by
  apply space_le_of_packet A P (space A Q).isClosed_orthogonal
  intro x hx
  rw [Submodule.mem_orthogonal']
  have hle : space A Q ≤ (innerSL ℂ (packet A P x)).ker := by
    apply space_le_of_packet A Q (innerSL ℂ (packet A P x)).isClosed_ker
    intro y hy
    exact packet_orthogonal A P Q hne hx hy
  exact fun _ hv => hle hv

end QM.WaveOperators.Dollard.PartialWave
