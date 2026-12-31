module

public import QM.Hubbard.DimerSpin
public import QM.BoseHubbard.DimerAction
import Mathlib.Tactic.Module

/-!
# Exact relation between the Fermi and Bose dimers

An isometry from two spinless bosons to two spinful fermions in the
singlet sector identifies the two Hamiltonians at the same parameters.
It does not identify the whole Fock spaces or their field operators.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

namespace Dimer

open QM.BoseHubbard.Dimer (b b_sq b_norm_sq conj_b)

open Boson.BeamSplitter (oneEach bothLeft bothRight left_ne_pair pair_ne_right left_ne_right)
open scoped lp

abbrev BMode := Boson.BeamSplitter.Mode
abbrev BSpace := Boson.Space BMode
abbrev BTwo := Boson.sector BMode 2

/-- Keep only the two-boson sector. A pair becomes an onsite
up-down pair and the split occupation becomes the spin singlet. -/
def encode : BSpace →ₗ[ℂ] Vec where
  toFun x := x oneEach • singlet + x bothLeft • e 0 + x bothRight • e 1
  map_add' x y := by
    simp
    module
  map_smul' a x := by simp [smul_add, smul_smul]

theorem encode_state (x y z : ℂ) :
    encode (BoseHubbard.Dimer.state x y z : BSpace) = evenOdd x y z := by
  simp only [encode, LinearMap.coe_mk, AddHom.coe_mk, BoseHubbard.Dimer.state_separated,
    BoseHubbard.Dimer.state_left, BoseHubbard.Dimer.state_right, evenOdd, plus, minus]
  module

@[simp] theorem encode_left : encode (Boson.ket bothLeft) = e 0 := by
  simp [encode, left_ne_pair, left_ne_right]

@[simp] theorem encode_right : encode (Boson.ket bothRight) = e 1 := by
  simp [encode, Ne.symm pair_ne_right, Ne.symm left_ne_right]

@[simp] theorem encode_separated : encode (Boson.ket oneEach) = singlet := by
  simp [encode, Ne.symm left_ne_pair, pair_ne_right]

theorem encode_inner {v w : BSpace} (hv : v ∈ BTwo) (hw : w ∈ BTwo) :
    ⟪encode v, encode w⟫_ℂ = ⟪v, w⟫_ℂ := by
  rw [BoseHubbard.Dimer.sector_state hv, BoseHubbard.Dimer.sector_state hw,
    encode_state, encode_state, evenOdd_inner, BoseHubbard.Dimer.state_inner]

theorem encode_norm {v : BSpace} (hv : v ∈ BTwo) : ‖encode v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), encode_inner hv hv, inner_self_eq_norm_sq]

theorem encode_injective {v w : BSpace} (hv : v ∈ BTwo) (hw : w ∈ BTwo)
    (he : encode v = encode w) : v = w := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← encode_norm (BTwo.sub_mem hv hw), map_sub, he,
    sub_self, norm_zero]

theorem encode_singlet {v : BSpace} (hv : v ∈ BTwo) : IsSinglet (encode v) := by
  rw [BoseHubbard.Dimer.sector_state hv, encode_state, singlet_iff]
  exact ⟨_, _, _, rfl⟩

theorem singlet_range (v : Vec) : IsSinglet v ↔ ∃ w ∈ BTwo, encode w = v := by
  constructor
  · intro h
    obtain ⟨x,y,z,rfl⟩ := (singlet_iff v).mp h
    exact ⟨_, BoseHubbard.Dimer.state_sector x y z, encode_state x y z⟩
  rintro ⟨w, hw, rfl⟩
  exact encode_singlet hw

def singlets : Submodule ℂ Vec := twoSpace ⊓ LinearMap.ker (spinSq Site).toLinearMap

theorem mem_singlets (v : Vec) : v ∈ singlets ↔ IsSinglet v := Iff.rfl

def singletMap : BTwo →ₗ[ℂ] singlets :=
  (encode.comp BTwo.subtype).codRestrict singlets (fun w => encode_singlet w.property)

theorem singletMap_bijective : Function.Bijective singletMap := by
  constructor
  · intro v w h
    exact Subtype.ext (encode_injective v.property w.property (congrArg Subtype.val h))
  intro v
  obtain ⟨w, hw, he⟩ := (singlet_range v.val).mp v.property
  exact ⟨⟨w,hw⟩, Subtype.ext he⟩

def equivalence : BTwo ≃ₗᵢ[ℂ] singlets where
  toLinearEquiv := LinearEquiv.ofBijective singletMap singletMap_bijective
  norm_map' v := encode_norm v.property

theorem equivalence_apply (v : BTwo) : (equivalence v).val = encode v.val := rfl

theorem encode_core (t U : ℝ) (v : Boson.core BMode) (hv : v.val ∈ BTwo) :
    H t U (encode v.val) = encode (BoseHubbard.Dimer.energy t U v : BSpace) := by
  have hv' : v = BoseHubbard.Dimer.state (v.val oneEach)
      (b * (v.val bothLeft + v.val bothRight)) (b * (v.val bothLeft - v.val bothRight)) :=
    Subtype.ext (BoseHubbard.Dimer.sector_state hv)
  rw [hv', BoseHubbard.Dimer.energy_state, encode_state, H_evenOdd, encode_state]

theorem encode_hamiltonian (t U : ℝ)
    (v : (BoseHubbard.hamiltonian (BoseHubbard.Dimer.hopping t) (BoseHubbard.Dimer.sites U)).domain)
    (hv : v.val ∈ BTwo) :
    H t U (encode v.val) =
      encode (BoseHubbard.hamiltonian (BoseHubbard.Dimer.hopping t)
        (BoseHubbard.Dimer.sites U) v) := by
  let w := BoseHubbard.Dimer.state (v.val oneEach)
    (b * (v.val bothLeft + v.val bothRight)) (b * (v.val bothLeft - v.val bothRight))
  have hw : w.val = v.val := (BoseHubbard.Dimer.sector_state hv).symm
  let a : (BoseHubbard.hamiltonian (BoseHubbard.Dimer.hopping t)
    (BoseHubbard.Dimer.sites U)).domain := ⟨w.val, BoseHubbard.core_le _ _ w.property⟩
  have ha : a = v := Subtype.ext hw
  rw [← hw, encode_core t U w (hw.symm ▸ hv), ← BoseHubbard.Dimer.energy_on_core]
  exact congrArg (fun z => encode (BoseHubbard.hamiltonian _ _ z)) ha

end Dimer

end QM.Hubbard
end
