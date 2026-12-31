module

public import QM.Hubbard.DimerEncoding
public import QM.BoseHubbard.DimerTransfer

/-! # Exact dimer dynamics, pair transfer and sector revival -/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

namespace Dimer

open QM.BoseHubbard.Dimer (b b_sq b_norm_sq conj_b)

open Boson.BeamSplitter (oneEach bothLeft bothRight)
open scoped lp

open BoseHubbard.Dimer (branch gap level mix staySep stayEven τ)
open Complex (I)

theorem encode_eigen (h : Hbar) (t U s : ℝ) (v : Boson.core BMode)
    (hv : v.val ∈ BTwo) (E : ℝ) (he : BoseHubbard.Dimer.energy t U v = (E : ℂ) • v) :
    Bounded.evolve h (H t U) s (encode v.val) = Spectral.phase h E s • encode v.val := by
  apply stationary_phase
  rw [encode_core _ _ _ hv, he, Submodule.coe_smul, map_smul]

theorem encode_branch (h : Hbar) (t U s r : ℝ) (hr : r ^ 2 = U ^ 2 + 16 * t ^ 2)
    (x y : ℂ) :
    Bounded.evolve h (H t U) s (encode (branch t U r x y : BSpace)) =
      Spectral.phase h (level U r) s • encode (branch t U r x y : BSpace) := by
  exact encode_eigen h t U s _ (BoseHubbard.Dimer.state_sector _ _ _) _
    (BoseHubbard.Dimer.branch_eigen t U r hr x y)

theorem encode_minus (h : Hbar) (t U s : ℝ) :
    Bounded.evolve h (H t U) s (encode (BoseHubbard.Dimer.minus : BSpace)) =
      Spectral.phase h U s • encode (BoseHubbard.Dimer.minus : BSpace) := by
  refine encode_eigen h t U s _ ?_ _ (BoseHubbard.Dimer.energy_minus t U)
  simpa [BoseHubbard.Dimer.state] using BoseHubbard.Dimer.state_sector 0 0 1

theorem encode_flow (h : Hbar) (t U s : ℝ) {v : BSpace} (hv : v ∈ BTwo) :
    Bounded.evolve h (H t U) s (encode v) = encode (BoseHubbard.Dimer.flow h t U s v) := by
  rw [BoseHubbard.Dimer.sector_state hv, BoseHubbard.Dimer.flow_spectral,
    BoseHubbard.Dimer.eigenspace_decomposition t U]
  simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul,
    encode_branch h t U s _ (BoseHubbard.Dimer.gap_sq t U),
    encode_branch h t U s (-gap t U) (by rw [neg_sq, BoseHubbard.Dimer.gap_sq]),
    encode_minus]

theorem triplet_flow (h : Hbar) (t U s : ℝ) {v : Vec} (hv : IsTriplet v) :
    Bounded.evolve h (H t U) s v = v := by
  have he : H t U v = ((0 : ℝ) : ℂ) • v := by simp [triplet_energy hv]
  rw [stationary_phase h he]
  simp [Spectral.phase]

theorem singlet_flow (h : Hbar) (t U s : ℝ) (x y z : ℂ) :
    Bounded.evolve h (H t U) s (evenOdd x y z) = Spectral.phase h (U / 2) s •
      evenOdd (staySep h t U s * x + mix h t U s * y)
        (mix h t U s * x + stayEven h t U s * y) (Spectral.phase h (U / 2) s * z) := by
  rw [← encode_state, encode_flow _ _ _ _ (BoseHubbard.Dimer.state_sector _ _ _),
    BoseHubbard.Dimer.flow_state, map_smul, encode_state]

theorem flow_state (h : Hbar) (t U s : ℝ) (x y z r a c : ℂ) :
    Bounded.evolve h (H t U) s (state x y z r a c) =
      Spectral.phase h (U / 2) s •
        evenOdd (staySep h t U s * x + mix h t U s * y)
          (mix h t U s * x + stayEven h t U s * y) (Spectral.phase h (U / 2) s * z)
        + triplets r a c := by
  rw [state, map_add, singlet_flow,
    triplet_flow h _ _ _ ⟨triplets_sector _ _ _, spinSq_triplets _ _ _⟩]

theorem flow_separated (h : Hbar) (t U s : ℝ) :
    Bounded.evolve h (H t U) s singlet = Spectral.phase h (U / 2) s •
      evenOdd (staySep h t U s) (mix h t U s) 0 := by
  simpa [evenOdd] using singlet_flow h t U s 1 0 0

theorem left_sector : Boson.ket bothLeft ∈ BTwo := by
  rw [← BoseHubbard.Dimer.left_state]
  exact BoseHubbard.Dimer.state_sector _ _ _

theorem pair_superposition (h : Hbar) {ε : ℝ} (hε : 0 < ε) :
    Bounded.evolve h (H (Real.sqrt 3 * ε) (4 * ε)) (τ h ε) (e 0) =
      ((I - 1) / 2) • e 0 + ((I + 1) / 2) • e 1 := by
  rw [← encode_left, encode_flow _ _ _ _ left_sector, BoseHubbard.Dimer.pair_superposition h hε,
    map_add, map_smul, map_smul, encode_left, encode_right]

theorem pair_transfer (h : Hbar) {ε : ℝ} (hε : 0 < ε) :
    Bounded.evolve h (H (Real.sqrt 3 * ε) (4 * ε)) (2 * τ h ε) (e 0) = -e 1 := by
  rw [← encode_left, encode_flow _ _ _ _ left_sector, BoseHubbard.Dimer.pair_transfer h hε,
    map_neg, encode_right]

theorem revival (h : Hbar) {ε : ℝ} (hε : 0 < ε) {v : Vec} (hv : v ∈ twoSpace) :
    Bounded.evolve h (H (Real.sqrt 3 * ε) (4 * ε)) (4 * τ h ε) v = v := by
  obtain ⟨x,y,z,r,a,c,rfl⟩ := sector_state hv
  rw [state, map_add, ← encode_state,
    encode_flow _ _ _ _ (BoseHubbard.Dimer.state_sector _ _ _),
    BoseHubbard.Dimer.revival h hε (BoseHubbard.Dimer.state_sector _ _ _),
    triplet_flow h _ _ _ ⟨triplets_sector _ _ _, spinSq_triplets _ _ _⟩]

end Dimer

end QM.Hubbard
end
