module

public import QM.Hubbard.DimerEncoding
public import QM.BoseHubbard.DimerSpectrum

/-!
# Exact singlet and triplet energies of the two-electron dimer

Classify energies of the actual fermionic Hamiltonian in a fixed
number sector, retaining degeneracies when t or U vanishes.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

namespace Dimer

open QM.BoseHubbard.Dimer (b b_sq b_norm_sq conj_b)

open BoseHubbard.Dimer (gap level)

def SingletEnergy (t U E : ℝ) : Prop :=
  ∃ v : Vec, IsSinglet v ∧ v ≠ 0 ∧ H t U v = (E : ℂ) • v

def TwoEnergy (t U E : ℝ) : Prop :=
  ∃ v : Vec, v ∈ twoSpace ∧ v ≠ 0 ∧ H t U v = (E : ℂ) • v

theorem singlet_equations (t U E : ℝ) (x y z : ℂ) :
    H t U (evenOdd x y z) = (E : ℂ) • evenOdd x y z ↔
      -2 * t * y = (E : ℂ) * x ∧ -2 * t * x + U*y = (E : ℂ) * y ∧ U*z = (E : ℂ) * z := by
  rw [H_evenOdd, ← evenOdd_state, ← evenOdd_state x y z, state_smul]
  constructor
  · intro h
    obtain ⟨hx,hy,hz,_⟩ := state_injective h
    exact ⟨hx,hy,hz⟩
  rintro ⟨hx,hy,hz⟩
  rw [hx, hy, hz, mul_zero]

theorem singlet_energy_iff (t U E : ℝ) :
    SingletEnergy t U E ↔ BoseHubbard.Dimer.TwoEnergy t U E := by
  constructor
  · rintro ⟨v,hv,hn,he⟩
    obtain ⟨x,y,z,rfl⟩ := (singlet_iff _).mp hv
    obtain ⟨hx,hy,hz⟩ := (singlet_equations _ _ _ _ _ _).mp he
    refine BoseHubbard.Dimer.energy_of_state (x := x) (y := y) (z := z) ?_ ?_
    · by_contra! h
      simp [evenOdd, h] at hn
    rw [BoseHubbard.Dimer.energy_state, BoseHubbard.Dimer.state_smul, hx, hy, hz]
  rintro ⟨v,hv,hn,he⟩
  refine ⟨encode v.val, encode_singlet hv, ?_, ?_⟩
  · rw [← norm_ne_zero_iff, encode_norm hv, norm_ne_zero_iff]
    exact hn
  rw [encode_hamiltonian t U v hv, he, map_smul]

theorem singlet_levels (t U E : ℝ) :
    SingletEnergy t U E ↔ E = U ∨ E = level U (gap t U) ∨ E = level U (-gap t U) := by
  rw [singlet_energy_iff, BoseHubbard.Dimer.two_energy_iff]

theorem nonzero_singlet {t U E : ℝ} {v : Vec} (hv : v ∈ twoSpace)
    (he : H t U v = (E : ℂ) • v) (hn : E ≠ 0) : IsSinglet v := by
  refine ⟨hv, ?_⟩
  have hs := congrArg (spinSq Site) he
  rw [map_smul] at hs
  obtain ⟨x,y,z,r,s,u,rfl⟩ := sector_state hv
  rw [H_state, evenOdd_state, spinSq_evenOdd] at hs
  exact (smul_eq_zero.mp hs.symm).resolve_left (Complex.ofReal_ne_zero.mpr hn)

theorem zero_energy (t U : ℝ) : TwoEnergy t U 0 := by
  have h : IsTriplet (e 4) := (triplet_iff _).mpr ⟨0,1,0,by simp [triplets]⟩
  exact ⟨e 4, h.1, e_orthonormal.ne_zero _, by simp [triplet_energy h]⟩

theorem two_energy_iff (t U E : ℝ) :
    TwoEnergy t U E ↔ E = 0 ∨ E = U ∨ E = level U (gap t U) ∨ E = level U (-gap t U) := by
  rw [← singlet_levels]
  constructor
  · rintro ⟨v,hv,hn,he⟩
    by_cases h : E = 0
    · exact Or.inl h
    exact Or.inr ⟨v, nonzero_singlet hv he h, hn, he⟩
  rintro (rfl | ⟨v,hv,hn,he⟩)
  · exact zero_energy t U
  exact ⟨v,hv.1,hn,he⟩

theorem triplet_iff_zero {t U : ℝ} (ht : t ≠ 0) (hu : U ≠ 0)
    {v : Vec} (hv : v ∈ twoSpace) : IsTriplet v ↔ H t U v = 0 := by
  refine ⟨fun h => triplet_energy h t U, ?_⟩
  obtain ⟨x,y,z,r,s,u,rfl⟩ := sector_state hv
  intro he
  have hz : state 0 0 0 0 0 0 = 0 := by simp [state, evenOdd, triplets]
  rw [H_state, ← hz] at he
  obtain ⟨hy,hx,hz,_⟩ := state_injective he
  have ht' : -2 * (t : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr ht)
  have hy' := (mul_eq_zero.mp hy).resolve_left ht'
  have hz' := (mul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr hu)
  rw [hy', mul_zero, add_zero] at hx
  rw [(mul_eq_zero.mp hx).resolve_left ht', hy', hz', triplets_state]
  exact ⟨triplets_sector _ _ _, spinSq_triplets _ _ _⟩

end Dimer

end QM.Hubbard
end
