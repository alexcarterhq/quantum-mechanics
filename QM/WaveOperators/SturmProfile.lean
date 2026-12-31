module

public import QM.WaveOperators.SturmResolvent
public import QM.Coulomb.SturmDensity

/-!
# A fixed angular family of Coulomb Sturmians

For one homogeneous harmonic polynomial, use the same exponential
envelope for all radial Laguerre indices. Each function and its
quotient by the radius define L² vectors. The physical and free
resolvents both send the quotient to a multiple of the original.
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

/-- Inverse length associated to the common reference energy. -/
def κ : ℝ := inverseLength A (anchor A)

theorem κ_pos : 0 < κ A := inverseLength_pos A (anchor_negative A)

section Representation

/-- Real functions represented, after multiplying by a weight, by
vectors of a given complex subspace. -/
def represented (L : Submodule ℂ H) (w : Space 3 → ℝ) :
    Submodule ℝ (Space 3 → ℝ) where
  carrier := {f | ∃ v ∈ L, (v : Space 3 → ℂ) =ᵐ[volume] fun q => ((w q * f q : ℝ) : ℂ)}
  zero_mem' := by
    refine ⟨0, L.zero_mem, ?_⟩
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Space 3))] with q hq
    simpa only [Pi.zero_apply, mul_zero, Complex.ofReal_zero] using hq
  add_mem' := by
    rintro f g ⟨u,hu,he⟩ ⟨v,hv,hf⟩
    refine ⟨u+v,L.add_mem hu hv,?_⟩
    filter_upwards [he,hf,Lp.coeFn_add u v] with q hq hr hs
    simp only [hs,Pi.add_apply,hq,hr,mul_add,Complex.ofReal_add]
  smul_mem' := by
    rintro a f ⟨u,hu,he⟩
    refine ⟨(a : ℂ) • u,L.smul_mem _ hu,?_⟩
    filter_upwards [he,Lp.coeFn_smul (a : ℂ) u] with q hq hr
    simp only [hr,Pi.smul_apply,smul_eq_mul,hq,Complex.ofReal_mul,mul_left_comm]

theorem represented_iff {L : Submodule ℂ H} {w f : Space 3 → ℝ} {v : H}
    (hv : v =ᵐ[volume] fun q => ((w q * f q : ℝ) : ℂ)) :
    f ∈ represented L w ↔ v ∈ L := by
  constructor
  · rintro ⟨u,hu,he⟩
    exact (Lp.ext (he.trans hv.symm) : u = v) ▸ hu
  · exact fun h => ⟨v,h,hv⟩

def radialWeight (q : Space 3) : ℝ := ‖q‖⁻¹

theorem radial_succ (L : Submodule ℂ H) (k : ℝ) (P : MvPolynomial (Fin 3) ℝ) (n : ℕ) :
    radialPower k (n+1) P ∈ represented L radialWeight ↔
    radialPower k n P ∈ represented L 1 := by
  have he : (fun q => ((radialWeight q * radialPower k (n+1) P q : ℝ) : ℂ)) =ᵐ[volume]
      fun q => (((1 : Space 3 → ℝ) q * radialPower k n P q : ℝ) : ℂ) := by
    filter_upwards [ae_nonzero] with q hq
    have hn := norm_ne_zero_iff.mpr hq
    rw [radialWeight, Pi.one_apply, one_mul, radialPower, radialPower, pow_succ]
    field_simp
  constructor
  · rintro ⟨u,hu,h⟩
    exact ⟨u,hu,h.trans he⟩
  · rintro ⟨u,hu,h⟩
    exact ⟨u,hu,h.trans he.symm⟩

end Representation

namespace PartialWave

variable {l : ℕ} (P : harmonicSubmodule 3 l)

/-- Polynomial times a radial Laguerre function. -/
def shape (n : ℕ) (q : Space 3) : ℝ :=
  radialFactor (κ A) n (2*l+3-2) ‖q‖ * toFun P q

def angular (n : ℕ) : (i : Fin (n + l + 1)) → harmonicSubmodule 3 i :=
  Pi.single (⟨l, by omega⟩ : Fin (n+l+1)) P

def orbital (n : ℕ) : H :=
  boundStateMapHS (sturmAtom A (anchor A) (n+l)) (by decide)
    (sturm_positive A (anchor_negative A) (n+l)) (n+l) (angular P n)

theorem orbital_ae (n : ℕ) :
    orbital A P n =ᵐ[volume] fun q => (shape A P n q : ℂ) := by
  let B := sturmAtom A (anchor A) (n+l)
  have he : (orbital A P n : Space 3 → ℂ) =ᵐ[volume] fun q =>
      (boundStateMap B (n+l) (angular P n) q : ℂ) :=
    coeFn_mk (memHS_boundStateMap B (by decide) (sturm_positive A (anchor_negative A) (n+l))
      (n+l) (angular P n))
  unfold angular at he
  rw [boundStateMap_single] at he
  change (orbital A P n : Space 3 → ℂ) =ᵐ[volume] fun q =>
    (boundState B (n + l - l) l (toFun P) q : ℂ) at he
  rw [Nat.add_sub_cancel] at he
  unfold boundState B at he
  rw [sturm_scale A (anchor_negative A)] at he
  exact he

theorem orbital_eigen (n : ℕ) :
    ∃ hx : orbital A P n ∈ (hamiltonian (sturmAtom A (anchor A) (n+l))).domain,
      hamiltonian (sturmAtom A (anchor A) (n+l)) ⟨_,hx⟩ =
        (anchor A : ℂ) • orbital A P n := by
  have h := mode_eigen _ (sturm_positive A (anchor_negative A) (n+l)) (n+l) (angular P n)
  rw [sturm_energy A (anchor_negative A)] at h
  exact h

theorem orbital_domain (n : ℕ) : orbital A P n ∈ (T).domain := by
  have h := (orbital_eigen A P n).choose
  rwa [sturmAtom, recouple_domain] at h

/-- The same orbital divided by the radius. -/
def weighted (n : ℕ) : H := quotient A ⟨_, orbital_domain A P n⟩

theorem weighted_ae (n : ℕ) :
    weighted A P n =ᵐ[volume] fun q => ((radialWeight q * shape A P n q : ℝ) : ℂ) := by
  refine (quotient_ae A ⟨_, orbital_domain A P n⟩).trans ?_
  filter_upwards [orbital_ae A P n] with q hq
  rw [hq, Complex.ofReal_mul]
  rfl

theorem orbital_iff (L : Submodule ℂ H) (n : ℕ) :
    orbital A P n ∈ L ↔ shape A P n ∈ represented L 1 := by
  apply (represented_iff (w := 1) (f := shape A P n) (v := orbital A P n) _).symm
  simpa using orbital_ae A P n

theorem weighted_iff (L : Submodule ℂ H) (n : ℕ) :
    weighted A P n ∈ L ↔ shape A P n ∈ represented L radialWeight :=
  (represented_iff (weighted_ae A P n)).symm

theorem resolvent_orbital (n : ℕ) :
    (T).resolventLM (anchor A : ℂ)
      (((A.k : ℂ) - sturmCoupling A (anchor A) (n+l)) • weighted A P n) = orbital A P n ∧
    (K).resolventLM (anchor A : ℂ)
      ((-(sturmCoupling A (anchor A) (n+l) : ℂ)) • weighted A P n) = orbital A P n :=
  sturm_resolvent A (n+l) ⟨_,orbital_domain A P n⟩ (orbital_eigen A P n).choose
    (orbital_eigen A P n).choose_spec

theorem resolvent_mem_iff (L : Submodule ℂ H) (n : ℕ) :
    (T).resolventLM (anchor A : ℂ) (weighted A P n) ∈ L ↔ orbital A P n ∈ L := by
  have h := (resolvent_orbital A P n).1
  rw [map_smul] at h
  have hn : (A.k : ℂ) - sturmCoupling A (anchor A) (n+l) ≠ 0 :=
    sub_ne_zero.mpr (Complex.ofReal_injective.ne (coupling_ne A _).symm)
  rw [← h, L.smul_mem_iff hn]

theorem free_resolvent_mem_iff (L : Submodule ℂ H) (n : ℕ) :
    (K).resolventLM (anchor A : ℂ) (weighted A P n) ∈ L ↔ orbital A P n ∈ L := by
  have h := (resolvent_orbital A P n).2
  rw [map_smul] at h
  have hp : 0 < sturmCoupling A (anchor A) (n+l) := sturm_positive A (anchor_negative A) _
  have hn : -(sturmCoupling A (anchor A) (n+l) : ℂ) ≠ 0 :=
    neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hp.ne')
  rw [← h, L.smul_mem_iff hn]

end PartialWave
end QM.WaveOperators.Dollard
