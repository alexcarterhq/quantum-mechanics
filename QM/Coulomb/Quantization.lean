module

public import QM.Coulomb.SturmPair

/-!
# Quantization of the attractive Coulomb Hamiltonian

At energy E the auxiliary Coulomb family is total. The potential times a
putative eigenvector is orthogonal to all auxiliary levels of different
coupling. At the coinciding coupling the virial identity reduces the pairing
to the ordinary Hilbert space overlap. Thus no further levels or orthogonal
bound states at an existing level are possible.
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics SpaceDHilbertSpace PhyslibAlpha.Hydrogen
open scoped InnerProductSpace

variable (H : HydrogenAtom 3) {E : ℝ}

/-- An eigenstate perpendicular to all explicit modes at its energy must vanish.
The hypothesis is vacuous when E is outside the Bohr series. -/
theorem no_hidden_state (hk : 0 < H.k) (u : (hamiltonian H).domain)
    (hu : hamiltonian H u = (E : ℂ) • (u : SpaceDHilbertSpace 3))
    (h : ∀ n, H.energyLevel n = E → ∀ P,
      ⟪boundStateMapHS H (by decide) hk n P, (u : SpaceDHilbertSpace 3)⟫_ℂ = 0) :
    (u : SpaceDHilbertSpace 3) = 0 := by
  by_contra hne
  have hE := eigenvalue_negative H hk u hne hu
  obtain ⟨_,hv,_⟩ := separate_terms H u
  let y := H.potentialOperator ⟨_,hv⟩
  have hpair (n : ℕ) (P : (l : Fin (n + 1)) → harmonicSubmodule 3 l) :
      ⟪boundStateMapHS (sturmAtom H E n) (by decide) (sturm_positive H hE n) n P, y⟫_ℂ = 0 := by
    obtain ⟨hd,he⟩ := mode_eigen (sturmAtom H E n) (sturm_positive H hE n) n P
    rw [sturm_energy H hE n] at he
    let v : (hamiltonian (sturmAtom H E n)).domain := ⟨_,hd⟩
    by_cases hc : sturmCoupling H E n = H.k
    · have he' := level_of_sturm_eq H hE n hc
      have hsame (A : HydrogenAtom 3) (ha : 0 < A.k) (heq : A = H) :
          ⟪boundStateMapHS A (by decide) ha n P, y⟫_ℂ = 0 := by
        subst A
        obtain ⟨hm,hm'⟩ := mode_eigen H hk n P
        rw [he'] at hm'
        have hw := virial_pair H ⟨_,hm⟩ u hm' hu hv
        change ⟪boundStateMapHS H (by decide) hk n P, y⟫_ℂ =
          2 * (E : ℂ) * ⟪boundStateMapHS H (by decide) hk n P, (u : SpaceDHilbertSpace 3)⟫_ℂ at hw
        rwa [h n he' P, mul_zero] at hw
      exact hsame _ _ (sturm_eq_self H n hc)
    · exact recouple_orthogonal H hc u hu hv v he
  have hy := sturmian_total (by decide : 2 ≤ 3) (inverseLength_pos H hE)
    (sturmAtom H E) (sturm_positive H hE) (sturm_scale H hE) y hpair
  have hneg := potential_negative H hk ⟨_,hv⟩ hne
  change (⟪(u : SpaceDHilbertSpace 3), y⟫_ℂ).re < 0 at hneg
  simp [hy] at hneg

/-- Every nonzero L² eigenvector has exactly one principal index. -/
theorem quantization (hk : 0 < H.k) (u : (hamiltonian H).domain)
    (hne : (u : SpaceDHilbertSpace 3) ≠ 0)
    (hu : hamiltonian H u = (E : ℂ) • (u : SpaceDHilbertSpace 3)) :
    ∃! n : ℕ, H.energyLevel n = E := by
  have hex : ∃ n, H.energyLevel n = E := by
    by_contra ha
    exact hne (no_hidden_state H hk u hu fun n hn => (ha ⟨n,hn⟩).elim)
  obtain ⟨n, hn⟩ := hex
  exact ⟨n, hn, fun i hi => (H.energyLevel_strictMono (by decide) hk.ne').injective
    (hi.trans hn.symm)⟩

theorem point_iff (hk : 0 < H.k) :
    (E : ℂ) ∈ (hamiltonian H).pointSpectrum ↔ ∃ n, H.energyLevel n = E := by
  constructor
  · intro h
    obtain ⟨x,hx,hne⟩ := (Submodule.ne_bot_iff _).mp (LinearPMap.mem_pointSpectrum_iff.mp h)
    let u : (hamiltonian H).domain := ⟨x.val,x.property.1⟩
    have he := LinearMap.mem_ker.mp hx
    change hamiltonian H u - (E : ℂ) • (u : SpaceDHilbertSpace 3) = 0 at he
    exact (quantization H hk u (fun hz => hne (Subtype.ext hz)) (sub_eq_zero.mp he)).exists
  · rintro ⟨n,rfl⟩
    exact level_mem_pointSpectrum H hk n

/-- The full point spectrum as a subset of the complex plane. -/
theorem point_spectrum (hk : 0 < H.k) :
    (hamiltonian H).pointSpectrum = Set.range (fun n => (H.energyLevel n : ℂ)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨E,rfl⟩ := LinearPMap.IsSelfAdjoint.spectrum_real (closure_self_adjoint H)
      ((hamiltonian H).pointSpectrum_subset_spectrum hz)
    obtain ⟨n,rfl⟩ := (point_iff H hk).mp hz
    exact ⟨n,rfl⟩
  · rintro ⟨n,rfl⟩
    exact level_mem_pointSpectrum H hk n

end QM.Coulomb
