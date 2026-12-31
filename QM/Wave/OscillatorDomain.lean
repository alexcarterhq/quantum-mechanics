module

public import QM.Wave.OscillatorForm

/-!
# The closed oscillator Hamiltonian as a sum of operators

Its operator domain is exactly D(X²) ∩ D(P²). We prove a corresponding
weak equation against every finite-energy test vector. On the operator
domain even the two mixed products XP and PX exist.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped ComplexInnerProductSpace ComplexConjugate

namespace QM.Wave.Oscillator

open Coherent (annihilation creation)

variable (Q : Oscillator)

theorem form_of_domain {ψ : Hilbert} (hψ : ψ ∈ Q.hamiltonian.op.domain) :
    ψ ∈ position.domain ∧ ψ ∈ Q.momentumOperator.domain := by
  apply (Q.energy_form_domain_iff ψ).mp
  have hs := Complex.hasSum_re (Q.system.mean_energy ⟨ψ, hψ⟩)
  simpa only [Complex.ofReal_re, Q.system_level] using hs.summable

/-- The oscillator-domain test in terms of two successive ladder operations. -/
theorem number_domain_iff {ψ : Hilbert} (hv : Q.system.modes.repr ψ ∈ Coherent.domain) :
    ψ ∈ Q.hamiltonian.op.domain ↔
      annihilation ⟨Q.system.modes.repr ψ, hv⟩ ∈ Coherent.domain := by
  rw [← Coherent.energy_domain_iff Q.hbar Q.omega (mul_pos Q.hbar_pos Q.omega_pos).ne']
  exact Q.system.mem_domain_iff ψ

private theorem creation_mem (v : Coherent.domain)
    (ha : annihilation v ∈ Coherent.domain) :
    creation v ∈ Coherent.domain := by
  have he : Coherent.lowerSeq (creation v) =
      ⇑(Coherent.number v ha + v.val) := by
    funext n
    change Coherent.step n * creation v (n + 1) = Coherent.number v ha n + v.val n
    rw [Coherent.creation_succ, ← mul_assoc, Coherent.step_sq, Coherent.number_apply]
    ring
  change Memℓp (Coherent.lowerSeq (creation v)) 2
  rw [he]
  exact (Coherent.number v ha + v.val).memℓp

/-- Both squares and both mixed products are defined on the Hamiltonian domain. -/
theorem second_products {ψ : Hilbert} (hψ : ψ ∈ Q.hamiltonian.op.domain)
    (hx : ψ ∈ position.domain) (hp : ψ ∈ Q.momentumOperator.domain) :
    (position ⟨ψ, hx⟩ ∈ position.domain ∧
      position ⟨ψ, hx⟩ ∈ Q.momentumOperator.domain) ∧
    (Q.momentumOperator ⟨ψ, hp⟩ ∈ position.domain ∧
      Q.momentumOperator ⟨ψ, hp⟩ ∈ Q.momentumOperator.domain) := by
  have hv := Q.repr_mem_ladder hx hp
  have ha := (Q.number_domain_iff hv).mp hψ
  have hc := creation_mem _ ha
  rw [← Q.ladder_domain_iff, ← Q.ladder_domain_iff, Q.repr_position hx hv,
    Q.repr_momentum hp hv, Coherent.position, Coherent.momentum]
  exact ⟨Coherent.domain.smul_mem _ (Coherent.domain.add_mem ha hc),
    Coherent.domain.smul_mem _ (Coherent.domain.sub_mem hc ha)⟩

/-- The number operator plus the vacuum offset, on its precise domain. -/
theorem repr_hamiltonian {ψ : Hilbert} (hψ : ψ ∈ Q.hamiltonian.op.domain)
    (hv : Q.system.modes.repr ψ ∈ Coherent.domain) :
    Q.system.modes.repr (Q.hamiltonian.op ⟨ψ, hψ⟩) =
      Coherent.oscillatorAction Q.hbar Q.omega ⟨Q.system.modes.repr ψ, hv⟩
        ((Q.number_domain_iff hv).mp hψ) := by
  apply lp.ext
  funext n
  rw [Coherent.oscillatorAction_apply]
  exact Q.system.coefficient ⟨ψ, hψ⟩ n

private theorem pairing (v w : Coherent.domain)
    (ha : annihilation v ∈ Coherent.domain) :
    ⟪Coherent.oscillatorAction Q.hbar Q.omega v ha, w.val⟫ =
      ((Q.hbar * Q.omega / 2 : ℝ) : ℂ) *
        (⟪annihilation v, annihilation w⟫ + ⟪creation v, creation w⟫) := by
  have hc := creation_mem v ha
  have hA : ⟪Coherent.number v ha, w.val⟫ = ⟪annihilation v, annihilation w⟫ := by
    rw [← inner_conj_symm, ← inner_conj_symm (annihilation v) (annihilation w)]
    exact congrArg (starRingEnd ℂ) (Coherent.adjoint_pairing w ⟨annihilation v, ha⟩).symm
  have hC : ⟪creation v, creation w⟫ = ⟪v.val, w.val⟫ + ⟪annihilation v, annihilation w⟫ := by
    rw [← Coherent.adjoint_pairing ⟨creation v, hc⟩ w,
      sub_eq_iff_eq_add.mp (Coherent.commutator v hc ha), inner_add_left]
    exact congrArg (⟪v.val, w.val⟫ + ·) hA
  rw [hC, Coherent.oscillatorAction, inner_smul_left, inner_add_left, hA, inner_smul_left]
  simp only [Complex.conj_ofReal, map_div₀, map_one, map_ofNat,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

private theorem form_pairing (v w : Coherent.domain) :
    (((1 / (2 * Q.mass) : ℝ) : ℂ) *
      ⟪Coherent.momentum Q.momentumWidth v, Coherent.momentum Q.momentumWidth w⟫ +
      ((Q.mass * Q.omega ^ 2 / 2 : ℝ) : ℂ) *
      ⟪Coherent.position Q.positionWidth v, Coherent.position Q.positionWidth w⟫) =
      ((Q.hbar * Q.omega / 2 : ℝ) : ℂ) *
        (⟪annihilation v, annihilation w⟫ + ⟪creation v, creation w⟫) := by
  have h₁ : ((1 / (2 * Q.mass) : ℝ) : ℂ) *
      (conj (Complex.I * Q.momentumWidth) * (Complex.I * Q.momentumWidth)) =
      ((Q.hbar * Q.omega / 4 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, Q.momentumWidth_sq,
      ← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    have hm := Q.mass_pos.ne'
    field_simp
    ring
  have h₂ : ((Q.mass * Q.omega ^ 2 / 2 : ℝ) : ℂ) *
      (conj (Q.positionWidth : ℂ) * Q.positionWidth) =
      ((Q.hbar * Q.omega / 4 : ℝ) : ℂ) := by
    rw [Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow, Q.positionWidth_sq,
      ← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    have hm := Q.mass_pos.ne'
    have hw := Q.omega_pos.ne'
    field_simp
    ring
  rw [Coherent.momentum, Coherent.momentum, Coherent.position, Coherent.position,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    ← mul_assoc (conj (Complex.I * Q.momentumWidth)), ← mul_assoc, h₁,
    ← mul_assoc (conj (Q.positionWidth : ℂ)), ← mul_assoc ((Q.mass * Q.omega ^ 2 / 2 : ℝ) : ℂ),
    h₂, inner_sub_left, inner_sub_right, inner_sub_right, inner_add_left,
    inner_add_right, inner_add_right]
  push_cast
  ring

/-- The polarized oscillator energy, conjugate linear in its first argument. -/
def energyPair {ψ φ : Hilbert}
    (hx : ψ ∈ position.domain) (hp : ψ ∈ Q.momentumOperator.domain)
    (hx' : φ ∈ position.domain) (hp' : φ ∈ Q.momentumOperator.domain) : ℂ :=
  ((1 / (2 * Q.mass) : ℝ) : ℂ) *
    ⟪Q.momentumOperator ⟨ψ, hp⟩, Q.momentumOperator ⟨φ, hp'⟩⟫ +
  ((Q.mass * Q.omega ^ 2 / 2 : ℝ) : ℂ) *
    ⟪position ⟨ψ, hx⟩, position ⟨φ, hx'⟩⟫

theorem energyPair_conj {ψ φ : Hilbert}
    (hx : ψ ∈ position.domain) (hp : ψ ∈ Q.momentumOperator.domain)
    (hx' : φ ∈ position.domain) (hp' : φ ∈ Q.momentumOperator.domain) :
    conj (Q.energyPair hx hp hx' hp') = Q.energyPair hx' hp' hx hp := by
  simp only [energyPair, map_add, map_mul, Complex.conj_ofReal, inner_conj_symm]

/-- Pair the oscillator image with any vector of finite mean energy. -/
theorem weak_equation {ψ φ : Hilbert} (hψ : ψ ∈ Q.hamiltonian.op.domain)
    (hx : ψ ∈ position.domain) (hp : ψ ∈ Q.momentumOperator.domain)
    (hx' : φ ∈ position.domain) (hp' : φ ∈ Q.momentumOperator.domain) :
    ⟪Q.hamiltonian.op ⟨ψ, hψ⟩, φ⟫ = Q.energyPair hx hp hx' hp' := by
  have hv := Q.repr_mem_ladder hx hp
  have hw := Q.repr_mem_ladder hx' hp'
  let v : Coherent.domain := ⟨Q.system.modes.repr ψ, hv⟩
  let w : Coherent.domain := ⟨Q.system.modes.repr φ, hw⟩
  unfold energyPair
  rw [← Q.system.modes.repr.inner_map_map (Q.hamiltonian.op _) φ,
    ← Q.system.modes.repr.inner_map_map (Q.momentumOperator _) (Q.momentumOperator _),
    ← Q.system.modes.repr.inner_map_map (position _) (position _),
    Q.repr_hamiltonian hψ hv, Q.repr_momentum hp hv, Q.repr_momentum hp' hw,
    Q.repr_position hx hv, Q.repr_position hx' hw]
  exact (Q.pairing v w ((Q.number_domain_iff hv).mp hψ)).trans (Q.form_pairing v w).symm

/-- Exact weak formulation. The initial and final vectors are arbitrary L²
classes. Existence of a square-integrable representative of the functional
on the right recovers membership in the operator domain. -/
theorem graph_iff_weak (ψ χ : Hilbert) :
    (ψ, χ) ∈ Q.hamiltonian.op.graph ↔
      ∃ (hx : ψ ∈ position.domain) (hp : ψ ∈ Q.momentumOperator.domain),
      ∀ (φ : Hilbert) (hx' : φ ∈ position.domain) (hp' : φ ∈ Q.momentumOperator.domain),
        ⟪χ, φ⟫ = Q.energyPair hx hp hx' hp' := by
  constructor
  · intro hg
    have hψ := LinearPMap.mem_domain_of_mem_graph hg
    obtain ⟨hx, hp⟩ := Q.form_of_domain hψ
    rw [(LinearPMap.image_iff hψ).mpr hg]
    exact ⟨hx, hp, fun _ => Q.weak_equation hψ hx hp⟩
  · rintro ⟨hx, hp, h⟩
    have he (n : ℕ) : Q.system.modes.repr χ n =
        (Q.system.level n : ℂ) * Q.system.modes.repr ψ n := by
      have hm := Q.system.mode_mem_domain n
      obtain ⟨hx', hp'⟩ := Q.form_of_domain hm
      have hw := Q.weak_equation hm hx' hp' hx hp
      rw [Q.system.hamiltonian_mode, inner_smul_left, Complex.conj_ofReal] at hw
      rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
        ← inner_conj_symm (Q.system.modes n) χ, h _ hx' hp', Q.energyPair_conj, ← hw]
    have hψ : ψ ∈ Q.hamiltonian.op.domain := by
      apply (Q.system.mem_domain_iff ψ).mpr
      simp_rw [← he]
      exact (Q.system.probability_hasSum χ).summable
    apply (LinearPMap.image_iff hψ).mp
    apply Q.system.modes.repr.injective
    apply lp.ext
    exact funext fun n => (he n).trans (Q.system.coefficient ⟨ψ, hψ⟩ n).symm

/-- Given both squares, their physical linear combination belongs to the
graph of the self-adjoint Hermite Hamiltonian. -/
theorem graph_of_squares {ψ : Hilbert}
    (hx : ψ ∈ position.domain) (hp : ψ ∈ Q.momentumOperator.domain)
    (hxx : position ⟨ψ, hx⟩ ∈ position.domain)
    (hpp : Q.momentumOperator ⟨ψ, hp⟩ ∈ Q.momentumOperator.domain) :
    (ψ, ((1 / (2 * Q.mass) : ℝ) : ℂ) • Q.momentumOperator ⟨_, hpp⟩ +
      ((Q.mass * Q.omega ^ 2 / 2 : ℝ) : ℂ) • position ⟨_, hxx⟩) ∈
        Q.hamiltonian.op.graph := by
  apply (Q.graph_iff_weak ψ _).mpr
  refine ⟨hx, hp, ?_⟩
  intro φ hx' hp'
  have hX := LinearPMap.IsSelfAdjoint.isSymmetric position_selfAdjoint
    ⟨_, hxx⟩ ⟨φ, hx'⟩
  have hP := LinearPMap.IsSelfAdjoint.isSymmetric Q.momentumOperator_selfAdjoint
    ⟨_, hpp⟩ ⟨φ, hp'⟩
  rw [inner_add_left, inner_smul_left, inner_smul_left,
    Complex.conj_ofReal, Complex.conj_ofReal, hP, hX]
  rfl

/-- The exact operator domain is D(X²) ∩ D(P²). -/
theorem domain_iff_squares (ψ : Hilbert) :
    ψ ∈ Q.hamiltonian.op.domain ↔
      ∃ (hx : ψ ∈ position.domain) (hp : ψ ∈ Q.momentumOperator.domain),
        position ⟨ψ, hx⟩ ∈ position.domain ∧
        Q.momentumOperator ⟨ψ, hp⟩ ∈ Q.momentumOperator.domain := by
  constructor
  · intro hψ
    obtain ⟨hx, hp⟩ := Q.form_of_domain hψ
    have h := Q.second_products hψ hx hp
    exact ⟨hx, hp, h.1.1, h.2.2⟩
  · rintro ⟨hx, hp, hxx, hpp⟩
    exact LinearPMap.mem_domain_of_mem_graph (Q.graph_of_squares hx hp hxx hpp)

theorem hamiltonian_eq_squares {ψ : Hilbert}
    (hx : ψ ∈ position.domain) (hp : ψ ∈ Q.momentumOperator.domain)
    (hxx : position ⟨ψ, hx⟩ ∈ position.domain)
    (hpp : Q.momentumOperator ⟨ψ, hp⟩ ∈ Q.momentumOperator.domain) :
    Q.hamiltonian.op ⟨ψ, (Q.domain_iff_squares ψ).mpr ⟨hx, hp, hxx, hpp⟩⟩ =
      ((1 / (2 * Q.mass) : ℝ) : ℂ) • Q.momentumOperator ⟨_, hpp⟩ +
      ((Q.mass * Q.omega ^ 2 / 2 : ℝ) : ℂ) • position ⟨_, hxx⟩ :=
  ((LinearPMap.image_iff ((Q.domain_iff_squares ψ).mpr ⟨hx, hp, hxx, hpp⟩)).mpr
    (Q.graph_of_squares hx hp hxx hpp)).symm

end QM.Wave.Oscillator
