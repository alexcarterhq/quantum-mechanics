module

public import QM.Stone
public import QM.Spin
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Symmetries and time reversal

A complex unitary or antiunitary acts real-linearly. Its scalar action is
respectively the identity or complex conjugation. We derive the corresponding
action on inner products, transition probabilities, projective measurements,
and bounded and unbounded Schrödinger evolution. Spin one half supplies a
concrete antiunitary with square minus the identity.
-/

@[expose] public section
noncomputable section

open scoped ComplexInnerProductSpace ComplexConjugate

namespace QM.Symmetry

/-- The two scalar actions considered in the forward direction of Wigner's theorem. -/
inductive Kind
  | unitary
  | antiunitary

namespace Kind

/-- Action on complex coefficients. -/
def scalars : Kind → (ℂ →+* ℂ)
  | unitary => RingHom.id ℂ
  | antiunitary => starRingEnd ℂ

/-- Time orientation dictated by the action on i. -/
def sign : Kind → ℝ
  | unitary => 1
  | antiunitary => -1

def time (k : Kind) (t : ℝ) : ℝ := k.sign * t

@[simp] theorem time_zero (k : Kind) : k.time 0 = 0 := by simp [time]

@[simp] theorem time_time (k : Kind) (t : ℝ) : k.time (k.time t) = t := by
  cases k <;> simp [time, sign]

@[simp] theorem scalars_twice (k : Kind) (z : ℂ) : k.scalars (k.scalars z) = z := by
  cases k <;> simp [scalars]

@[simp] theorem scalars_real (k : Kind) (r : ℝ) : k.scalars (r : ℂ) = r := by
  cases k <;> simp [scalars]

@[simp] theorem scalars_re (k : Kind) (z : ℂ) : (k.scalars z).re = z.re := by
  cases k <;> simp [scalars]

@[simp] theorem norm_scalars (k : Kind) (z : ℂ) : ‖k.scalars z‖ = ‖z‖ := by
  cases k <;> simp [scalars]

theorem scalars_I (k : Kind) : k.scalars Complex.I = (k.sign : ℂ) * Complex.I := by
  cases k <;> simp [scalars, sign]

/-- Time orientation cancels the change of sign of i in the generator. -/
theorem generator_scalar (k : Kind) (h : Hbar) :
    k.scalars ((k.sign : ℂ) * (-Complex.I / (h.val : ℂ))) =
      -Complex.I / (h.val : ℂ) := by
  cases k <;> simp [scalars, sign, neg_div]

end Kind

/-- A real isometric equivalence with an explicit law on complex scalars. -/
structure Transform (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  kind : Kind
  map : H ≃ₗᵢ[ℝ] K
  semilinear : ∀ (z : ℂ) (x : H), map (z • x) = kind.scalars z • map x

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The transition probability for two normalized vectors. -/
def transition (x y : H) : ℝ := ‖⟪x, y⟫‖ ^ 2

namespace Transform

/-- Use a complex linear isometry equivalence as a symmetry. -/
def ofUnitary (U : H ≃ₗᵢ[ℂ] K) : Transform H K where
  kind := .unitary
  map := {
    toFun := U
    invFun := U.symm
    left_inv := U.symm_apply_apply
    right_inv := U.apply_symm_apply
    map_add' := map_add U
    map_smul' := fun r x => by
      change U (r • x) = r • U x
      rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
    norm_map' := U.norm_map }
  semilinear := fun z x => map_smul U z x

/-- Use a conjugate-linear isometry equivalence as a symmetry. -/
def ofAntiunitary (U : H ≃ₗᵢ⋆[ℂ] K) : Transform H K where
  kind := .antiunitary
  map := {
    toFun := U
    invFun := U.symm
    left_inv := U.symm_apply_apply
    right_inv := U.apply_symm_apply
    map_add' := map_add U
    map_smul' := fun r x => by
      change U (r • x) = r • U x
      rw [← Complex.coe_smul, U.map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul]
    norm_map' := U.norm_map }
  semilinear := fun z x => U.map_smulₛₗ z x

variable (S : Transform H K)

theorem inverse_smul (z : ℂ) (y : K) :
    S.map.symm (z • y) = S.kind.scalars z • S.map.symm y := by
  apply S.map.injective
  rw [S.map.apply_symm_apply, S.semilinear, Kind.scalars_twice, S.map.apply_symm_apply]

/-- An inverse transformation has the same scalar action and time orientation. -/
def inverse : Transform K H where
  kind := S.kind
  map := S.map.symm
  semilinear := S.inverse_smul

theorem map_I (x : H) : S.map (Complex.I • x) = (S.kind.sign : ℂ) • Complex.I • S.map x := by
  rw [S.semilinear, Kind.scalars_I, smul_smul]

theorem reverse_I (h : S.kind = .antiunitary) (x : H) :
    S.map (Complex.I • x) = -Complex.I • S.map x := by
  rw [S.semilinear, h, Kind.scalars, Complex.conj_I]

/-- The real part is recovered from the real inner product. -/
theorem inner_re (x y : H) : (⟪S.map x, S.map y⟫).re = (⟪x, y⟫).re := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let : InnerProductSpace ℝ K := InnerProductSpace.complexToReal
  exact S.map.inner_map_map x y

/-- The imaginary part is fixed by the scalar law applied to i times y. -/
theorem inner_map (x y : H) : ⟪S.map x, S.map y⟫ = S.kind.scalars ⟪x, y⟫ := by
  apply Complex.ext
  · rw [S.inner_re, Kind.scalars_re]
  · have h := S.inner_re x (Complex.I • y)
    rw [S.semilinear, inner_smul_right, inner_smul_right] at h
    cases hk : S.kind
    · simpa [hk, Kind.scalars] using h
    · rw [Kind.scalars, Complex.conj_im]
      simpa [hk, Kind.scalars] using h

theorem transition_preserved (x y : H) :
    transition (S.map x) (S.map y) = transition x y := by
  rw [transition, transition, S.inner_map, Kind.norm_scalars]

/-- The two scalar actions in a change of basis cancel, leaving a
complex-linear bounded operator even for an antiunitary. -/
def operator (A : H →L[ℂ] H) : K →L[ℂ] K where
  toFun y := S.map (A (S.map.symm y))
  map_add' y z := by simp only [map_add]
  map_smul' z y := by
    change S.map (A (S.map.symm (z • y))) = z • S.map (A (S.map.symm y))
    rw [S.inverse_smul, map_smul, S.semilinear, Kind.scalars_twice]
  cont := S.map.continuous.comp (A.continuous.comp S.map.symm.continuous)

@[simp] theorem operator_apply (A : H →L[ℂ] H) (x : H) :
    S.operator A (S.map x) = S.map (A x) := by
  change S.map (A (S.map.symm (S.map x))) = _
  rw [S.map.symm_apply_apply]

theorem operator_real_smul (r : ℝ) (A : H →L[ℂ] H) :
    S.operator ((r : ℂ) • A) = (r : ℂ) • S.operator A := by
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := S.map.surjective y
  rw [S.operator_apply, smul_apply, smul_apply, S.operator_apply,
    S.semilinear, Kind.scalars_real]

theorem expectation (A : H →L[ℂ] H) (x : H) :
    (⟪S.map x, S.operator A (S.map x)⟫).re = (⟪x, A x⟫).re := by
  rw [S.operator_apply, S.inner_re]

theorem weight (A : H →L[ℂ] H) (x : H) :
    Projective.weight (S.operator A) (S.map x) = Projective.weight A x := by
  rw [Projective.weight, S.operator_apply, S.map.norm_map, Projective.weight]

theorem select (A : H →L[ℂ] H) (x : H) (hp : 0 < Projective.weight A x) :
    Projective.select (S.operator A) (S.map x) (by rwa [S.weight]) =
      S.map (Projective.select A x hp) := by
  rw [Projective.select, S.operator_apply, S.map.norm_map, Projective.select, map_smul]

variable [CompleteSpace H] [CompleteSpace K]

theorem selfAdjoint {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (S.operator A) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hA ⊢
  intro x y
  obtain ⟨u, rfl⟩ := S.map.surjective x
  obtain ⟨v, rfl⟩ := S.map.surjective y
  change ⟪S.operator A (S.map u), S.map v⟫ = ⟪S.map u, S.operator A (S.map v)⟫
  rw [S.operator_apply, S.operator_apply, S.inner_map, S.inner_map]
  exact congrArg S.kind.scalars (hA u v)

theorem projection {A : H →L[ℂ] H} (hA : IsStarProjection A) :
    IsStarProjection (S.operator A) := by
  refine ⟨?_, S.selfAdjoint hA.isSelfAdjoint⟩
  change S.operator A * S.operator A = S.operator A
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := S.map.surjective y
  change S.operator A (S.operator A (S.map x)) = _
  rw [S.operator_apply, S.operator_apply, Projective.project_twice hA]

variable {ι : Type*} [Fintype ι]

/-- Conjugate a complete finite family of sharp events, including degeneracies. -/
def family (M : Projective.Family ι H) : Projective.Family ι K where
  event i := S.operator (M.event i)
  projection i := S.projection (M.projection i)
  orthogonal i j hij := by
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := S.map.surjective y
    change S.operator (M.event i) (S.operator (M.event j) (S.map x)) = 0
    rw [S.operator_apply, S.operator_apply]
    change S.map ((M.event i * M.event j) x) = _
    rw [M.orthogonal i j hij]
    exact map_zero S.map
  complete := by
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := S.map.surjective y
    rw [_root_.sum_apply]
    simp_rw [S.operator_apply]
    rw [← map_sum, ← _root_.sum_apply, M.complete]
    rfl

theorem family_weight (M : Projective.Family ι H) (i : ι) (x : H) :
    Projective.weight ((S.family M).event i) (S.map x) = Projective.weight (M.event i) x :=
  S.weight _ _

theorem family_mean (M : Projective.Family ι H) (a : ι → ℝ) (x : H) :
    (∑ i, a i * Projective.weight ((S.family M).event i) (S.map x)) =
      ∑ i, a i * Projective.weight (M.event i) x := by
  simp only [S.family_weight]

theorem family_variance (M : Projective.Family ι H) (a : ι → ℝ) (x : H) :
    (S.family M).variance a (S.map x) = M.variance a x := by
  simp only [Projective.Family.variance, S.family_weight]

/-- Spectral synthesis from real labels commutes with a change of frame. -/
theorem family_observable (M : Projective.Family ι H) (a : ι → ℝ) :
    (S.family M).observable a = S.operator (M.observable a) := by
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := S.map.surjective y
  rw [S.operator_apply]
  unfold Projective.Family.observable
  rw [_root_.sum_apply, _root_.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_apply, smul_apply, S.semilinear, Kind.scalars_real]
  exact congrArg ((a i : ℂ) • ·) (S.operator_apply (M.event i) x)

/-! ## Evolution for bounded and unbounded Hamiltonians -/

variable (h : Hbar)

omit [CompleteSpace H] [CompleteSpace K] in
private theorem transformed_derivative {ψ : ℝ → H} {x : H} {t : ℝ}
    (hd : HasDerivAt ψ ((-Complex.I / (h.val : ℂ)) • x) (S.kind.time t)) :
    HasDerivAt (fun r => S.map (ψ (S.kind.time r)))
      ((-Complex.I / (h.val : ℂ)) • S.map x) t := by
  have ht : HasDerivAt S.kind.time S.kind.sign t := hasDerivAt_const_mul S.kind.sign
  have hd' := (S.map.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt
    t (hd.scomp t ht)
  change HasDerivAt (fun r => S.map (ψ (S.kind.time r)))
    (S.map (S.kind.sign • ((-Complex.I / (h.val : ℂ)) • x))) t at hd'
  rw [← Complex.coe_smul, smul_smul, S.semilinear, Kind.generator_scalar] at hd'
  exact hd'

omit [CompleteSpace H] [CompleteSpace K] in
/-- The transformed curve solves the transformed bounded equation. For an
antiunitary the argument of the original curve is minus the new time. -/
theorem bounded_solution {A : H →L[ℂ] H} {ψ : ℝ → H}
    (hψ : Bounded.IsSolution h A ψ) :
    Bounded.IsSolution h (S.operator A) (fun t => S.map (ψ (S.kind.time t))) := by
  intro t
  change HasDerivAt _ ((-Complex.I / (h.val : ℂ)) • S.operator A (S.map (ψ (S.kind.time t)))) t
  rw [S.operator_apply]
  exact S.transformed_derivative h (t := t) (x := A (ψ (S.kind.time t))) (hψ (S.kind.time t))

theorem bounded_evolve (A : H →L[ℂ] H) (x : H) (t : ℝ) :
    S.map (Bounded.evolve h A t x) =
      Bounded.evolve h (S.operator A) (S.kind.time t) (S.map x) := by
  have hd := S.bounded_solution h (Bounded.evolve_solves h A x)
  have he := Bounded.evolve_eq_of_solution h (S.operator A) (S.map x)
    hd (by simp) (S.kind.time t)
  simpa only [Kind.time_time] using he.symm

/-- Intertwining includes the domain condition, expressed in the graph of
the target operator. No operator is applied outside its domain. -/
def Intertwines (A : H →ₗ.[ℂ] H) (B : K →ₗ.[ℂ] K) : Prop :=
  ∀ x : A.domain, (S.map (x : H), S.map (A x)) ∈ B.graph

variable {A : H →ₗ.[ℂ] H} {B : K →ₗ.[ℂ] K}

omit [CompleteSpace H] [CompleteSpace K] in
theorem mem_domain (hab : S.Intertwines A B) (x : A.domain) :
    S.map (x : H) ∈ B.domain :=
  LinearPMap.mem_domain_of_mem_graph (hab x)

omit [CompleteSpace H] [CompleteSpace K] in
theorem intertwines_apply (hab : S.Intertwines A B) (x : A.domain) :
    S.map (A x) = B ⟨_, S.mem_domain hab x⟩ :=
  (LinearPMap.image_iff (S.mem_domain hab x)).mpr (hab x)

omit [CompleteSpace H] [CompleteSpace K] in
theorem unbounded_expectation (hab : S.Intertwines A B) (x : A.domain) :
    (⟪S.map (x : H), B ⟨_, S.mem_domain hab x⟩⟫).re = (⟪(x : H), A x⟫).re := by
  rw [← S.intertwines_apply hab x, S.inner_re]

omit [CompleteSpace H] [CompleteSpace K] in
theorem unbounded_second_moment (hab : S.Intertwines A B) (x : A.domain) :
    ‖B ⟨_, S.mem_domain hab x⟩‖ ^ 2 = ‖A x‖ ^ 2 := by
  rw [← S.intertwines_apply hab x, S.map.norm_map]

omit [CompleteSpace H] [CompleteSpace K] in
theorem unbounded_solution (hab : S.Intertwines A B) {ψ : ℝ → H}
    (hψ : Spectral.IsSolution h A ψ) :
    Spectral.IsSolution h B (fun t => S.map (ψ (S.kind.time t))) := by
  obtain ⟨hdom, hd⟩ := hψ
  let v : ℝ → A.domain := fun t => ⟨ψ t, hdom t⟩
  refine ⟨fun t => S.mem_domain hab (v (S.kind.time t)), fun t => ?_⟩
  have h' := S.transformed_derivative h (t := t) (hd (S.kind.time t))
  rw [S.intertwines_apply hab] at h'
  exact h'

private theorem evolve_domain (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hab : S.Intertwines A B) (x : A.domain) (t : ℝ) :
    S.map (Spectral.evolve A ha h (S.kind.time t) (x : H)) =
      Spectral.evolve B hb h t (S.map (x : H)) := by
  have hx : Spectral.IsSolution h A (fun r => Spectral.evolve A ha h r (x : H)) :=
    ⟨Spectral.preserves_domain A ha h x, Spectral.derivative A ha h x⟩
  let y : B.domain := ⟨S.map (x : H), S.mem_domain hab x⟩
  have hy : Spectral.IsSolution h B (fun r => Spectral.evolve B hb h r (y : K)) :=
    ⟨Spectral.preserves_domain B hb h y, Spectral.derivative B hb h y⟩
  have he := Spectral.solution_unique h B (LinearPMap.IsSelfAdjoint.isSymmetric hb)
    (S.unbounded_solution h hab hx) hy (by simp [y])
  exact congrFun he t

/-- Uniqueness on the Hamiltonian domain and continuity of each bounded
propagator extend the covariance identity to every initial state. -/
theorem unbounded_evolve (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hab : S.Intertwines A B) (x : H) (t : ℝ) :
    S.map (Spectral.evolve A ha h t x) =
      Spectral.evolve B hb h (S.kind.time t) (S.map x) := by
  let D := {v : H | S.map (Spectral.evolve A ha h t v) =
    Spectral.evolve B hb h (S.kind.time t) (S.map v)}
  have hclosed : IsClosed D :=
    isClosed_eq (S.map.continuous.comp (Spectral.evolve A ha h t).continuous)
      ((Spectral.evolve B hb h (S.kind.time t)).continuous.comp S.map.continuous)
  have hm : (A.domain : Set H) ⊆ D := by
    intro v hv
    simpa only [D, Set.mem_ofPred_eq, Kind.time_time] using
      S.evolve_domain h ha hb hab ⟨v, hv⟩ (S.kind.time t)
  have hd : Dense (A.domain : Set H) := ha.dense_domain
  exact closure_minimal hm hclosed (hd x)

/-- Conversely the propagator identity determines the map on the Hamiltonian
graph. Differentiability at zero supplies target-domain membership. -/
theorem intertwines_of_evolve (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hc : ∀ x t, S.map (Spectral.evolve A ha h t x) =
      Spectral.evolve B hb h (S.kind.time t) (S.map x)) :
    S.Intertwines A B := by
  intro x
  have hd := S.transformed_derivative h (t := 0)
    (Spectral.derivative A ha h x (S.kind.time 0))
  have hx : (⟨_, Spectral.preserves_domain A ha h x (S.kind.time 0)⟩ : A.domain) = x := by
    apply Subtype.ext
    simp
  have horbit : (fun t => S.map (Spectral.evolve A ha h (S.kind.time t) (x : H))) =
      fun t => Spectral.evolve B hb h t (S.map (x : H)) := by
    funext t
    rw [hc, Kind.time_time]
  rw [hx, horbit] at hd
  have hm := (Spectral.domain_iff_differentiable B hb h (S.map (x : H)) 0).mpr
    hd.differentiableAt
  let y : B.domain := ⟨S.map (x : H), hm⟩
  have hy : (⟨_, Spectral.preserves_domain B hb h y 0⟩ : B.domain) = y := by
    apply Subtype.ext
    simp
  have hdy := Spectral.derivative B hb h y 0
  rw [hy] at hdy
  have hz : -Complex.I / (h.val : ℂ) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr h.2.ne')
  apply (LinearPMap.image_iff hm).mp
  exact (smul_right_inj hz).mp (hd.unique hdy)

theorem intertwines_iff_evolve (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) :
    S.Intertwines A B ↔ ∀ x t, S.map (Spectral.evolve A ha h t x) =
      Spectral.evolve B hb h (S.kind.time t) (S.map x) :=
  ⟨S.unbounded_evolve h ha hb, S.intertwines_of_evolve h ha hb⟩

/-- For self-adjoint operators graph inclusion in one direction forces
inclusion in the other. The inverse propagator identity supplies the proof. -/
theorem inverse_intertwines (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hab : S.Intertwines A B) : S.inverse.Intertwines B A := by
  let h₀ : Hbar := ⟨1, one_pos⟩
  apply S.inverse.intertwines_of_evolve h₀ hb ha
  intro y t
  change S.map.symm (Spectral.evolve B hb h₀ t y) =
    Spectral.evolve A ha h₀ (S.kind.time t) (S.map.symm y)
  apply S.map.injective
  rw [S.map.apply_symm_apply, S.unbounded_evolve h₀ ha hb hab, Kind.time_time,
    S.map.apply_symm_apply]

theorem domain_iff (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hab : S.Intertwines A B) (x : H) : S.map x ∈ B.domain ↔ x ∈ A.domain := by
  constructor
  · intro hx
    have hm := S.inverse.mem_domain (S.inverse_intertwines ha hb hab) ⟨S.map x, hx⟩
    change S.map.symm (S.map x) ∈ A.domain at hm
    rwa [S.map.symm_apply_apply] at hm
  · exact fun hx => S.mem_domain hab ⟨x, hx⟩

theorem time_reversal (hanti : S.kind = .antiunitary)
    (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hab : S.Intertwines A B) (x : H) (t : ℝ) :
    S.map (Spectral.evolve A ha h t x) = Spectral.evolve B hb h (-t) (S.map x) := by
  simpa [hanti, Kind.time, Kind.sign] using S.unbounded_evolve h ha hb hab x t

theorem unitary_covariance (hu : S.kind = .unitary)
    (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hab : S.Intertwines A B) (x : H) (t : ℝ) :
    S.map (Spectral.evolve A ha h t x) = Spectral.evolve B hb h t (S.map x) := by
  simpa [hu, Kind.time, Kind.sign] using S.unbounded_evolve h ha hb hab x t

/-- Specialization to the unbounded unitary conjugation API in Physlib. -/
theorem unitaryConj_evolve (U : H ≃ₗᵢ[ℂ] K) (ha : IsSelfAdjoint A)
    (x : H) (t : ℝ) :
    U (Spectral.evolve A ha h t x) = Spectral.evolve (U.unitaryConj A)
      (LinearPMap.unitaryConj_isSelfAdjoint ha U) h t (U x) := by
  have hab : (ofUnitary U).Intertwines A (U.unitaryConj A) := by
    intro y
    exact (LinearPMap.image_iff (U.map_mem_unitaryConj_domain y)).mp
      (U.unitaryConj_map_apply' y).symm
  exact (ofUnitary U).unitary_covariance h rfl ha
    (LinearPMap.unitaryConj_isSelfAdjoint ha U) hab x t

end Transform

/-! ## The full spectral law, including states outside the Hamiltonian domain -/

section SpectralStatistics

open MeasureTheory PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open WOTSpectralMeasure

variable [CompleteSpace H] [CompleteSpace K]

/-- The bounded Borel functional calculus for the chosen spectral resolution. -/
def boundedFunction (A : H →ₗ.[ℂ] H) (ha : IsSelfAdjoint A) {f : ℝ → ℂ}
    (hf : Measurable f) (hb : ∃ C : ℝ, ∀ r, ‖f r‖ ≤ C) : H →L[ℂ] H :=
  ContinuousLinearMapWOT.toCLM (boundedIntegral (Spectral.resolution A ha) f hf hb)

/-- A bounded spectral multiplier has the usual diagonal expectation. Apply
the norm identity to the multiplier plus 1 and plus i to extract both parts. -/
theorem boundedFunction_expectation (A : H →ₗ.[ℂ] H) (ha : IsSelfAdjoint A)
    {f : ℝ → ℂ} (hf : Measurable f) (hb : ∃ C : ℝ, ∀ r, ‖f r‖ ≤ C) (x : H) :
    ⟪x, boundedFunction A ha hf hb x⟫ = ∫ r, f r ∂(Spectral.resolution A ha).diagonalMeasure x := by
  classical
  let D := Spectral.resolution A ha
  let μ := D.diagonalMeasure x
  have hi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable hb.choose
    (Filter.Eventually.of_forall hb.choose_spec)
  have hi₂ : Integrable (fun r => ‖f r‖ ^ 2) μ := by
    apply Integrable.of_bound (hf.norm.pow_const 2).aestronglyMeasurable (hb.choose ^ 2)
    apply Filter.Eventually.of_forall
    intro r
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖f r‖)] using
      (sq_le_sq₀ (norm_nonneg (f r)) ((norm_nonneg _).trans (hb.choose_spec r))).mpr
        (hb.choose_spec r)
  have hnorm : ‖boundedFunction A ha hf hb x‖ ^ 2 = ∫ r, ‖f r‖ ^ 2 ∂μ :=
    boundedIntegral_norm_sq_eq_integral D hf hb x
  have pair (z : ℂ) :
      (conj z * ⟪x, boundedFunction A ha hf hb x⟫).re = (conj z * ∫ r, f r ∂μ).re := by
    have hz : Measurable (fun _ : ℝ => z) := measurable_const
    have hbz : ∃ C : ℝ, ∀ _ : ℝ, ‖z‖ ≤ C := ⟨‖z‖, fun _ => le_rfl⟩
    have hc := boundedIntegral_norm_sq_eq_integral D hz hbz x
    rw [boundedIntegral_const] at hc
    change ‖z • x‖ ^ 2 = ∫ _ : ℝ, ‖z‖ ^ 2 ∂μ at hc
    have hsum : ∃ C : ℝ, ∀ r, ‖z + f r‖ ≤ C :=
      ⟨‖z‖ + hb.choose, fun r => (norm_add_le _ _).trans (add_le_add le_rfl (hb.choose_spec r))⟩
    have hm := boundedIntegral_norm_sq_eq_integral D
      (f := (fun _ : ℝ => z) + f) (hz.add hf) hsum x
    rw [boundedIntegral_add D hz hf hbz hb, boundedIntegral_const] at hm
    change ‖z • x + boundedFunction A ha hf hb x‖ ^ 2 = ∫ r, ‖z + f r‖ ^ 2 ∂μ at hm
    rw [norm_add_sq (𝕜 := ℂ), inner_smul_left] at hm
    simp_rw [norm_add_sq (𝕜 := ℂ) z, RCLike.inner_apply'] at hm
    have hzf := hi.const_mul (conj z)
    have hzi := hzf.re.const_mul (2 : ℝ)
    have hzi' : Integrable (fun r => ‖z‖ ^ 2 + 2 * RCLike.re (conj z * f r)) μ :=
      (integrable_const _).add hzi
    rw [integral_add hzi' hi₂,
      integral_add (integrable_const _) hzi, integral_const_mul, integral_re hzf,
      integral_const_mul, ← hc, ← hnorm] at hm
    exact mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0) (add_left_cancel (add_right_cancel hm))
  apply Complex.ext
  · simpa using pair 1
  · simpa [Complex.mul_re] using pair Complex.I

/-- The characteristic function of the spectral law is the return amplitude
at physical time −ℏt. No normalization or differentiability is required. -/
theorem spectral_characteristic (A : H →ₗ.[ℂ] H) (ha : IsSelfAdjoint A)
    (h : Hbar) (x : H) (t : ℝ) :
    charFun ((Spectral.resolution A ha).diagonalMeasure x) t =
      ⟪x, Spectral.evolve A ha h (-h.val * t) x⟫ := by
  rw [charFun_apply_real, Spectral.evolve, Spectral.rescale]
  change _ = ⟪x, boundedFunction A ha (expFunction_measurable t) (expFunction_bounded t) x⟫
  rw [boundedFunction_expectation]
  simp only [expFunction, Complex.ofReal_mul]

namespace Transform

variable (S : Transform H K) {A : H →ₗ.[ℂ] H} {B : K →ₗ.[ℂ] K}

/-- Agreement of the propagators gives agreement of all spectral event laws,
by uniqueness of characteristic functions for finite measures. -/
theorem diagonalMeasure_of_evolve (h : Hbar) (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hc : ∀ x t, S.map (Spectral.evolve A ha h t x) =
      Spectral.evolve B hb h (S.kind.time t) (S.map x)) (x : H) :
    (Spectral.resolution B hb).diagonalMeasure (S.map x) =
      (Spectral.resolution A ha).diagonalMeasure x := by
  apply Measure.ext_of_charFun
  funext t
  have ht : S.kind.time (-h.val * S.kind.time t) = -h.val * t := by
    cases S.kind <;> simp [Kind.time, Kind.sign]
  have he := S.inner_map x (Spectral.evolve A ha h (-h.val * S.kind.time t) x)
  rw [hc, ht, ← spectral_characteristic, ← spectral_characteristic] at he
  cases hk : S.kind <;> simpa [hk, Kind.scalars, Kind.time, Kind.sign] using he

theorem diagonalMeasure (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hab : S.Intertwines A B) (x : H) :
    (Spectral.resolution B hb).diagonalMeasure (S.map x) =
      (Spectral.resolution A ha).diagonalMeasure x := by
  let h₀ : Hbar := ⟨1, one_pos⟩
  exact S.diagonalMeasure_of_evolve h₀ ha hb (S.unbounded_evolve h₀ ha hb hab) x

theorem energyLaw (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hab : S.Intertwines A B) (x : H) (hx : ‖x‖ = 1) :
    Spectral.energyLaw B hb (S.map x) ((S.map.norm_map x).trans hx) =
      Spectral.energyLaw A ha x hx := by
  apply Subtype.ext
  exact S.diagonalMeasure ha hb hab x

/-- For an antiunitary, a complex-valued bounded Borel multiplier must also
be conjugated. Real-valued functions are unchanged. -/
theorem functional_calculus (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hab : S.Intertwines A B) {f g : ℝ → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hbf : ∃ C : ℝ, ∀ r, ‖f r‖ ≤ C) (hbg : ∃ C : ℝ, ∀ r, ‖g r‖ ≤ C)
    (hfg : ∀ r, g r = S.kind.scalars (f r)) :
    S.operator (boundedFunction A ha hf hbf) = boundedFunction B hb hg hbg := by
  let P := S.operator (boundedFunction A ha hf hbf)
  let Q := boundedFunction B hb hg hbg
  have hq (y : K) : ⟪y, P y⟫ = ⟪y, Q y⟫ := by
    obtain ⟨x, rfl⟩ := S.map.surjective y
    unfold P Q
    rw [S.operator_apply, S.inner_map, boundedFunction_expectation, boundedFunction_expectation,
      S.diagonalMeasure ha hb hab]
    simp_rw [hfg]
    cases S.kind <;> simp [Kind.scalars, integral_conj]
  have he : P.toLinearMap = Q.toLinearMap := by
    apply (ext_inner_map _ _).mp
    intro y
    change ⟪P y, y⟫ = ⟪Q y, y⟫
    exact (inner_conj_symm (P y) y).symm.trans
      ((congrArg (starRingEnd ℂ) (hq y)).trans (inner_conj_symm (Q y) y))
  exact ContinuousLinearMap.ext fun y => DFunLike.congr_fun he y

/-- Projector covariance on every Borel set, including continuous spectrum. -/
theorem spectral_event (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hab : S.Intertwines A B) {s : Set ℝ} (hs : MeasurableSet s) :
    S.operator (Spectral.event A ha s) = Spectral.event B hb s := by
  let f := s.indicator (fun _ => (1 : ℂ))
  have hf : Measurable f := measurable_const.indicator hs
  have hbf : ∃ C : ℝ, ∀ r, ‖f r‖ ≤ C :=
    ⟨1, fun r => by by_cases hr : r ∈ s <;> simp [f, hr]⟩
  have hfg : ∀ r, f r = S.kind.scalars (f r) := fun r => by
    by_cases hr : r ∈ s <;> simp [f, hr]
  have he := S.functional_calculus ha hb hab hf hf hbf hbf hfg
  unfold boundedFunction at he
  rw [boundedIntegral_indicator _ hs, boundedIntegral_indicator _ hs] at he
  exact he

end Transform

end SpectralStatistics

/-! ## Kramers pairs -/

theorem kramers_orthogonal (S : Transform H H) (hanti : S.kind = .antiunitary)
    (hsq : ∀ x, S.map (S.map x) = -x) (x : H) : ⟪x, S.map x⟫ = 0 := by
  have h := S.inner_map (S.map x) x
  rw [hsq, inner_neg_left, hanti, Kind.scalars, inner_conj_symm] at h
  exact CharZero.neg_eq_self_iff.mp h

/-- Whenever time reversal squares to minus the identity and intertwines the
Hamiltonian with itself, each nonzero eigenstate of real energy has a nonzero
orthogonal partner at precisely the same energy. -/
theorem kramers_partner (S : Transform H H) (hanti : S.kind = .antiunitary)
    (hsq : ∀ x, S.map (S.map x) = -x) {A : H →ₗ.[ℂ] H}
    (ha : S.Intertwines A A) (x : A.domain) {e : ℝ} (he : A.IsEigenvector x (e : ℂ)) :
    ∃ y : A.domain, A.IsEigenvector y (e : ℂ) ∧ ⟪(x : H), (y : H)⟫ = 0 := by
  refine ⟨⟨S.map (x : H), S.mem_domain ha x⟩, ⟨?_, ?_⟩, kramers_orthogonal S hanti hsq x⟩
  · rw [← S.intertwines_apply ha x, he.apply_eq, S.semilinear, Kind.scalars_real]
  · exact fun hy => he.ne_zero (S.map.injective (hy.trans (map_zero S.map).symm))

/-! ## Spin one half -/

/-- Spin time reversal in the standard z basis. The minus sign makes Θ² = -1. -/
def flip (x : Spin.Space) : Spin.Space := !₂[-conj (x 1), conj (x 0)]

@[simp] theorem flip_flip (x : Spin.Space) : flip (flip x) = -x := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [flip, PiLp.toLp_apply]

def spinAntiunitary : Spin.Space ≃ₗᵢ⋆[ℂ] Spin.Space where
  toFun := flip
  invFun y := -flip y
  left_inv x := by simp
  right_inv x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [flip, PiLp.toLp_apply]
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [flip, PiLp.toLp_apply, add_comm]
  map_smul' z x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [flip, PiLp.toLp_apply]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖flip x‖ ^ 2 = ‖x‖ ^ 2
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, flip, add_comm]

def spinReversal : Transform Spin.Space Spin.Space := Transform.ofAntiunitary spinAntiunitary

theorem spin_reversal_square (x : Spin.Space) :
    spinReversal.map (spinReversal.map x) = -x := flip_flip x

theorem spin_partner_orthogonal (x : Spin.Space) : ⟪x, spinReversal.map x⟫ = 0 :=
  kramers_orthogonal spinReversal rfl spin_reversal_square x

theorem spin_reverses_up : spinReversal.map Spin.initial = Spin.down := by
  change flip Spin.initial = Spin.down
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [flip, Spin.initial, Spin.down, PiLp.toLp_apply]

theorem spin_reverses_X : spinReversal.operator Spin.pauliX = -Spin.pauliX := by
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := spinReversal.map.surjective y
  rw [Transform.operator_apply]
  change flip (Spin.pauliX x) = -(Spin.pauliX (flip x))
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [flip, Spin.pauliX, Spin.mat_apply, PiLp.toLp_apply]

theorem spin_reverses_Y : spinReversal.operator Spin.pauliY = -Spin.pauliY := by
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := spinReversal.map.surjective y
  rw [Transform.operator_apply]
  change flip (Spin.pauliY x) = -(Spin.pauliY (flip x))
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [flip, Spin.pauliY, Spin.mat_apply, PiLp.toLp_apply] <;> ring

theorem spin_reverses_Z : spinReversal.operator Spin.pauliZ = -Spin.pauliZ := by
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := spinReversal.map.surjective y
  rw [Transform.operator_apply]
  change flip (Spin.pauliZ x) = -(Spin.pauliZ (flip x))
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [flip, Spin.pauliZ, Spin.mat_apply, PiLp.toLp_apply]

/-- Time reversal also reverses the signed field coupling in the spin Hamiltonian. -/
theorem spin_reverses_field (h : Hbar) (ω : ℝ) :
    spinReversal.operator (Spin.hamiltonian h.val ω) = Spin.hamiltonian h.val (-ω) := by
  rw [Spin.hamiltonian_reverse]
  unfold Spin.hamiltonian
  rw [Transform.operator_real_smul, spin_reverses_X, smul_neg]

theorem spin_evolution (h : Hbar) (ω t : ℝ) (x : Spin.Space) :
    spinReversal.map (Bounded.evolve h (Spin.hamiltonian h.val ω) t x) =
      Bounded.evolve h (Spin.hamiltonian h.val (-ω)) (-t) (spinReversal.map x) := by
  rw [Transform.bounded_evolve, spin_reverses_field,
    show spinReversal.kind.time t = -t by change (-1 : ℝ) * t = -t; ring]

end QM.Symmetry
