module

public import QM.Coherent.State
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Creation and annihilation on their common domain

The operators are linear maps from a submodule of ℓ² into ℓ². Their common
domain consists exactly of the states with finite first number moment.
-/

@[expose] public section
noncomputable section
namespace QM.Coherent

open scoped lp ComplexConjugate InnerProductSpace

def step (n : ℕ) : ℂ := (Real.sqrt ((n : ℝ) + 1) : ℂ)

@[simp] theorem conj_step (n : ℕ) : conj (step n) = step n := Complex.conj_ofReal _

theorem step_ne_zero (n : ℕ) : step n ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))

theorem step_sq (n : ℕ) : step n * step n = (n : ℂ) + 1 := by
  rw [step, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl

theorem norm_step_sq (n : ℕ) : ‖step n‖ ^ 2 = (n : ℝ) + 1 := by
  rw [step, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]

/-- The formal action on coefficients, prior to the square-summability test. -/
def lowerSeq : Space →ₗ[ℂ] (ℕ → ℂ) where
  toFun v n := step n * v (n + 1)
  map_add' x y := by
    funext n
    change step n * (x (n + 1) + y (n + 1)) = _
    exact mul_add _ _ _
  map_smul' c x := by
    funext n
    change step n * (c * x (n + 1)) = c * (step n * x (n + 1))
    ring

def upperSeq : Space →ₗ[ℂ] (ℕ → ℂ) where
  toFun v
    | 0 => 0
    | n + 1 => step n * v n
  map_add' x y := by
    funext n
    cases n with
    | zero => exact (zero_add (0 : ℂ)).symm
    | succ n => exact mul_add (step n) (x n) (y n)
  map_smul' c x := by
    funext n
    cases n with
    | zero => exact (mul_zero c).symm
    | succ n =>
      change step n * (c * x n) = c * (step n * x n)
      ring

def domain : Submodule ℂ Space where
  carrier := {v | Memℓp (lowerSeq v) 2}
  zero_mem' := by
    change Memℓp (lowerSeq 0) 2
    rw [map_zero]
    exact zero_memℓp
  add_mem' := by
    intro x y hx hy
    change Memℓp (lowerSeq (x + y)) 2
    rw [map_add]
    exact Memℓp.add hx hy
  smul_mem' := by
    intro c x hx
    change Memℓp (lowerSeq (c • x)) 2
    rw [map_smul]
    exact Memℓp.const_smul hx c

theorem mem_domain_iff (v : Space) :
    v ∈ domain ↔ Summable (fun n : ℕ => (n : ℝ) * ‖v n‖ ^ 2) := by
  change Memℓp (lowerSeq v) 2 ↔ _
  rw [mem_two_iff, ← summable_nat_add_iff 1 (f := fun n : ℕ => (n : ℝ) * ‖v n‖ ^ 2)]
  have he (n : ℕ) : lowerSeq v n = step n * v (n + 1) := rfl
  simp only [he, norm_mul, mul_pow, norm_step_sq, Nat.cast_add, Nat.cast_one]

theorem single_mem_domain (i : ℕ) (z : ℂ) : lp.single 2 i z ∈ domain := by
  rw [mem_domain_iff]
  refine (hasSum_sum_of_ne_finset_zero (s := {i}) ?_).summable
  intro n hn
  have h : n ≠ i := by simpa using hn
  simp [h]

/-- Finite cutoffs from the domain converge to every state in ℓ². -/
theorem domain_dense : Dense (domain : Set Space) := by
  intro v
  exact mem_closure_of_tendsto (lp.hasSum_single (by norm_num) v)
    (Filter.Eventually.of_forall fun s => domain.sum_mem fun i _ => single_mem_domain _ _)

theorem upper_mem_iff (v : Space) : Memℓp (upperSeq v) 2 ↔ v ∈ domain := by
  rw [mem_two_iff, mem_domain_iff, ← summable_nat_add_iff 1
    (f := fun n : ℕ => ‖upperSeq v n‖ ^ 2)]
  have he (n : ℕ) : upperSeq v (n + 1) = step n * v n := rfl
  simp only [he, norm_mul, mul_pow, norm_step_sq, add_mul, one_mul]
  constructor
  · intro h
    simpa only [add_sub_cancel_right] using h.sub (norm_sq_hasSum v).summable
  · intro h
    exact h.add (norm_sq_hasSum v).summable

def annihilation : domain →ₗ[ℂ] Space where
  toFun v := ⟨lowerSeq v.val, v.property⟩
  map_add' x y := lp.ext (lowerSeq.map_add x.val y.val)
  map_smul' c x := lp.ext (lowerSeq.map_smul c x.val)

def creation : domain →ₗ[ℂ] Space where
  toFun v := ⟨upperSeq v.val, (upper_mem_iff _).mpr v.property⟩
  map_add' x y := lp.ext (upperSeq.map_add x.val y.val)
  map_smul' c x := lp.ext (upperSeq.map_smul c x.val)

theorem annihilation_apply (v : domain) (n : ℕ) :
    annihilation v n = step n * v.val (n + 1) := rfl

@[simp] theorem creation_zero (v : domain) : creation v 0 = 0 := rfl

theorem creation_succ (v : domain) (n : ℕ) : creation v (n + 1) = step n * v.val n := rfl

theorem annihilation_norm_hasSum (v : domain) :
    HasSum (fun n : ℕ => (n : ℝ) * ‖v.val n‖ ^ 2) (‖annihilation v‖ ^ 2) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_add,
    Nat.cast_one, annihilation_apply, norm_mul, mul_pow, norm_step_sq] using
    norm_sq_hasSum (annihilation v)

theorem creation_norm_sq (v : domain) :
    ‖creation v‖ ^ 2 = ‖annihilation v‖ ^ 2 + ‖v.val‖ ^ 2 := by
  apply (norm_sq_hasSum (creation v)).unique
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, creation_zero, norm_zero, zero_pow (by decide : 2 ≠ 0),
    sub_zero, creation_succ, norm_mul, mul_pow, norm_step_sq, add_mul, one_mul]
  exact (annihilation_norm_hasSum v).add (norm_sq_hasSum v.val)

/-- The adjoint pairing on the common domain follows by shifting the convergent sum. -/
theorem adjoint_pairing (u v : domain) :
    ⟪annihilation u, v.val⟫_ℂ = ⟪u.val, creation v⟫_ℂ := by
  symm
  apply (lp.hasSum_inner (𝕜 := ℂ) u.val (creation v)).unique
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, creation_zero, inner_zero_right, sub_zero]
  refine (lp.hasSum_inner (𝕜 := ℂ) (annihilation u) v.val).congr_fun ?_
  intro n
  rw [creation_succ, annihilation_apply, RCLike.inner_apply, RCLike.inner_apply, map_mul,
    conj_step]
  ring

/-- The commutation relation on vectors for which both products are defined. -/
theorem commutator (v : domain) (hc : creation v ∈ domain) (ha : annihilation v ∈ domain) :
    annihilation ⟨creation v, hc⟩ - creation ⟨annihilation v, ha⟩ = v.val := by
  apply lp.ext
  funext n
  rw [FunLike.coe_sub, Pi.sub_apply, annihilation_apply]
  change step n * creation v (n + 1) - _ = _
  rw [creation_succ, ← mul_assoc, step_sq]
  cases n with
  | zero => simp
  | succ n =>
    rw [creation_succ]
    change _ - step n * annihilation v n = _
    rw [annihilation_apply, ← mul_assoc (step n), step_sq, Nat.cast_succ]
    ring

theorem state_mem_domain (α : ℂ) : state α ∈ domain :=
  (mem_domain_iff _).mpr (number_mean α).summable

def vector (α : ℂ) : domain := ⟨state α, state_mem_domain α⟩

theorem amplitude_step (α : ℂ) (n : ℕ) :
    step n * amplitude α (n + 1) = α * amplitude α n := by
  have hn := step_ne_zero n
  have hfac : (Real.sqrt ((n + 1).factorial : ℝ) : ℂ) =
      step n * (Real.sqrt n.factorial : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.sqrt_mul (by positivity),
      Complex.ofReal_mul, step]
  rw [amplitude, amplitude, hfac, pow_succ]
  field_simp

/-- The normalized coherent state is a right eigenvector of annihilation. -/
theorem annihilation_eigenstate (α : ℂ) : annihilation (vector α) = α • state α := by
  apply lp.ext
  funext n
  exact amplitude_step α n

theorem eigenvector_multiple (v : domain) (α : ℂ) (h : annihilation v = α • v.val) :
    ∃ c : ℂ, v.val = c • state α := by
  have h₀ : amplitude α 0 ≠ 0 := by
    simp [amplitude]
  let c := v.val 0 / amplitude α 0
  refine ⟨c, ?_⟩
  apply lp.ext
  funext n
  change v.val n = c * amplitude α n
  induction n with
  | zero => exact (div_mul_cancel₀ _ h₀).symm
  | succ n ih =>
    apply mul_left_cancel₀ (step_ne_zero n)
    rw [← annihilation_apply, h, smul_apply, smul_eq_mul, ih, mul_left_comm (step n),
      amplitude_step]
    ring

/-- Normalized eigenstates with a common label differ at most by a phase. -/
theorem normalized_eigenstate_iff (v : domain) (α : ℂ) (hv : ‖v.val‖ = 1) :
    annihilation v = α • v.val ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ v.val = c • state α := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := eigenvector_multiple v α h
    rw [hc, norm_smul, norm_state, mul_one] at hv
    exact ⟨c, hv, hc⟩
  · rintro ⟨c, _, hc⟩
    have he : v = c • vector α := Subtype.ext hc
    rw [hc, he, map_smul, annihilation_eigenstate, smul_comm]

/-- No finite operator-norm bound holds on this domain. -/
theorem annihilation_unbounded (C : ℝ) :
    ∃ v : domain, ‖v.val‖ = 1 ∧ C < ‖annihilation v‖ := by
  let a := |C| + 1
  refine ⟨vector (a : ℂ), norm_state _, ?_⟩
  rw [annihilation_eigenstate, norm_smul, norm_state, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact (le_abs_self C).trans_lt ((lt_add_one _).trans_le (le_abs_self a))

theorem creation_state_mem_domain (α : ℂ) : creation (vector α) ∈ domain := by
  rw [mem_domain_iff, ← summable_nat_add_iff 1]
  have h := ((poisson_second α).add ((poisson_mean α).mul_left 2)).add (poisson_hasSum α)
  refine h.summable.congr ?_
  intro n
  rw [creation_succ, norm_mul, mul_pow, norm_step_sq, Nat.cast_add, Nat.cast_one]
  change _ = ((n : ℝ) + 1) * (((n : ℝ) + 1) * ‖state α n‖ ^ 2)
  rw [poisson_weight]
  ring

theorem annihilation_state_mem_domain (α : ℂ) : annihilation (vector α) ∈ domain := by
  rw [annihilation_eigenstate]
  exact domain.smul_mem α (state_mem_domain α)

theorem commutator_state (α : ℂ) :
    annihilation ⟨creation (vector α), creation_state_mem_domain α⟩ -
      creation ⟨annihilation (vector α), annihilation_state_mem_domain α⟩ = state α :=
  commutator (vector α) _ _

end QM.Coherent
end
