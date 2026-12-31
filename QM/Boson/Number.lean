module

public import QM.Boson.Diagonal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Self-adjoint particle counts and the natural domain of a†a -/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

variable {ι : Type*}

/-- Number of particles in a mode. -/
def modeNumber (i : ι) : Operator ι := diagonal (fun n => n i)

theorem modeNumber_selfAdjoint (i : ι) : IsSelfAdjoint (modeNumber i) :=
  diagonal_selfAdjoint _

theorem modeNumber_domain (i : ι) (x : Space ι) :
    x ∈ (modeNumber i).domain ↔ Summable (fun n => (n i : ℝ) ^ 2 * ‖x n‖ ^ 2) :=
  diagonal_domain _ x

theorem modeNumber_apply (i : ι) (x : (modeNumber i).domain) (n : Occupation ι) :
    modeNumber i x n = (n i : ℂ) * x.val n := by
  simpa only [Complex.ofReal_natCast] using! diagonal_apply (fun n => n i) x n

theorem modeNumber_mean (i : ι) (x : (modeNumber i).domain) :
    HasSum (fun n => (n i : ℝ) * ‖x.val n‖ ^ 2) (⟪x.val, modeNumber i x⟫_ℂ).re := by
  simpa only [Complex.ofReal_re] using!
    Complex.hasSum_re (diagonal_mean (fun n => n i) x)

variable [Fintype ι]

theorem modeNumber_ket (i : ι) (n : Occupation ι) :
    modeNumber i ⟨ket n, diagonal_ket_mem _ _⟩ = (n i : ℂ) • ket n := by
  simpa only [Complex.ofReal_natCast] using! diagonal_ket (fun n => n i) n

/-- Total number on all particle sectors. -/
def number (ι : Type*) [Fintype ι] : Operator ι := diagonal (fun n => grade n)

theorem number_selfAdjoint : IsSelfAdjoint (number ι) := diagonal_selfAdjoint _

theorem number_domain (x : Space ι) :
    x ∈ (number ι).domain ↔ Summable (fun n => (grade n : ℝ) ^ 2 * ‖x n‖ ^ 2) :=
  diagonal_domain _ x

theorem number_apply (x : (number ι).domain) (n : Occupation ι) :
    number ι x n = (grade n : ℂ) * x.val n := by
  simpa only [Complex.ofReal_natCast] using! diagonal_apply (fun n => grade n) x n

theorem number_ket (n : Occupation ι) :
    number ι ⟨ket n, diagonal_ket_mem _ _⟩ = (grade n : ℂ) • ket n := by
  simpa only [Complex.ofReal_natCast] using! diagonal_ket (fun n => grade n) n

theorem number_mean (x : (number ι).domain) :
    HasSum (fun n => (grade n : ℝ) * ‖x.val n‖ ^ 2) (⟪x.val, number ι x⟫_ℂ).re := by
  simpa only [Complex.ofReal_re] using!
    Complex.hasSum_re (diagonal_mean (fun n => grade n) x)

theorem number_domain_le_mode (i : ι) : (number ι).domain ≤ (modeNumber i).domain := by
  intro x hx
  rw [modeNumber_domain]
  apply ((number_domain x).mp hx).of_nonneg_of_le (fun n => by positivity)
  intro n
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (le_grade n i)) 2) (sq_nonneg _)

theorem number_sum (x : (number ι).domain) :
    number ι x = ∑ i, modeNumber i (Submodule.inclusion (number_domain_le_mode i) x) := by
  apply lp.ext
  funext n
  rw [number_apply, FunLike.coe_sum, Finset.sum_apply, grade, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ =>
    (modeNumber_apply i (Submodule.inclusion (number_domain_le_mode i) x) n).symm

/-- Only the vacuum ray has sharply zero particle number. -/
theorem number_zero_iff (x : (number ι).domain) :
    number ι x = 0 ↔ x.val = x.val 0 • vacuum ι := by
  constructor
  · intro hx
    apply lp.ext
    funext n
    by_cases h : n = 0
    · subst n
      simp [vacuum]
    have hg : grade n ≠ 0 := fun he => h (funext fun i =>
      Nat.eq_zero_of_le_zero ((le_grade n i).trans he.le))
    have hw := congrArg (fun v : Space ι => v n) hx
    change number ι x n = 0 at hw
    rw [number_apply] at hw
    have hz := (mul_eq_zero.mp hw).resolve_left (Nat.cast_ne_zero.mpr hg)
    simp [vacuum, Ne.symm h, hz]
  intro he
  apply lp.ext
  funext n
  rw [number_apply, he]
  by_cases h : n = 0
  · subst n
    simp
  simp [vacuum, Ne.symm h]

variable [DecidableEq ι]

theorem modeNumber_domain_le (i : ι) : (modeNumber i).domain ≤ (annihilation i).domain := by
  intro x hx
  exact (annihilation_domain_iff i x).mpr (modeNumber_mean i ⟨x, hx⟩).summable

theorem creation_after_annihilation_iff (i : ι) (x : (annihilation i).domain) :
    annihilation i x ∈ (creation i).domain ↔ x.val ∈ (modeNumber i).domain := by
  have hz (n : Occupation ι) (hn : n ∉ Set.range (up i)) :
      (n i : ℝ) ^ 2 * ‖x.val n‖ ^ 2 = 0 := by
    have h : n i = 0 := by simpa only [up_mem_range, ne_eq, not_not] using hn
    simp [h]
  rw [creation_domain_succ, modeNumber_domain, ← (up_injective i).summable_iff hz]
  simp only [Function.comp_def, up_self, Nat.cast_succ, annihilation_apply,
    norm_mul, mul_pow, root_norm_sq]
  simp only [sq, mul_assoc]

theorem modeNumber_eq (i : ι) : modeNumber i = creation i ∘ᵣ annihilation i := by
  apply LinearPMap.ext
  · ext x
    rw [LinearPMap.mem_compRestricted_domain_iff]
    constructor
    · intro hx
      exact ⟨modeNumber_domain_le i hx, (creation_after_annihilation_iff i _).mpr hx⟩
    rintro ⟨ha, hc⟩
    exact (creation_after_annihilation_iff i _).mp hc
  intro x hx hy
  apply lp.ext
  funext n
  rw [modeNumber_apply, LinearPMap.compRestricted_apply, creation_apply]
  change (n i : ℂ) * x n = root (n i) * annihilation i ⟨x, hy.2⟩ (down i n)
  rw [annihilation_apply]
  by_cases h : n i = 0
  · simp [h]
  rw [up_down h, down_self, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h),
    ← mul_assoc, root_sq]

theorem modeNumber_form (i : ι) (x : (modeNumber i).domain) :
    (⟪x.val, modeNumber i x⟫_ℂ).re =
      ‖annihilation i (Submodule.inclusion (modeNumber_domain_le i) x)‖ ^ 2 :=
  (modeNumber_mean i x).unique (annihilation_norm_hasSum i
    (Submodule.inclusion (modeNumber_domain_le i) x))

/-- In any nonempty finite set of modes the point spectrum is exactly the naturals. -/
theorem number_eigenvalue_iff [Nonempty ι] (z : ℂ) :
    (∃ x : (number ι).domain, x.val ≠ 0 ∧ number ι x = z • x.val) ↔
      ∃ k : ℕ, (k : ℂ) = z := by
  rw [number, diagonal_eigenvalue]
  simp only [Complex.ofReal_natCast]
  constructor
  · rintro ⟨n, h⟩
    exact ⟨grade n, h⟩
  rintro ⟨k, rfl⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨Pi.single i k, by simp [grade, Pi.single_apply]⟩

end QM.Boson
end
