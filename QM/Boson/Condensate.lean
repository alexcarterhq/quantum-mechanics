module

public import QM.Boson.Propagation
public import QM.Boson.Counting
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Condensates and coherent sectors

The k-particle sector of a coherent state is a scalar multiple of
the k-fold creation product for its one-particle amplitude. This
identity also covers a zero label and an empty set of modes.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def powerState (u : ι → ℂ) (k : ℕ) : core ι := prepare (List.replicate k u)

@[simp] theorem powerState_zero (u : ι → ℂ) : powerState u 0 = e 0 := rfl

theorem powerState_succ (u : ι → ℂ) (k : ℕ) :
    powerState u (k + 1) = creator u (powerState u k) := by
  rw [powerState, List.replicate_succ, prepare, powerState]

theorem evolve_power {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (h : Hbar)
    (t : ℝ) (u : ι → ℂ) (k : ℕ) :
    Spectral.evolve (dGamma A) (dGamma_selfAdjoint hA) h t (powerState u k : Space ι) =
      (powerState (orbitalEvolution h A t u) k : Space ι) := by
  rw [powerState, evolve_prepare hA, List.map_replicate, powerState]

theorem creator_coeff (u : ι → ℂ) (x : core ι) (n : Occupation ι) :
    (creator u x : Space ι) n = ∑ i, u i * (root (n i) * x.val (down i n)) := by
  simp only [creator_apply, Submodule.coe_sum, Submodule.coe_smul, FunLike.coe_sum,
    Finset.sum_apply, _root_.smul_apply, smul_eq_mul, ← creation_core, creation_apply]

theorem coherent_down (α : ι → ℂ) (n : Occupation ι) (i : ι) :
    α i * (root (n i) * coherent α (down i n)) = (n i : ℂ) * coherent α n := by
  by_cases hi : n i = 0
  · simp [hi]
  have he := coherent_step α i (down i n)
  rw [down_self, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi), up_down hi] at he
  rw [mul_left_comm, ← he, ← mul_assoc, root_sq]

/-- The coefficient recurrence avoids division by any orbital component. -/
theorem power_weight (α : ι → ℂ) (k : ℕ) (n : Occupation ι) :
    coherent α 0 * (powerState α k : Space ι) n =
      if grade n = k then (k.factorial : ℂ) * coherent α n else 0 := by
  induction k generalizing n with
  | zero =>
    by_cases hg : grade n = 0
    · have hn : n = 0 := funext fun i => Nat.eq_zero_of_le_zero ((le_grade n i).trans hg.le)
      subst n
      simp [grade]
    have hn : (0 : Occupation ι) ≠ n := by
      intro he
      exact hg (by simp [← he, grade])
    simp [hn, hg]
  | succ k ih =>
    rw [powerState_succ, creator_coeff, Finset.mul_sum]
    by_cases hg : grade n = k + 1
    · rw [ite_eq_left hg]
      have he (i : ι) : coherent α 0 * (α i * (root (n i) *
          (powerState α k : Space ι) (down i n))) =
          (n i : ℂ) * (k.factorial * coherent α n) := by
        by_cases hi : n i = 0
        · simp [hi]
        have hd : grade (down i n) = k := Nat.succ.inj ((grade_down hi).trans hg)
        calc
          _ = α i * (root (n i) * (coherent α 0 *
              (powerState α k : Space ι) (down i n))) := by ring
          _ = (k.factorial : ℂ) * (α i * (root (n i) * coherent α (down i n))) := by
            rw [ih, ite_eq_left hd]
            ring
          _ = _ := by rw [coherent_down]; ring
      simp only [he, ← Finset.sum_mul, ← Nat.cast_sum]
      rw [show ∑ i, n i = k + 1 from hg, Nat.factorial_succ, Nat.cast_mul, mul_assoc]
    rw [ite_eq_right hg]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : n i = 0
    · simp [hi]
    have hd : grade (down i n) ≠ k := fun he => hg (by rw [← grade_down hi, he])
    rw [mul_left_comm, mul_left_comm (coherent α 0), ih, ite_eq_right hd, mul_zero, mul_zero]

theorem coherent_sector (α : ι → ℂ) (k : ℕ) :
    numberEvent ι {(k : ℝ)} (coherent α) =
      (coherent α 0 / (k.factorial : ℂ)) • (powerState α k : Space ι) := by
  apply lp.ext
  funext n
  simp only [numberEvent_apply (measurableSet_singleton _), Set.mem_singleton_iff,
    Nat.cast_inj, _root_.smul_apply, smul_eq_mul, div_mul_eq_mul_div, power_weight]
  by_cases hg : grade n = k
  · rw [ite_eq_left hg, ite_eq_left hg, mul_div_cancel_left₀ _
      (Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne')]
  rw [ite_eq_right hg, ite_eq_right hg, zero_div]

theorem coherent_vacuum (α : ι → ℂ) :
    coherent α 0 = (Real.exp (-totalIntensity α / 2) : ℂ) := by
  simp [coherent_apply, Coherent.amplitude, totalIntensity, ← Complex.exp_sum,
    ← Finset.sum_div, Finset.sum_neg_distrib]

theorem coherent_vacuum_ne_zero (α : ι → ℂ) : coherent α 0 ≠ 0 := by
  rw [coherent_vacuum]
  exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

theorem coherent_vacuum_sq (α : ι → ℂ) :
    ‖coherent α 0‖ ^ 2 = Real.exp (-totalIntensity α) := by
  rw [coherent_vacuum, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq,
    ← Real.exp_add, add_halves]

/-- The k-particle condensate has squared norm k! for a normalized orbital. -/
theorem norm_power_sq (u : ι → ℂ) (k : ℕ) :
    ‖(powerState u k : Space ι)‖ ^ 2 = k.factorial * totalIntensity u ^ k := by
  have he := coherent_total_poisson u k
  rw [Projective.weight, coherent_sector, norm_smul, mul_pow, norm_div, div_pow,
    coherent_vacuum_sq, Complex.norm_natCast] at he
  have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have hv : Real.exp (-totalIntensity u) ≠ 0 := (Real.exp_pos _).ne'
  field_simp at he
  exact he

end QM.Boson
end
