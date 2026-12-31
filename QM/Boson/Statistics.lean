module

public import QM.Boson.TensorPower
public import QM.Boson.Ports

/-!
# Ordered outcomes, occupations and port counts

Each ordered k-tuple with occupation n has squared weight D(n)/k! in
the corresponding number state. The fiber has exactly k!/D(n) elements.
Summing the Born weights over a fiber recovers the occupation probability,
and grouping by a single mode recovers its spectral count distribution.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

theorem word_mass {n : Occupation ι} (hn : grade n = k) :
    ∑ p : Fin k → ι with occupancy p = n, ‖factor k n‖ ^ 2 = 1 := by
  have he := coordinates_norm (ket_mem_sector hn)
  rw [norm_ket] at he
  calc
    _ = ‖coordinates ι k (ket n)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : occupancy p = n
      · simp [coordinates_apply, h]
      simp [coordinates_apply, h, Ne.symm h]
    _ = _ := by rw [he, one_pow]

theorem word_count {n : Occupation ι} (hn : grade n = k) :
    (Finset.univ.filter fun p : Fin k → ι => occupancy p = n).card =
      Nat.multinomial Finset.univ n := by
  have he := word_mass hn
  rw [Finset.sum_const, nsmul_eq_mul, factor_norm_sq, ← mul_div_assoc,
    div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'), one_mul] at he
  apply Nat.eq_of_mul_eq_mul_right (multiplicity_pos n)
  rw [mul_comm (Nat.multinomial _ _), multiplicity, Nat.multinomial_spec,
    show ∑ i, n i = k from hn]
  exact_mod_cast he

/-- The probability of detecting the multiset n, independent of ordering. -/
theorem ordered_grouped {x : Space ι} (hx : x ∈ sector ι k) (n : Occupation ι) :
    ∑ p : Fin k → ι with occupancy p = n, ‖coordinates ι k x p‖ ^ 2 = ‖x n‖ ^ 2 := by
  by_cases hn : grade n = k
  · calc
      _ = (∑ p : Fin k → ι with occupancy p = n, ‖factor k n‖ ^ 2) * ‖x n‖ ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [coordinates_apply, (Finset.mem_filter.mp hp).2, norm_mul, mul_pow]
      _ = _ := by rw [word_mass hn, one_mul]
  rw [hx n hn, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  refine Finset.sum_eq_zero fun p hp => ?_
  exact (hn ((congrArg grade (Finset.mem_filter.mp hp).2).symm.trans (grade_occupancy p))).elim

omit [DecidableEq ι] in
theorem modeEvent_mem_sector {x : Space ι} (hx : x ∈ sector ι k) (i : ι) (l : ℕ) :
    modeEvent i l x ∈ sector ι k := by
  intro n hn
  rw [modeEvent_apply, hx n hn, ite_self]

theorem ordered_port {x : Space ι} (hx : x ∈ sector ι k) (i : ι) (l : ℕ) :
    ∑ p : Fin k → ι with occupancy p i = l, ‖coordinates ι k x p‖ ^ 2 =
      Projective.weight (modeEvent i l) x := by
  rw [Projective.weight, ← coordinates_norm (modeEvent_mem_sector hx i l),
    EuclideanSpace.norm_sq_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : occupancy p i = l <;> simp [coordinates_apply, modeEvent_apply, h]

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {A : Matrix κ ι ℂ}

/-- The tensor product gives the same amplitude as the normalized permanent. -/
theorem tensorPower_amplitude (hA : Aᴴ * A = 1) (r : Fin k → κ) (c : Fin k → ι) :
    ⟪coordinates κ k (ket (occupancy r)),
      tensorPower A k (coordinates ι k (ket (occupancy c)))⟫_ℂ =
      (A.submatrix r c).permanent / (normalizer (occupancy r) * normalizer (occupancy c)) := by
  rw [← coordinates_gamma_ket hA (grade_occupancy c),
    coordinates_inner (ket_mem_sector (grade_occupancy r))
      (gamma_mem_sector hA (ket_mem_sector (grade_occupancy c))),
    inner_ket_left, permanent_amplitude]

/-- Sum all the ordered outcomes of the tensor power with the given output counts. -/
theorem tensorPower_grouped (hA : Aᴴ * A = 1) (r : Fin k → κ) (c : Fin k → ι) :
    ∑ p : Fin k → κ with occupancy p = occupancy r,
      ‖tensorPower A k (coordinates ι k (ket (occupancy c))) p‖ ^ 2 =
        ‖(A.submatrix r c).permanent‖ ^ 2 /
        ((multiplicity (occupancy r) : ℝ) * multiplicity (occupancy c)) := by
  rw [← coordinates_gamma_ket hA (grade_occupancy c),
    ordered_grouped (gamma_mem_sector hA (ket_mem_sector (grade_occupancy c))),
    permanent_probability]

end QM.Boson
end
