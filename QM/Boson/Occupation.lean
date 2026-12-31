module

public import QM.Boson.Cutoff
public import QM.Coherent.Ladder

/-! # Occupation shifts and Bose enhancement factors -/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

variable {ι : Type*} [DecidableEq ι]

/-- Add one particle to mode i. -/
def up (i : ι) (n : Occupation ι) : Occupation ι := n + Pi.single i 1

/-- Remove a particle if present. The zero-occupation matrix element
is multiplied by √0, which makes the boundary action vanish. -/
def down (i : ι) (n : Occupation ι) : Occupation ι := n - Pi.single i 1

@[simp] theorem up_self (i : ι) (n : Occupation ι) : up i n i = n i + 1 := by
  simp [up]

@[simp] theorem down_self (i : ι) (n : Occupation ι) : down i n i = n i - 1 := by
  simp [down]

theorem up_other {i j : ι} (h : i ≠ j) (n : Occupation ι) : up i n j = n j := by
  simp [up, Ne.symm h]

theorem down_other {i j : ι} (h : i ≠ j) (n : Occupation ι) : down i n j = n j := by
  simp [down, Ne.symm h]

@[simp] theorem down_up (i : ι) (n : Occupation ι) : down i (up i n) = n := by
  funext j
  by_cases h : i = j
  · subst j
    simp
  rw [down_other h, up_other h]

theorem up_down {i : ι} {n : Occupation ι} (h : n i ≠ 0) : up i (down i n) = n := by
  funext j
  by_cases hij : i = j
  · subst j
    rw [up_self, down_self]
    omega
  rw [up_other hij, down_other hij]

theorem up_injective (i : ι) : Function.Injective (up i) :=
  Function.LeftInverse.injective (down_up i)

theorem up_mem_range (i : ι) (n : Occupation ι) :
    n ∈ Set.range (up i) ↔ n i ≠ 0 := by
  constructor
  · rintro ⟨m, rfl⟩
    simp
  intro h
  exact ⟨down i n, up_down h⟩

theorem up_up (i j : ι) (n : Occupation ι) :
    up i (up j n) = up j (up i n) := add_right_comm _ _ _

theorem down_down (i j : ι) (n : Occupation ι) :
    down i (down j n) = down j (down i n) := by
  funext k
  simp only [down, Pi.sub_apply, Nat.sub_sub, add_comm]

theorem down_up_other {i j : ι} (h : i ≠ j) (n : Occupation ι) :
    down i (up j n) = up j (down i n) := by
  funext k
  by_cases hik : i = k
  · subst k
    rw [down_self, up_other (Ne.symm h), up_other (Ne.symm h), down_self]
  rw [down_other hik]
  by_cases hjk : j = k
  · subst k
    rw [up_self, up_self, down_other h]
  rw [up_other hjk, up_other hjk, down_other hik]

variable [Fintype ι]

@[simp] theorem grade_up (i : ι) (n : Occupation ι) : grade (up i n) = grade n + 1 := by
  simp [up, grade, Finset.sum_add_distrib, Pi.single_apply]

theorem grade_down {i : ι} {n : Occupation ι} (h : n i ≠ 0) :
    grade (down i n) + 1 = grade n := by
  rw [← grade_up i, up_down h]

/-- Build the whole number basis from the vacuum by successive insertions. -/
theorem occupation_induction {p : Occupation ι → Prop} (n : Occupation ι) (hz : p 0)
    (hu : ∀ i m, p m → p (up i m)) : p n := by
  suffices h : ∀ N m, grade m ≤ N → p m from h (grade n) n le_rfl
  intro N
  induction N with
  | zero =>
    intro m hm
    have he : m = 0 := funext fun i => Nat.eq_zero_of_le_zero ((le_grade m i).trans hm)
    exact he ▸ hz
  | succ N ih =>
    intro m hm
    by_cases h : ∀ i, m i = 0
    · have he : m = 0 := funext h
      exact he ▸ hz
    push Not at h
    obtain ⟨i, hi⟩ := h
    have h' := grade_down hi
    exact up_down hi ▸ hu i (down i m) (ih _ (by omega))

/-- The real square root as a complex ladder coefficient. -/
def root (k : ℕ) : ℂ := (Real.sqrt k : ℂ)

@[simp] theorem root_zero : root 0 = 0 := by simp [root]

@[simp] theorem root_one : root 1 = 1 := by simp [root]

@[simp] theorem conj_root (k : ℕ) : conj (root k) = root k := Complex.conj_ofReal _

theorem root_succ (k : ℕ) : root (k + 1) = Coherent.step k := by
  rw [root, Coherent.step, Nat.cast_succ]

theorem root_sq (k : ℕ) : root k * root k = (k : ℂ) := by
  rw [root, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

theorem root_norm_sq (k : ℕ) : ‖root k‖ ^ 2 = (k : ℝ) := by
  rw [root, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _)]

end QM.Boson
end
