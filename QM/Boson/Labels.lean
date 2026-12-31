module

public import QM.Boson.Propagation

/-!
# Ordered labels and normalized occupation states

A list of labels specifies a product of mode creation operators. Its
order is immaterial. Its norm is the square root of the product of
occupation factorials, including all multiplicities.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem creator_commute (u v : ι → ℂ) (x : core ι) :
    creator u (creator v x) = creator v (creator u x) := by
  rw [creator_apply, creator_apply u, map_sum]
  simp only [map_smul, cre_creator]

theorem prepare_perm {l m : List (ι → ℂ)} (h : l.Perm m) :
    prepare l = prepare m := by
  induction h with
  | nil => rfl
  | cons u _ ih => rw [prepare, prepare, ih]
  | swap u v l => exact creator_commute v u (prepare l)
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- Per-mode multiplicities of an ordered list of labels. -/
def counts (l : List ι) : Occupation ι := fun i => l.count i

omit [Fintype ι] in
@[simp] theorem counts_nil : counts ([] : List ι) = 0 := rfl

omit [Fintype ι] in
@[simp] theorem counts_cons (i : ι) (l : List ι) : counts (i :: l) = up i (counts l) := by
  funext j
  by_cases he : i = j
  · subst j
    simp [counts]
  simp [counts, up_other he, he]

omit [Fintype ι] in
theorem counts_eq_iff (l m : List ι) : counts l = counts m ↔ l.Perm m := by
  rw [List.perm_iff_count, funext_iff]
  rfl

theorem grade_counts (l : List ι) : grade (counts l) = l.length := by
  induction l with
  | nil => simp [grade]
  | cons i l ih => rw [counts_cons, grade_up, ih, List.length_cons]

theorem exists_labels (n : Occupation ι) : ∃ l : List ι, counts l = n := by
  induction n using occupation_induction with
  | hz => exact ⟨[], rfl⟩
  | hu i m ih =>
    obtain ⟨l, rfl⟩ := ih
    exact ⟨i :: l, counts_cons i l⟩

/-- One ordering of an occupation. All observable formulas are independent
of this choice by `counts_eq_iff` and `prepare_perm`. -/
def labels (n : Occupation ι) : List ι := (exists_labels n).choose

@[simp] theorem counts_labels (n : Occupation ι) : counts (labels n) = n :=
  (exists_labels n).choose_spec

@[simp] theorem labels_length (n : Occupation ι) : (labels n).length = grade n := by
  rw [← grade_counts, counts_labels]

/-- Product of the factorials of the occupancies. -/
def multiplicity (n : Occupation ι) : ℕ := ∏ i, (n i).factorial

omit [DecidableEq ι] in
theorem multiplicity_pos (n : Occupation ι) : 0 < multiplicity n :=
  Finset.prod_pos fun _ _ => Nat.factorial_pos _

omit [DecidableEq ι] in
@[simp] theorem multiplicity_zero : multiplicity (0 : Occupation ι) = 1 := by
  simp [multiplicity]

theorem multiplicity_up (i : ι) (n : Occupation ι) :
    multiplicity (up i n) = (n i + 1) * multiplicity n := by
  rw [multiplicity, multiplicity,
    ← Finset.mul_prod_erase Finset.univ (fun j => (up i n j).factorial) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => (n j).factorial) (Finset.mem_univ i),
    up_self, Nat.factorial_succ, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by rw [up_other (Ne.symm (Finset.mem_erase.mp hj).1)]

def normalizer (n : Occupation ι) : ℂ := root (multiplicity n)

omit [DecidableEq ι] in
@[simp] theorem normalizer_zero : normalizer (0 : Occupation ι) = 1 := by simp [normalizer]

omit [DecidableEq ι] in
@[simp] theorem conj_normalizer (n : Occupation ι) : conj (normalizer n) = normalizer n :=
  conj_root _

omit [DecidableEq ι] in
theorem normalizer_square (n : Occupation ι) : normalizer n * normalizer n = multiplicity n :=
  root_sq _

omit [DecidableEq ι] in
theorem normalizer_ne_zero (n : Occupation ι) : normalizer n ≠ 0 := by
  intro h
  exact (Nat.cast_ne_zero.mpr (multiplicity_pos n).ne' : (multiplicity n : ℂ) ≠ 0)
    (by rw [← normalizer_square, h, zero_mul])

theorem normalizer_up (i : ι) (n : Occupation ι) :
    normalizer (up i n) = normalizer n * root (n i + 1) := by
  rw [normalizer, multiplicity_up, mul_comm, normalizer, root, root, root, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul]

/-- A unit orbital at one label. -/
def port (i : ι) : ι → ℂ := Pi.single i 1

theorem prepare_ports (l : List ι) :
    prepare (l.map port) = normalizer (counts l) • e (counts l) := by
  induction l with
  | nil => simp [prepare]
  | cons i l ih =>
    rw [List.map_cons, prepare, counts_cons, ih, port, creator_single, map_smul, cre_e,
      smul_smul, normalizer_up]

theorem prepare_ports_norm_sq (l : List ι) :
    ‖(prepare (l.map port) : Space ι)‖ ^ 2 = (multiplicity (counts l) : ℝ) := by
  rw [prepare_ports, Submodule.coe_smul, coe_e, norm_smul, norm_ket, mul_one, normalizer,
    root_norm_sq]

end QM.Boson
end
