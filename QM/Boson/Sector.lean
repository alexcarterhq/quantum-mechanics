module

public import QM.Boson.Symmetric
public import QM.Boson.Selection
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.FinRange

/-!
# Fixed particle count and ordered coordinates

The k-particle subspace is the range of the number projector. The
ordered coordinates of the occupation vector x at a tuple p are
√(∏ nᵢ! / k!) x(n) where n counts the labels in p.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

open Equiv

variable {ι : Type*} {k : ℕ}

def symmetricSector (ι : Type*) (k : ℕ) : Submodule ℂ (Ordered ι k) where
  carrier := {ψ | Identical.Bosonic ψ.ofLp}
  zero_mem' := by intro p σ; rfl
  add_mem' := by
    intro ψ φ hψ hφ p σ
    exact congrArg₂ (· + ·) (hψ p σ) (hφ p σ)
  smul_mem' := by
    intro c ψ hψ p σ
    exact congrArg (c * ·) (hψ p σ)

theorem mem_symmetricSector (ψ : Ordered ι k) :
    ψ ∈ symmetricSector ι k ↔ Identical.Bosonic ψ.ofLp := Iff.rfl

variable [Fintype ι]

def sector (ι : Type*) [Fintype ι] (k : ℕ) : Submodule ℂ (Space ι) where
  carrier := {x | ∀ n, grade n ≠ k → x n = 0}
  zero_mem' := by intro n _; rfl
  add_mem' := by
    intro x y hx hy n hn
    change x n + y n = 0
    rw [hx n hn, hy n hn, zero_add]
  smul_mem' := by
    intro c x hx n hn
    change c * x n = 0
    rw [hx n hn, mul_zero]

theorem mem_sector (x : Space ι) : x ∈ sector ι k ↔ ∀ n, grade n ≠ k → x n = 0 := Iff.rfl

theorem ket_mem_sector {n : Occupation ι} (hn : grade n = k) : ket n ∈ sector ι k := by
  intro m hm
  exact (ket_apply n m).trans (ite_eq_right (by rintro rfl; exact hm hn))

theorem sector_projection (x : Space ι) :
    x ∈ sector ι k ↔ numberEvent ι {(k : ℝ)} x = x := by
  constructor
  · intro hx
    apply lp.ext
    funext n
    simp only [numberEvent_apply (measurableSet_singleton _), Set.mem_singleton_iff,
      Nat.cast_inj]
    split
    · rfl
    next h => exact (hx n h).symm
  intro hx n hn
  rw [← hx]
  simp only [numberEvent_apply (measurableSet_singleton _), Set.mem_singleton_iff,
    Nat.cast_inj, ite_eq_right hn]

theorem sector_eq_range (ι : Type*) [Fintype ι] (k : ℕ) :
    sector ι k = (numberEvent ι {(k : ℝ)}).range := by
  ext x
  constructor
  · intro hx
    exact ⟨x, (sector_projection x).mp hx⟩
  rintro ⟨y, rfl⟩ n hn
  change numberEvent ι {(k : ℝ)} y n = 0
  simp only [numberEvent_apply (measurableSet_singleton _), Set.mem_singleton_iff,
    Nat.cast_inj, ite_eq_right hn]

variable [DecidableEq ι]

theorem sector_sum {x : Space ι} (hx : x ∈ sector ι k) :
    x = ∑ n ∈ Finset.univ.piAntidiag k, x n • ket n := by
  refine (sum_kets x).unique (hasSum_sum_of_ne_finset_zero fun n hn => ?_)
  have he : grade n ≠ k := fun hg => hn (Finset.mem_piAntidiag.mpr
    ⟨hg, fun i _ => Finset.mem_univ i⟩)
  rw [hx n he, zero_smul]

theorem sector_le_core : sector ι k ≤ core ι := by
  intro x hx
  rw [sector_sum hx]
  exact (core ι).sum_mem fun n _ => (core ι).smul_mem _ (ket_mem_core n)

omit [Fintype ι] in
theorem occupancy_permutation (p q : Fin k → ι) :
    occupancy p = occupancy q ↔ ∃ σ : Perm (Fin k), p ∘ σ = q := by
  constructor
  · intro he
    have hc (i : ι) : Fintype.card {j // q j = i} = Fintype.card {j // p j = i} := by
      simpa only [Fintype.card_subtype, occupancy, counts, List.count_ofFn] using congrFun he.symm i
    let E := fun i => Fintype.equivOfCardEq (hc i)
    exact ⟨Equiv.ofFiberEquiv E, funext (Equiv.ofFiberEquiv_map E)⟩
  rintro ⟨σ, rfl⟩
  exact (counts_eq_iff _ _).mpr (σ.ofFn_comp_perm p).symm

/-- Multiplicity factor for a single ordered word. -/
def factor (k : ℕ) (n : Occupation ι) : ℂ :=
  Identical.normalizer (Fin k) * normalizer n

omit [DecidableEq ι] in
theorem factor_ne_zero (k : ℕ) (n : Occupation ι) : factor k n ≠ 0 := by
  have hn : Identical.normalizer (Fin k) ≠ 0 := by
    intro h
    have he := Identical.normalizer_norm (ι := Fin k)
    simp [h] at he
  exact mul_ne_zero hn (normalizer_ne_zero n)

omit [DecidableEq ι] in
theorem factor_norm_sq (k : ℕ) (n : Occupation ι) :
    ‖factor k n‖ ^ 2 = (multiplicity n : ℝ) / k.factorial := by
  rw [factor, norm_mul, mul_pow, normalizer, root_norm_sq, Identical.normalizer_factorial,
    Fintype.card_fin, norm_inv, inv_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg _), div_eq_inv_mul]

def coordinates (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    Space ι →ₗ[ℂ] Ordered ι k where
  toFun x := WithLp.toLp 2 fun p => factor k (occupancy p) * x (occupancy p)
  map_add' x y := by
    ext p
    exact mul_add _ _ _
  map_smul' c x := by
    ext p
    exact mul_left_comm _ _ _

theorem coordinates_apply (x : Space ι) (p : Fin k → ι) :
    coordinates ι k x p = factor k (occupancy p) * x (occupancy p) := rfl

theorem coordinates_mem (x : Space ι) : coordinates ι k x ∈ symmetricSector ι k := by
  intro p σ
  rw [coordinates_apply, coordinates_apply, ← (occupancy_permutation _ _).mpr ⟨σ, rfl⟩]

theorem coordinates_packet (u : Fin k → ι → ℂ) :
    coordinates ι k (packet u : Space ι) = wave u := by
  ext p
  exact (wave_packet u p).symm

theorem coordinates_ket_inner {n m : Occupation ι} (hn : grade n = k) (hm : grade m = k) :
    ⟪coordinates ι k (ket n), coordinates ι k (ket m)⟫_ℂ = ⟪ket n, ket m⟫_ℂ := by
  obtain ⟨p, rfl⟩ := exists_occupancy n hn
  obtain ⟨q, rfl⟩ := exists_occupancy m hm
  have he := (packet_first_quantized (port ∘ p) (port ∘ q)).symm
  rw [← coordinates_packet, ← coordinates_packet, packet_ports, packet_ports,
    map_smul, map_smul, inner_smul_left, inner_smul_left, inner_smul_right,
    inner_smul_right, conj_normalizer] at he
  exact mul_left_cancel₀ (normalizer_ne_zero _) (mul_left_cancel₀ (normalizer_ne_zero _) he)

theorem coordinates_inner {x y : Space ι} (hx : x ∈ sector ι k) (hy : y ∈ sector ι k) :
    ⟪coordinates ι k x, coordinates ι k y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [sector_sum hx, sector_sum hy]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun n hn => congrArg (y n * ·)
    (Finset.sum_congr rfl fun m hm => ?_)
  rw [coordinates_ket_inner (m := n) (n := m) (k := k)
    (Finset.mem_piAntidiag.mp hm).1 (Finset.mem_piAntidiag.mp hn).1]

end QM.Boson
end
