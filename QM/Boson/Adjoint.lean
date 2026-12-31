module

public import QM.Boson.Lift
public import QM.Boson.Permanent

/-!
# Adjoint and isometry of the multiplicative lift

The conjugate transpose of a rectangular matrix acts on annihilation
labels. This proves the adjoint pairing on finite preparations and
shows that one-body isometries act isometrically at every particle count.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

open scoped Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem creation_induction {p : core ι → Prop} (x : core ι)
    (hv : p (e 0)) (hc : ∀ (u : ι → ℂ) y, p y → p (creator u y))
    (hz : p 0) (ha : ∀ u v, p u → p v → p (u + v))
    (hs : ∀ (c : ℂ) u, p u → p (c • u)) : p x := by
  apply core_induction x _ hz ha hs
  intro n
  have h (l : List ι) : p (prepare (l.map port)) := by
    induction l with
    | nil => exact hv
    | cons i _ ih => exact hc (port i) _ ih
  have he := hs (normalizer n)⁻¹ _ (h (labels n))
  rw [prepare_ports, counts_labels, inv_smul_smul₀ (normalizer_ne_zero _)] at he
  exact he

omit [DecidableEq ι] [DecidableEq κ] in
theorem orbital_pairing (A : Matrix κ ι ℂ) (v : κ → ℂ) (u : ι → ℂ) :
    (∑ i, conj (v i) * A.mulVec u i) = ∑ j, conj (Aᴴ.mulVec v j) * u j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Complex.star_def,
    map_sum, map_mul, starRingEnd_self_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    rw [← mul_assoc, mul_comm (conj (v i))]

theorem gammaCore_annihilator (A : Matrix κ ι ℂ) (v : κ → ℂ) (x : core ι) :
    annihilator v (gammaCore A x) = gammaCore A (annihilator (Aᴴ.mulVec v) x) := by
  induction x using creation_induction with
  | hv => simp [annihilator_vacuum]
  | hc u x ih =>
    rw [gammaCore_creator, eq_add_of_sub_eq (orbital_ccr v _ _),
      eq_add_of_sub_eq (orbital_ccr (Aᴴ.mulVec v) u x), ih, map_add, map_smul,
      gammaCore_creator, orbital_pairing]
  | hz => simp
  | ha x y hx hy => simp only [map_add, hx, hy]
  | hs c x hx => simp only [map_smul, hx]

theorem gammaCore_vacuum_bra (A : Matrix κ ι ℂ) (x : core ι) :
    ⟪e 0, gammaCore A x⟫_ℂ = ⟪e 0, x⟫_ℂ := by
  induction x using creation_induction with
  | hv => simp
  | hc u x _ =>
    rw [gammaCore_creator, ← (orbital_pair _).symm, ← (orbital_pair u).symm,
      annihilator_vacuum, annihilator_vacuum, inner_zero_left, inner_zero_left]
  | hz => simp
  | ha x y hx hy => rw [map_add, inner_add_right, inner_add_right, hx, hy]
  | hs c x hx =>
    rw [map_smul]
    exact (inner_smul_right (e 0) (gammaCore A x) c).trans
      ((congrArg (c * ·) hx).trans (inner_smul_right (e 0) x c).symm)

theorem gammaCore_adjoint (A : Matrix κ ι ℂ) (x : core ι) (y : core κ) :
    ⟪gammaCore A x, y⟫_ℂ = ⟪x, gammaCore Aᴴ y⟫_ℂ := by
  induction x using creation_induction generalizing y with
  | hv => rw [gammaCore_vacuum, gammaCore_vacuum_bra]
  | hc u x ih =>
    rw [gammaCore_creator, orbital_pair _, orbital_pair _, gammaCore_annihilator,
      Matrix.conjTranspose_conjTranspose, ih]
  | hz => simp
  | ha x w hx hw => rw [map_add, inner_add_left, inner_add_left, hx, hw]
  | hs c x hx =>
    rw [map_smul]
    exact (inner_smul_left (gammaCore A x) y c).trans
      ((congrArg (conj c * ·) (hx y)).trans (inner_smul_left x (gammaCore Aᴴ y) c).symm)

theorem gammaCore_inner {A : Matrix κ ι ℂ} (h : Aᴴ * A = 1) (x y : core ι) :
    ⟪gammaCore A x, gammaCore A y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [gammaCore_adjoint, ← gammaCore_mul, h, gammaCore_one]

theorem gammaCore_norm {A : Matrix κ ι ℂ} (h : Aᴴ * A = 1) (x : core ι) :
    ‖(gammaCore A x : Space κ)‖ = ‖(x : Space ι)‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  exact congrArg (fun c : ℂ => Real.sqrt c.re) (gammaCore_inner h x x)

end QM.Boson
end
