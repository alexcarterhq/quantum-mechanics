module

public import QM.Coulomb.SturmPolynomials
public import QM.Coulomb.MomentDensity
public import PhyslibAlpha.QuantumMechanics.Hydrogen.BoundStatesAdjoint

/-!
# Completeness of Coulomb Sturmians in ordinary L²

The family here uses different Coulomb coupling constants at different
principal indices. All members have the same inverse length. Orthogonality
to the entire family forces all exponentially damped moments to vanish.
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open MeasureTheory QuantumMechanics SpaceDHilbertSpace PhyslibAlpha.Hydrogen
open scoped InnerProductSpace

variable {d : ℕ}

/-- Real test functions which annihilate the given complex L² vector.
The integrability condition makes the pairing additive without exceptions. -/
def annihilator (u : SpaceDHilbertSpace d) : Submodule ℝ (Space d → ℝ) where
  carrier := {f | Integrable (fun x => (f x : ℂ) * u x) ∧
    (∫ x, (f x : ℂ) * u x) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨hf, hzf⟩ ⟨hg, hzg⟩
    refine ⟨?_, ?_⟩
    · simp only [Pi.add_apply, Complex.ofReal_add, add_mul]
      exact hf.add hg
    · simp only [Pi.add_apply, Complex.ofReal_add, add_mul, integral_add hf hg,
        hzf, hzg, zero_add]
  smul_mem' := by
    rintro a f ⟨hf, hzf⟩
    refine ⟨?_, ?_⟩
    · simpa only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc] using
        hf.const_mul (a : ℂ)
    · simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc,
        integral_const_mul, hzf, mul_zero]

theorem boundStateMap_mem_annihilator (H : HydrogenAtom d) (hd : 2 ≤ d) (hk : 0 < H.k)
    (n : ℕ) (P : (l : Fin (n + 1)) → harmonicSubmodule d l)
    (u : SpaceDHilbertSpace d) (h : ⟪boundStateMapHS H hd hk n P, u⟫_ℂ = 0) :
    boundStateMap H n P ∈ annihilator u := by
  let v := boundStateMapHS H hd hk n P
  have hv : (v : Space d → ℂ) =ᵐ[volume] fun x => (boundStateMap H n P x : ℂ) :=
    coeFn_mk (memHS_boundStateMap H hd hk n P)
  have he : (fun x => ⟪v x, u x⟫_ℂ) =ᵐ[volume] fun x => (boundStateMap H n P x : ℂ) * u x := by
    filter_upwards [hv] with x hx
    rw [hx, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  exact ⟨(L2.integrable_inner (𝕜 := ℂ) v u).congr he,
    (integral_congr_ae he.symm).trans ((L2.inner_def (𝕜 := ℂ) v u).symm.trans h)⟩

/-- Any choice of attractive Coulomb atoms with a common inverse length
on the selected levels yields a total family. -/
theorem sturmian_total (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ)
    (A : ℕ → HydrogenAtom d) (ha : ∀ n, 0 < (A n).k)
    (hscale : ∀ n, boundKappa (A n) n = κ) (u : SpaceDHilbertSpace d)
    (h : ∀ n P, ⟪boundStateMapHS (A n) hd (ha n) n P, u⟫_ℂ = 0) :
    u = 0 := by
  have htest (n l : ℕ) (P : MvPolynomial (Fin d) ℝ) (hp : P ∈ harmonicSubmodule d l) :
      (fun x => radialFactor κ n (2 * l + d - 2) ‖x‖ * toFun P x) ∈ annihilator u := by
    let i : Fin (n + l + 1) := ⟨l, by omega⟩
    let R : harmonicSubmodule d i := ⟨P, hp⟩
    have hm := boundStateMap_mem_annihilator (A (n + l)) hd (ha _) (n + l)
      (Pi.single i R) u (h _ _)
    rw [boundStateMap_single] at hm
    change boundState (A (n + l)) (n + l - l) l (toFun P) ∈ annihilator u at hm
    rw [Nat.add_sub_cancel] at hm
    unfold boundState at hm
    rw [hscale] at hm
    exact hm
  exact momentDensity_dimension hκ u fun p n =>
    (directional_mem (by omega) hκ (annihilator u) htest p n).2

end QM.Coulomb
