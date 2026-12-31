module

public import QM.Zeno
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Quantum Zeno dynamics for the initial ray

The operator limit retains the phase at the mean energy. In the unbounded
case it suffices that the prepared vector is in the domain of H. All other
vectors on which we apply the compressed product may be arbitrary.
-/

@[expose] public section
noncomputable section

namespace QM.Zeno

open Filter
open scoped InnerProductSpace Topology Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem speed {U : ℝ → H →L[ℂ] H} {x : H} (h0 : U 0 = 1) {h : Hbar} {d : ℝ}
    (mt : ∀ s t, h.val * Real.arccos ‖⟪U s x, U t x⟫_ℂ‖ ≤ d * |t - s|) (s : ℝ) :
    Real.arccos ‖amplitude x U s‖ ≤ d / h.val * |s| := by
  have hh := mt 0 s
  rw [h0, one_apply_eq_self, sub_zero, mul_comm h.val] at hh
  rw [amplitude, div_mul_eq_mul_div]
  exact (le_div_iff₀ h.2).mpr hh

section Spectral
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T) (h : Hbar) (x : T.domain)
variable (hx : ‖(x : H)‖ = 1)

include hx in
theorem spectral_failure (t : ℝ) {n : ℕ} (hn : 0 < n) :
    1 - probability (x : H) (Spectral.evolve T sa h) t n ≤
      (Spectral.energySpread T sa x hx / h.val * |t|) ^ 2 / n :=
  failure_bound hx (fun s => (Spectral.norm_evolve T sa h s x).trans hx)
    (speed (h := h) (Spectral.evolve_zero T sa h) (Spectral.mandelstam_tamm T sa h x hx)) t hn

include hx in
theorem spectral_limit (t : ℝ) :
    Tendsto (probability (x : H) (Spectral.evolve T sa h) t) atTop (𝓝 1) :=
  limit hx (fun s => (Spectral.norm_evolve T sa h s x).trans hx)
    (speed (h := h) (Spectral.evolve_zero T sa h) (Spectral.mandelstam_tamm T sa h x hx)) t

/-- Derivative of the survival amplitude at zero, including the physical factor −i/ℏ. -/
theorem amplitude_derivative :
    HasDerivAt (amplitude (x : H) (Spectral.evolve T sa h))
      (-Complex.I / (h.val : ℂ) * ((⟪(x : H), T x⟫_ℂ).re : ℂ)) 0 := by
  have hh := Spectral.derivative T sa h x 0
  rw [Spectral.intertwines, Spectral.evolve_zero, one_apply_eq_self] at hh
  have he : ⟪(x : H), T x⟫_ℂ = ((⟪(x : H), T x⟫_ℂ).re : ℂ) := by
    symm
    apply Complex.conj_eq_iff_re.mp
    rw [inner_conj_symm (T x) (x : H)]
    exact LinearPMap.IsSelfAdjoint.isSymmetric sa x x
  have hd := (hasDerivAt_const (0 : ℝ) (x : H)).inner ℂ hh
  rw [inner_smul_right, inner_zero_left, add_zero, he] at hd
  exact hd

include hx in
/-- Convergence in operator norm. The answer is a phase times the projection. -/
theorem spectral_product_limit (t : ℝ) :
    Tendsto (product (x : H) (Spectral.evolve T sa h) t) atTop
      (𝓝 (Spectral.phase h (⟪(x : H), T x⟫_ℂ).re t • ray (x : H))) :=
  product_limit hx (Spectral.evolve_zero T sa h) (amplitude_derivative T sa h x) t

end Spectral

section Bounded
variable (A : H →L[ℂ] H) (sa : IsSelfAdjoint A) (h : Hbar) {x : H} (hx : ‖x‖ = 1)

include sa hx in
theorem bounded_failure (t : ℝ) {n : ℕ} (hn : 0 < n) :
    1 - probability x (Bounded.evolve h A) t n ≤
      (Bounded.energySpread A x / h.val * |t|) ^ 2 / n :=
  failure_bound hx (fun s => (Bounded.norm_evolve h A sa s x).trans hx)
    (speed (h := h) (Bounded.evolve_zero h A) (Bounded.mandelstam_tamm h A sa hx)) t hn

include sa hx in
theorem bounded_limit (t : ℝ) :
    Tendsto (probability x (Bounded.evolve h A) t) atTop (𝓝 1) :=
  limit hx (fun s => (Bounded.norm_evolve h A sa s x).trans hx)
    (speed (h := h) (Bounded.evolve_zero h A) (Bounded.mandelstam_tamm h A sa hx)) t

end Bounded
end QM.Zeno

namespace QM.Spin

open Filter
open scoped Topology Real

/-- Probability of obtaining positive Z in every test during precession about X. -/
def monitored (h : Hbar) (ω t : ℝ) : ℕ → ℝ :=
  Zeno.probability initial (Bounded.evolve h (hamiltonian h.val ω)) t

theorem monitored_formula (h : Hbar) (ω t : ℝ) (n : ℕ) :
    monitored h ω t n = (Real.cos (ω * (t / n) / 2) ^ 2) ^ n := by
  rw [monitored, Zeno.probability_eq _ _ norm_initial, Zeno.amplitude, transverse_overlap,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem monitored_failure (h : Hbar) (ω t : ℝ) {n : ℕ} (hn : 0 < n) :
    1 - monitored h ω t n ≤ (ω * t / 2) ^ 2 / n := by
  have hf := Zeno.bounded_failure _ (isSelfAdjoint_hamiltonian h.val ω) h norm_initial t hn
  rw [transverse_spread] at hf
  have hh := h.2.ne'
  rw [show h.val * |ω| / 2 / h.val * |t| = |ω * t / 2| by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    field_simp, sq_abs] at hf
  exact hf

theorem monitored_limit (h : Hbar) (ω t : ℝ) :
    Tendsto (monitored h ω t) atTop (𝓝 1) :=
  Zeno.bounded_limit _ (isSelfAdjoint_hamiltonian h.val ω) h norm_initial t

/-- One final measurement gives a certain flip, while increasingly frequent tests suppress it. -/
theorem suppressed_flip (h : Hbar) (ω t : ℝ) (ht : ω * t = π) :
    monitored h ω t 1 = 0 ∧ Tendsto (monitored h ω t) atTop (𝓝 1) := by
  exact ⟨by simp [monitored_formula, ht], monitored_limit h ω t⟩

end QM.Spin
