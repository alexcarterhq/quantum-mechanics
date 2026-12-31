module

public import QM.WaveOperators.Perturbation
public import Physlib.QuantumMechanics.Operators.SpaceD.Multiplication
public import Physlib.QuantumMechanics.Operators.SpectralTheory.SelfAdjoint
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring

/-!
# Multiplication Hamiltonians and their unitary groups

On `L²(ℝᵈ)` multiplication by a real measurable symbol has its maximal
domain. The spectral propagator multiplies by `exp(-i t g/ℏ)`. A direct
strong derivative argument uses an integrable square bound for the
difference quotients, with representatives allowed to depend on time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set QuantumMechanics SpaceDHilbertSpace
open scoped Topology

namespace QM.WaveOperators

variable {n : ℕ}

/-- Multiplication by a real symbol on its maximal square-integrability domain. -/
abbrev multiplier (g : Space n → ℝ) : SpaceDHilbertSpace n →ₗ.[ℂ] SpaceDHilbertSpace n :=
  mulOperator volume (fun x => (g x : ℂ))

variable {g : Space n → ℝ}

theorem multiplier_selfAdjoint (hg : AEStronglyMeasurable g volume) :
    IsSelfAdjoint (multiplier g) := by
  apply mulOperator_isSelfAdjoint_ofReal
  · exact Complex.continuous_ofReal.comp_aestronglyMeasurable hg
  · funext x
    simp

theorem mem_multiplier (u : SpaceDHilbertSpace n) :
    u ∈ (multiplier g).domain ↔ MemLp (fun x => (g x : ℂ) * u x) 2 volume := Iff.rfl

theorem multiplier_apply (u : (multiplier g).domain) :
    multiplier g u =ᵐ[volume] fun x => (g x : ℂ) * (u : SpaceDHilbertSpace n) x :=
  mulOperator_apply_ae u

/-- Dominated convergence in Hilbert norm, with null sets varying in the
parameter for the a.e. representatives and bounds. -/
theorem tendsto_L2 {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {v : ι → SpaceDHilbertSpace n} {v₀ : SpaceDHilbertSpace n}
    (f : ι → Space n → ℂ) {bound : Space n → ℂ} (hb : MemLp bound 2 volume)
    (hrep : ∀ᶠ i in l, v i =ᵐ[volume] f i)
    (hle : ∀ᶠ i in l, ∀ᵐ k ∂volume, ‖f i k‖ ≤ ‖bound k‖)
    (hlim : ∀ᵐ k ∂volume, Tendsto (fun i => f i k) l (𝓝 (v₀ k))) :
    Tendsto v l (𝓝 v₀) := by
  have hd : Tendsto (fun i => ∫ k, ‖f i k - v₀ k‖ ^ 2) l
      (𝓝 (∫ _k : Space n, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun k => (‖bound k‖ + ‖v₀ k‖) ^ 2) ?_ ?_
      ((hb.norm.add (Lp.memLp v₀).norm).integrable_sq) ?_
    · filter_upwards [hrep] with i hi
      have hfi : MemLp (f i) 2 volume := (Lp.memLp _).ae_eq hi
      exact ((hfi.sub (Lp.memLp v₀)).norm.integrable_sq).1
    · filter_upwards [hle] with i hi
      filter_upwards [hi] with k hk
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add hk le_rfl)) _
    · filter_upwards [hlim] with k hk
      simpa using ((hk.sub (tendsto_const_nhds (x := v₀ k))).norm.pow 2)
  rw [integral_zero] at hd
  have hsq : Tendsto (fun i => ‖v i - v₀‖ ^ 2) l (𝓝 0) := by
    refine hd.congr' ?_
    filter_upwards [hrep] with i hi
    rw [Coulomb.l2_norm]
    apply integral_congr_ae
    filter_upwards [hi, Lp.coeFn_sub (v i) v₀] with k hk hs
    simp only [hs, Pi.sub_apply, hk]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

variable (h : Hbar)

/-- The Schrödinger phase for real energy `e`. -/
def phase (t e : ℝ) : ℂ := Complex.exp (((-t * e / h.val : ℝ) : ℂ) * Complex.I)

@[simp] theorem norm_phase (t e : ℝ) : ‖phase h t e‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

@[simp] theorem phase_zero (e : ℝ) : phase h 0 e = 1 := by simp [phase]

theorem phase_derivative (t e : ℝ) (c : ℂ) :
    HasDerivAt (fun r => phase h r e * c)
      ((-Complex.I / (h.val : ℂ)) * ((e : ℂ) * (phase h t e * c))) t := by
  have ht : HasDerivAt (fun y : ℝ => -y) (-1) t := (hasDerivAt_id' t).neg
  have hd := ((((ht.mul_const e).div_const h.val).ofReal_comp.mul_const Complex.I).cexp.mul_const c)
  have he : (-Complex.I / (h.val : ℂ)) * ((e : ℂ) * (phase h t e * c)) =
      phase h t e * (((-1 * e / h.val : ℝ) : ℂ) * Complex.I) * c := by
    push_cast
    ring
  rw [he]
  exact hd

variable (hg : AEStronglyMeasurable g volume)

include hg in
private theorem phase_mem (t : ℝ) (u : SpaceDHilbertSpace n) :
    MemLp (fun x => phase h t (g x) * u x) 2 volume := by
  have hc : Continuous (phase h t) := by unfold phase; fun_prop
  refine (Lp.memLp u).congr_norm ((hc.comp_aestronglyMeasurable hg).mul
    (Lp.aestronglyMeasurable u)) ?_
  exact Eventually.of_forall fun x => by simp

private def phaseState (t : ℝ) (u : SpaceDHilbertSpace n) : SpaceDHilbertSpace n :=
  (phase_mem h hg t u).toLp _

private theorem phaseState_ae (t : ℝ) (u : SpaceDHilbertSpace n) :
    phaseState h hg t u =ᵐ[volume] fun x => phase h t (g x) * u x :=
  (phase_mem h hg t u).coeFn_toLp

private theorem phaseState_continuous (t : ℝ) : Continuous (phaseState h hg t) := by
  suffices Isometry (phaseState h hg t) from this.continuous
  rw [isometry_iff_dist_eq]
  intro u v
  rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    Coulomb.l2_norm, Coulomb.l2_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (phaseState h hg t u) (phaseState h hg t v),
    Lp.coeFn_sub u v, phaseState_ae h hg t u, phaseState_ae h hg t v] with x hs hx hu hv
  simp only [hs, hx, Pi.sub_apply, hu, hv, ← mul_sub, norm_mul, norm_phase, one_mul]

private theorem phaseState_domain (u : (multiplier g).domain) (t : ℝ) :
    phaseState h hg t u ∈ (multiplier g).domain := by
  apply (mem_multiplier _).mpr
  refine (Lp.memLp (phaseState h hg t (multiplier g u))).ae_eq ?_
  filter_upwards [phaseState_ae h hg t (multiplier g u), phaseState_ae h hg t u,
    multiplier_apply u] with x h₁ h₂ h₃
  simp only [h₁, h₂, h₃, mul_left_comm]

private theorem phaseState_solution (u : (multiplier g).domain) :
    Spectral.IsSolution h (multiplier g) (fun r => phaseState h hg r u) := by
  refine ⟨phaseState_domain h hg u, fun t => ?_⟩
  let c := -Complex.I / (h.val : ℂ)
  let f := fun r x => phase h r (g x) * (u : SpaceDHilbertSpace n) x
  let v := fun x => c * ((g x : ℂ) * (u : SpaceDHilbertSpace n) x)
  let w := fun r x => c * ((g x : ℂ) * f r x)
  have hv : MemLp v 2 volume := ((mem_multiplier _).mp u.2).const_mul c
  have hd (r : ℝ) (x : Space n) : HasDerivAt (fun a => f a x) (w r x) r :=
    phase_derivative h r (g x) _
  have hn (r : ℝ) (x : Space n) : ‖w r x‖ = ‖v x‖ := by simp [w, v, f]
  refine hasDerivAt_iff_tendsto_slope.mpr ?_
  refine tendsto_L2 (fun r x => slope (fun s => f s x) t r) hv ?_ ?_ ?_
  · refine Eventually.of_forall fun r => ?_
    rw [slope_def_module]
    filter_upwards [Lp.coeFn_smul (r - t)⁻¹ (phaseState h hg r u - phaseState h hg t u),
      Lp.coeFn_sub (phaseState h hg r u) (phaseState h hg t u),
      phaseState_ae h hg r u, phaseState_ae h hg t u] with x h₁ h₂ h₃ h₄
    simp only [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃, h₄, slope_def_module, f]
  · filter_upwards [self_mem_nhdsWithin] with r hr
    refine Eventually.of_forall fun x => ?_
    have hb : ‖f r x - f t x‖ ≤ ‖v x‖ * ‖r - t‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s => f s x) (f' := fun s => w s x)
        (fun s _ => (hd s x).hasDerivWithinAt)
        (fun s _ => (hn s x).le)
        (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (mem_univ t) (mem_univ r)
    rw [slope_def_module, norm_smul, norm_inv,
      inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hr))]
    exact hb.trans_eq (mul_comm _ _)
  · let y : (multiplier g).domain := ⟨_, phaseState_domain h hg u t⟩
    filter_upwards [Lp.coeFn_smul c (multiplier g y), multiplier_apply y,
      phaseState_ae h hg t u] with x h₁ h₂ h₃
    change Tendsto _ _ (𝓝 ((c • multiplier g y) x))
    rw [h₁, Pi.smul_apply, smul_eq_mul, h₂]
    change Tendsto _ _ (𝓝 (c * ((g x : ℂ) * phaseState h hg t u x)))
    rw [h₃]
    exact (hd t x).tendsto_slope

/-- The strong spectral propagator for `M_g` is pointwise multiplication
by the Schrödinger phase, including on states outside `D(M_g)`. -/
theorem multiplier_evolve (t : ℝ) (u : SpaceDHilbertSpace n) :
    Spectral.evolve (multiplier g) (multiplier_selfAdjoint hg) h t u =ᵐ[volume]
      fun x => phase h t (g x) * u x := by
  let A := multiplier g
  have sa := multiplier_selfAdjoint hg
  let V := Spectral.evolve A sa h
  have he (v : A.domain) : (fun r => V r v) = (fun r => phaseState h hg r v) := by
    refine Spectral.solution_unique h A (LinearPMap.IsSelfAdjoint.isSymmetric sa)
      ⟨Spectral.preserves_domain A sa h v, Spectral.derivative A sa h v⟩
      (phaseState_solution h hg v) ?_
    simp only [V, Spectral.evolve_zero, one_apply_eq_self]
    symm
    apply Lp.ext
    simpa only [phase_zero, one_mul] using phaseState_ae h hg 0 v
  have hc := isClosed_eq (V t).continuous (phaseState_continuous h hg t)
  have hi : (A.domain : Set (SpaceDHilbertSpace n)) ⊆ {v | V t v = phaseState h hg t v} :=
    fun v hv => congrFun (he ⟨v,hv⟩) t
  have heq : V t u = phaseState h hg t u := closure_minimal hi hc (sa.dense_domain u)
  change V t u =ᵐ[volume] _
  rw [heq]
  exact phaseState_ae h hg t u

end QM.WaveOperators
