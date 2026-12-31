module

public import QM.WaveOperators.BornAnalytic

/-!
# Order-by-order conservation of inner products

The wave operators are isometries at every real coupling. Uniqueness
of the convergent expansion forces each positive-order term in the
same-direction inner product to vanish. This argument needs no
surjectivity assumption.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace
open scoped Topology InnerProductSpace ComplexConjugate

namespace QM.WaveOperators.Localizer

local notation "H" => SpaceDHilbertSpace 3
variable (L : Localizer) (P : Particle) (d : Direction)
variable {M N : Localizer} {a c : ℝ} {x y : H}

theorem sameDirection_sum (h : L.Product M N) (ha : 0 < a)
    (hx : M.Probe P x) (hy : M.Probe P y) (hc : |c| * ratio P M N a < 1) :
    HasSum (fun i => (c : ℂ) ^ i •
      pairTerms (L.bornVector P d x) (L.bornVector P d x) (L.bornVector P d y) i)
        ⟪x, y⟫_ℂ := by
  have hs := pairTerms_summable (X := ‖x‖) (Y := ‖y‖) (by rw [bornVector])
    (by rw [bornVector]) (L.bornVector_bound P d h ha hx)
    (L.bornVector_bound P d h ha hx) (L.bornVector_bound P d h ha hy)
    (ratio_nonneg P M N ha) hc
  have ht := pairTerms_summable (X := ‖x‖) (Y := ‖y‖) (by rw [bornVector])
    (by rw [bornTail, LinearIsometry.norm_map])
    (L.bornVector_bound P d h ha hx) (L.bornTail_bound P d c h ha hx)
    (L.bornTail_bound P d c h ha hy) (ratio_nonneg P M N ha) hc
  have he := expansion_exact (pairTerms_step (L.bornTail_step P d c h hx)
    (L.bornTail_step P d c h hy))
  have h₀ : pairTerms (L.bornVector P d x) (L.bornTail P d c x)
      (L.bornTail P d c y) 0 = ⟪x, y⟫_ℂ := by
    simp [pairTerms, bornTail]
  simp only [h₀] at he
  rw [hs.of_norm.hasSum_iff_tendsto_nat, tendsto_iff_dist_tendsto_zero]
  simp only [dist_comm _ ⟪x, y⟫_ℂ, dist_eq_norm, he]
  exact ht.tendsto_atTop_zero

theorem sameDirection_zero (h : L.Product M N) (hx : M.Probe P x) (hy : M.Probe P y)
    {n : ℕ} (hn : 0 < n) :
    pairTerms (L.bornVector P d x) (L.bornVector P d x) (L.bornVector P d y) n = 0 := by
  have hd := coupling_derivatives (ratio_nonneg P M N zero_lt_one)
    (f := fun _ => ⟪x, y⟫_ℂ)
    (u := pairTerms (L.bornVector P d x) (L.bornVector P d x) (L.bornVector P d y))
    (fun z hz => by
      simpa only [← Complex.ofReal_pow, Complex.coe_smul] using
        L.sameDirection_sum P d h zero_lt_one hx hy hz) n
  rw [iteratedDeriv_const, ite_eq_right hn.ne', nsmul_eq_mul] at hd
  exact (mul_eq_zero.mp hd.symm).resolve_left (by exact_mod_cast (Nat.factorial_pos n).ne')

/-- At order `n>0` the total same-direction correction vanishes. -/
theorem wave_conservation (h : L.Product M N) (hx : M.Probe P x) (hy : M.Probe P y)
    {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.range (n+1), ⟪L.bornVector P d x i, L.bornVector P d y (n-i)⟫_ℂ = 0 := by
  rw [← pairTerms_eq]
  exact L.sameDirection_zero P d h hx hy hn

theorem wave_conservation_one (h : L.Product M N) (hx : M.Probe P x) (hy : M.Probe P y) :
    ⟪L.bornVector P d x 1, y⟫_ℂ + ⟪x, L.bornVector P d y 1⟫_ℂ = 0 := by
  have he := L.sameDirection_zero P d h hx hy (n := 1) zero_lt_one
  rw [pairTerms, Finset.sum_range_one, Nat.sub_zero] at he
  exact he

theorem wave_conservation_two (h : L.Product M N) (hx : M.Probe P x) (hy : M.Probe P y) :
    ⟪L.bornVector P d x 2, y⟫_ℂ + (⟪x, L.bornVector P d y 2⟫_ℂ +
      ⟪L.bornVector P d x 1, L.bornVector P d y 1⟫_ℂ) = 0 := by
  have he := L.sameDirection_zero P d h hx hy (n := 2) (by decide)
  rw [pairTerms, Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero] at he
  exact he

end QM.WaveOperators.Localizer
