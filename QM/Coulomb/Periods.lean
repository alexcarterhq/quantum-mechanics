module

public import QM.Coulomb.Expansion

/-!
# Common periods of the hydrogen levels

The relevant periods are vector periods, including the global phase.
The common period of the first N levels is the ground-state period times
the least common multiple of 1², …, N². We give its minimality too.
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics Constants Filter
open scoped Real

variable (H : HydrogenAtom 3)

def bohrPeriod : ℝ := 2 * π * (ℏ : ℝ) / H.rydbergEnergy

theorem bohrPeriod_pos (hk : 0 < H.k) : 0 < bohrPeriod H :=
  div_pos (mul_pos (mul_pos zero_lt_two Real.pi_pos) ℏ_pos) (H.rydbergEnergy_pos hk.ne')

def periodSteps (N : ℕ) : ℕ := (Finset.range N).lcm (fun n => (n + 1)^2)

theorem periodSteps_pos (N : ℕ) : 0 < periodSteps N :=
  Nat.pos_of_ne_zero <| Finset.lcm_ne_zero_iff.mpr fun n _ => by positivity

theorem level_dvd_steps {n N : ℕ} (hn : n < N) : (n+1)^2 ∣ periodSteps N :=
  Finset.dvd_lcm (f := fun n => (n + 1)^2) (Finset.mem_range.mpr hn)

def returnTime (N : ℕ) : ℝ := bohrPeriod H * (periodSteps N : ℝ)

theorem returnTime_pos (hk : 0 < H.k) (N : ℕ) : 0 < returnTime H N :=
  mul_pos (bohrPeriod_pos H hk) (by exact_mod_cast periodSteps_pos N)

theorem returnTime_tendsto (hk : 0 < H.k) : Tendsto (returnTime H) atTop atTop := by
  apply Tendsto.const_mul_atTop (bohrPeriod_pos H hk)
  apply (tendsto_natCast_atTop_atTop (R := ℝ)).comp
  refine tendsto_atTop_mono (f := id) ?_ tendsto_id
  rintro (_ | n)
  · exact Nat.zero_le _
  · have h := Nat.le_of_dvd (periodSteps_pos (n+1)) (level_dvd_steps (Nat.lt_succ_self n))
    exact le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) _) h

theorem phase_as_turns (hk : 0 < H.k) (n : ℕ) (t : ℝ) :
    Spectral.phase ℏ (H.energyLevel n) t =
      Complex.exp (((t / (bohrPeriod H * ((n : ℝ) + 1)^2) : ℝ) : ℂ) *
        (2 * (π : ℂ) * Complex.I)) := by
  rw [Spectral.phase, energy_formula, bohrPeriod]
  congr 1
  have hR : (H.rydbergEnergy : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (H.rydbergEnergy_pos hk.ne').ne'
  have hh : ((ℏ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ℏ_pos.ne'
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  push_cast
  field_simp

/-- At nonnegative times, an individual level returns exactly at its whole turns. -/
theorem phase_one_iff (hk : 0 < H.k) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Spectral.phase ℏ (H.energyLevel n) t = 1 ↔
      ∃ k : ℕ, t = bohrPeriod H * (↑((n+1)^2 * k : ℕ) : ℝ) := by
  rw [phase_as_turns H hk]
  have hd : 0 < bohrPeriod H * ((n : ℝ) + 1)^2 :=
    mul_pos (bohrPeriod_pos H hk) (by positivity)
  constructor
  · intro he
    obtain ⟨k,hk'⟩ := Complex.exp_eq_one_iff.mp he
    have hp : 2 * (π : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
        Complex.I_ne_zero
    have hr : t / (bohrPeriod H * ((n : ℝ) + 1)^2) = (k : ℝ) := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_intCast]
      exact mul_right_cancel₀ hp hk'
    have hk0 : 0 ≤ (k : ℝ) := hr ▸ div_nonneg ht hd.le
    have hkn : (k.toNat : ℝ) = (k : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ k by exact_mod_cast hk0)
    refine ⟨k.toNat, ?_⟩
    rw [(div_eq_iff hd.ne').mp hr]
    push_cast
    rw [hkn]
    ring
  · rintro ⟨k,rfl⟩
    have he : bohrPeriod H * (↑((n+1)^2 * k : ℕ) : ℝ) /
        (bohrPeriod H * ((n : ℝ) + 1)^2) = k := by
      rw [div_eq_iff hd.ne']
      push_cast
      ring
    rw [he, Complex.ofReal_natCast, Complex.exp_nat_mul_two_pi_mul_I]

theorem phase_return (hk : 0 < H.k) {n N : ℕ} (hn : n < N) :
    Spectral.phase ℏ (H.energyLevel n) (returnTime H N) = 1 := by
  obtain ⟨k,hk'⟩ := level_dvd_steps hn
  exact (phase_one_iff H hk n (returnTime_pos H hk N).le).mpr
    ⟨k, by rw [returnTime, hk']⟩

theorem returnTime_le (hk : 0 < H.k) {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 < t)
    (h : ∀ n < N, Spectral.phase ℏ (H.energyLevel n) t = 1) :
    returnTime H N ≤ t := by
  obtain ⟨m,hm⟩ := (phase_one_iff H hk 0 ht.le).mp (h 0 hN)
  simp only [Nat.zero_add, one_pow, one_mul] at hm
  have hd : periodSteps N ∣ m := by
    apply Finset.lcm_dvd_iff.mpr
    intro n hn
    obtain ⟨k,hk'⟩ := (phase_one_iff H hk n ht.le).mp (h n (Finset.mem_range.mp hn))
    exact ⟨k, Nat.cast_injective (R := ℝ) (mul_left_cancel₀
      (bohrPeriod_pos H hk).ne' (hm.symm.trans hk'))⟩
  have hpos : 0 < m := Nat.pos_of_ne_zero (by
    rintro rfl
    simp only [Nat.cast_zero, mul_zero] at hm
    exact ht.ne' hm)
  rw [hm, returnTime]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_dvd hpos hd)
    (bohrPeriod_pos H hk).le

end QM.Coulomb
