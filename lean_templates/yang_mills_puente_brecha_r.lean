import Mathlib

namespace YangMillsPuenteBrechaR

-- Puente autónomo entre brecha positiva (0 < delta), factor r in (0, 1)
-- y decaimiento estricto paso a paso en corr c1 r t = c1 * r ^ t.

def corr (c1 r : ℝ) (t : ℕ) : ℝ :=
  c1 * r ^ t

theorem corr_step_lt_of_unit (c1 r : ℝ) (t : ℕ)
    (hc1 : 0 < c1) (hr_pos : 0 < r) (hr_lt : r < 1) :
    corr c1 r (t + 1) < corr c1 r t := by
  dsimp [corr]
  have hpow_pos : 0 < r ^ t := pow_pos hr_pos t
  have hmul_r : r ^ t * r < r ^ t * 1 := mul_lt_mul_of_pos_left hr_lt hpow_pos
  have hstep : r ^ (t + 1) < r ^ t := by
    simpa [pow_succ, mul_one] using hmul_r
  exact mul_lt_mul_of_pos_left hstep hc1

theorem gap_in_unit_interval (decay : ℝ → ℝ) (a delta : ℝ)
    (hbounds : ∀ x : ℝ, 0 < x → 0 < decay x ∧ decay x < 1)
    (ha : 0 < a) (hdelta : 0 < delta) :
    0 < decay (a * delta) ∧ decay (a * delta) < 1 := by
  have hprod : 0 < a * delta := mul_pos ha hdelta
  exact hbounds (a * delta) hprod

theorem gap_implies_corr_step_lt (decay : ℝ → ℝ) (a delta c1 : ℝ) (t : ℕ)
    (hbounds : ∀ x : ℝ, 0 < x → 0 < decay x ∧ decay x < 1)
    (ha : 0 < a) (hdelta : 0 < delta) (hc1 : 0 < c1) :
    corr c1 (decay (a * delta)) (t + 1) < corr c1 (decay (a * delta)) t := by
  obtain ⟨hr_pos, hr_lt⟩ := gap_in_unit_interval decay a delta hbounds ha hdelta
  exact corr_step_lt_of_unit c1 (decay (a * delta)) t hc1 hr_pos hr_lt

end YangMillsPuenteBrechaR
