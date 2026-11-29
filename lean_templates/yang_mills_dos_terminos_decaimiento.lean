import Mathlib

namespace YangMillsDosTerminosDecaimiento

-- Suma de dos términos de decaimiento exponencial discreto:
-- corrTwo c1 c2 r1 r2 t = c1 * r1 ^ t + c2 * r2 ^ t.

def corrTwo (c1 c2 r1 r2 : ℝ) (t : ℕ) : ℝ :=
  c1 * r1 ^ t + c2 * r2 ^ t

theorem single_term_step_lt (c r : ℝ) (t : ℕ)
    (hc : 0 < c) (hr_pos : 0 < r) (hr_lt : r < 1) :
    c * r ^ (t + 1) < c * r ^ t := by
  have hpow_pos : 0 < r ^ t := pow_pos hr_pos t
  have hmul_r : r ^ t * r < r ^ t * 1 := mul_lt_mul_of_pos_left hr_lt hpow_pos
  have hstep : r ^ (t + 1) < r ^ t := by
    simpa [pow_succ, mul_one] using hmul_r
  exact mul_lt_mul_of_pos_left hstep hc

theorem corrTwo_step_lt (c1 c2 r1 r2 : ℝ) (t : ℕ)
    (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hr1_pos : 0 < r1) (hr1_lt : r1 < 1)
    (hr2_pos : 0 < r2) (hr2_lt : r2 < 1) :
    corrTwo c1 c2 r1 r2 (t + 1) < corrTwo c1 c2 r1 r2 t := by
  dsimp [corrTwo]
  have h1 : c1 * r1 ^ (t + 1) < c1 * r1 ^ t :=
    single_term_step_lt c1 r1 t hc1 hr1_pos hr1_lt
  have h2 : c2 * r2 ^ (t + 1) < c2 * r2 ^ t :=
    single_term_step_lt c2 r2 t hc2 hr2_pos hr2_lt
  exact add_lt_add h1 h2

end YangMillsDosTerminosDecaimiento
