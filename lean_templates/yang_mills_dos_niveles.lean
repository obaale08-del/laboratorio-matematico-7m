import Mathlib

namespace YangMillsDosNiveles

-- Núcleo de orden, brecha espectral y decaimiento discreto de correlaciones.

theorem spectral_gap_pos_iff (E0 E1 : ℝ) :
    0 < E1 - E0 ↔ E0 < E1 := by
  constructor <;> intro h <;> linarith

theorem transfer_order_from_monotone (lam : ℝ → ℝ) (E0 E1 : ℝ)
    (hmono : ∀ x y : ℝ, x < y → lam y < lam x)
    (hgap : 0 < E1 - E0) :
    lam E1 < lam E0 := by
  exact hmono E0 E1 ((spectral_gap_pos_iff E0 E1).mp hgap)

def corr (c1 r : ℝ) (t : ℕ) : ℝ :=
  c1 * r ^ t

theorem corr_step_lt (c1 r : ℝ) (t : ℕ)
    (hc1 : 0 < c1) (hr_pos : 0 < r) (hr_lt : r < 1) :
    corr c1 r (t + 1) < corr c1 r t := by
  dsimp [corr]
  have hpow_pos : 0 < r ^ t := pow_pos hr_pos t
  have hmul_r : r ^ t * r < r ^ t * 1 := mul_lt_mul_of_pos_left hr_lt hpow_pos
  have hstep : r ^ (t + 1) < r ^ t := by
    simpa [pow_succ, mul_one] using hmul_r
  exact mul_lt_mul_of_pos_left hstep hc1

end YangMillsDosNiveles
