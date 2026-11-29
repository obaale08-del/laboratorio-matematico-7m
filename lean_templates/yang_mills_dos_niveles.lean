import Mathlib

namespace YangMillsDosNiveles

-- Núcleo de orden, brecha espectral, decaimiento paso a paso y cotas a tiempo t.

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

theorem corr_le_envelope (c1 M r : ℝ) (t : ℕ)
    (hcM : c1 ≤ M) (hr : 0 ≤ r) :
    corr c1 r t ≤ M * r ^ t := by
  dsimp [corr]
  exact mul_le_mul_of_nonneg_right hcM (pow_nonneg hr t)

theorem corr_mono_rate_le (c1 r1 r2 : ℝ) (t : ℕ)
    (hc1 : 0 ≤ c1) (hr1 : 0 ≤ r1) (hr_le : r1 ≤ r2) :
    corr c1 r1 t ≤ corr c1 r2 t := by
  dsimp [corr]
  have hpow_le : r1 ^ t ≤ r2 ^ t := pow_le_pow_left₀ hr1 hr_le t
  exact mul_le_mul_of_nonneg_left hpow_le hc1

theorem corr_strict_rate_lt (c1 r1 r2 : ℝ) {t : ℕ}
    (hc1 : 0 < c1) (hr1 : 0 < r1) (hr_lt : r1 < r2) (ht : 1 ≤ t) :
    corr c1 r1 t < corr c1 r2 t := by
  dsimp [corr]
  have hpow_lt : r1 ^ t < r2 ^ t := pow_lt_pow_left₀ hr_lt (le_of_lt hr1) (by omega)
  exact mul_lt_mul_of_pos_left hpow_lt hc1

end YangMillsDosNiveles
