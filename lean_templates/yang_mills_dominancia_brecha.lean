import Mathlib

namespace YangMillsDominanciaBrecha

-- Cota superior por el modo mas lento (menor brecha -> mayor tasa r1 > r2 > 0):
-- Para todo t : corrTwo c1 c2 r1 r2 t <= (c1 + c2) * r1 ^ t
-- Para t >= 1 (t = k + 1): corrTwo c1 c2 r1 r2 (k + 1) < (c1 + c2) * r1 ^ (k + 1).

def corrTwo (c1 c2 r1 r2 : ℝ) (t : ℕ) : ℝ :=
  c1 * r1 ^ t + c2 * r2 ^ t

theorem pow_mono_of_pos_lt (r2 r1 : ℝ) (t : ℕ)
    (hr2_pos : 0 < r2) (hr_lt : r2 < r1) :
    r2 ^ t ≤ r1 ^ t := by
  induction t with
  | zero =>
    simp
  | succ k ih =>
    have hr1_pos : 0 < r1 := lt_trans hr2_pos hr_lt
    have hk1 : r2 ^ k * r2 ≤ r1 ^ k * r2 :=
      mul_le_mul_of_nonneg_right ih (le_of_lt hr2_pos)
    have hk2 : r1 ^ k * r2 ≤ r1 ^ k * r1 :=
      mul_le_mul_of_nonneg_left (le_of_lt hr_lt) (pow_nonneg (le_of_lt hr1_pos) k)
    have htrans : r2 ^ k * r2 ≤ r1 ^ k * r1 := le_trans hk1 hk2
    simpa [pow_succ] using htrans

theorem pow_strict_mono_succ (r2 r1 : ℝ) (k : ℕ)
    (hr2_pos : 0 < r2) (hr_lt : r2 < r1) :
    r2 ^ (k + 1) < r1 ^ (k + 1) := by
  have hr1_pos : 0 < r1 := lt_trans hr2_pos hr_lt
  have hpow_le : r2 ^ k ≤ r1 ^ k := pow_mono_of_pos_lt r2 r1 k hr2_pos hr_lt
  have hk1 : r2 ^ k * r2 ≤ r1 ^ k * r2 :=
    mul_le_mul_of_nonneg_right hpow_le (le_of_lt hr2_pos)
  have hk2 : r1 ^ k * r2 < r1 ^ k * r1 :=
    mul_lt_mul_of_pos_left hr_lt (pow_pos hr1_pos k)
  have htrans : r2 ^ k * r2 < r1 ^ k * r1 := lt_of_le_of_lt hk1 hk2
  simpa [pow_succ] using htrans

theorem submode_le_dominant_mode (c2 r2 r1 : ℝ) (t : ℕ)
    (hc2_nonneg : 0 ≤ c2) (hr2_pos : 0 < r2) (hr_lt : r2 < r1) :
    c2 * r2 ^ t ≤ c2 * r1 ^ t := by
  have hpow : r2 ^ t ≤ r1 ^ t := pow_mono_of_pos_lt r2 r1 t hr2_pos hr_lt
  exact mul_le_mul_of_nonneg_left hpow hc2_nonneg

theorem corrTwo_le_envelope (c1 c2 r1 r2 : ℝ) (t : ℕ)
    (hc2_nonneg : 0 ≤ c2) (hr2_pos : 0 < r2) (hr_lt : r2 < r1) :
    corrTwo c1 c2 r1 r2 t ≤ (c1 + c2) * r1 ^ t := by
  dsimp [corrTwo]
  have hsub : c2 * r2 ^ t ≤ c2 * r1 ^ t :=
    submode_le_dominant_mode c2 r2 r1 t hc2_nonneg hr2_pos hr_lt
  have hsum : c1 * r1 ^ t + c2 * r2 ^ t ≤ c1 * r1 ^ t + c2 * r1 ^ t :=
    add_le_add_left hsub (c1 * r1 ^ t)
  simpa [add_mul] using hsum

theorem corrTwo_lt_envelope_succ (c1 c2 r1 r2 : ℝ) (k : ℕ)
    (hc2_pos : 0 < c2) (hr2_pos : 0 < r2) (hr_lt : r2 < r1) :
    corrTwo c1 c2 r1 r2 (k + 1) < (c1 + c2) * r1 ^ (k + 1) := by
  dsimp [corrTwo]
  have hpow_lt : r2 ^ (k + 1) < r1 ^ (k + 1) :=
    pow_strict_mono_succ r2 r1 k hr2_pos hr_lt
  have hsub_lt : c2 * r2 ^ (k + 1) < c2 * r1 ^ (k + 1) :=
    mul_lt_mul_of_pos_left hpow_lt hc2_pos
  have hsum_lt : c1 * r1 ^ (k + 1) + c2 * r2 ^ (k + 1) <
      c1 * r1 ^ (k + 1) + c2 * r1 ^ (k + 1) :=
    add_lt_add_left hsub_lt (c1 * r1 ^ (k + 1))
  simpa [add_mul] using hsum_lt

end YangMillsDominanciaBrecha
