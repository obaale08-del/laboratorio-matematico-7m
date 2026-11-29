import Mathlib

namespace YangMillsConvergenciaAsintotica

noncomputable def excitedResidueRatio (c r : ℕ → ℝ) (N t : ℕ) : ℝ :=
  (∑ i ∈ (Finset.range N).erase 0, (c i * r i ^ t)) / (c 0 * r 0 ^ t)

theorem pow_le_of_nonneg (a b : ℝ) (t : ℕ)
    (ha_nonneg : 0 ≤ a) (hab : a ≤ b) :
    a ^ t ≤ b ^ t := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    have h1 : a ^ k * a ≤ b ^ k * a :=
      mul_le_mul_of_nonneg_right ih ha_nonneg
    have h2 : b ^ k * a ≤ b ^ k * b :=
      mul_le_mul_of_nonneg_left hab (pow_nonneg (le_trans ha_nonneg hab) k)
    exact le_trans h1 h2

theorem pow_div_le_of_le (ri r1 r0 : ℝ) (t : ℕ)
    (hri_nonneg : 0 ≤ ri) (hr0_pos : 0 < r0) (hri_le_r1 : ri ≤ r1) :
    (ri / r0) ^ t ≤ (r1 / r0) ^ t := by
  have hinv_nonneg : 0 ≤ r0⁻¹ := inv_nonneg.mpr (le_of_lt hr0_pos)
  have hbase_le : ri / r0 ≤ r1 / r0 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hri_le_r1 hinv_nonneg
  have hbase_nonneg : 0 ≤ ri / r0 := by
    rw [div_eq_mul_inv]
    exact mul_nonneg hri_nonneg hinv_nonneg
  exact pow_le_of_nonneg (ri / r0) (r1 / r0) t hbase_nonneg hbase_le

theorem excitedResidueRatio_le_geometric_bound (c r : ℕ → ℝ) (N t : ℕ) (r1 : ℝ)
    (hc_nonneg : ∀ i < N, 0 ≤ c i) (hc0_pos : 0 < c 0)
    (hr_pos : ∀ i < N, 0 < r i) (_hr1_pos : 0 < r1) (hr0_pos : 0 < r 0)
    (hr_le_r1 : ∀ i < N, r i ≤ r1) :
    excitedResidueRatio c r N t ≤
      (∑ i ∈ (Finset.range N).erase 0, (c i / c 0)) * (r1 / r 0) ^ t := by
  dsimp [excitedResidueRatio]
  rw [Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro i hi
  have hi_lt : i < N := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
  have hpow : (r i / r 0) ^ t ≤ (r1 / r 0) ^ t := by
    convert pow_div_le_of_le (r i) r1 (r 0) t
      (le_of_lt (hr_pos i hi_lt)) hr0_pos (hr_le_r1 i hi_lt) using 1
  have hmul : (c i / c 0) * (r i / r 0) ^ t ≤ (c i / c 0) * (r1 / r 0) ^ t :=
    mul_le_mul_of_nonneg_left hpow (div_nonneg (hc_nonneg i hi_lt) (le_of_lt hc0_pos))
  have hrew : (c i / c 0) * (r i / r 0) ^ t = (c i * r i ^ t) / (c 0 * r 0 ^ t) := by
    have hr0_pow : (r 0) ^ t ≠ 0 := pow_ne_zero t (ne_of_gt hr0_pos)
    rw [div_pow, div_mul_div_comm]
  exact le_trans (le_of_eq hrew.symm) hmul

end YangMillsConvergenciaAsintotica
