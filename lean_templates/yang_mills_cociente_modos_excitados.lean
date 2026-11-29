import Mathlib

namespace YangMillsCocienteModosExcitados

-- Cociente de un modo excitado i frente al modo dominante (indice 0) en el paso t:
-- modeRatio c r i t = (c i * r i ^ t) / (c 0 * r 0 ^ t).

noncomputable def modeRatio (c r : ℕ → ℝ) (i t : ℕ) : ℝ :=
  (c i * r i ^ t) / (c 0 * r 0 ^ t)

noncomputable def excitedResidueRatio (c r : ℕ → ℝ) (N t : ℕ) : ℝ :=
  (∑ i ∈ (Finset.range N).erase 0, (c i * r i ^ t)) / (c 0 * r 0 ^ t)

theorem modeRatio_eq_div_pow (c r : ℕ → ℝ) (i t : ℕ)
    (hr0 : r 0 ≠ 0) :
    modeRatio c r i t = (c i / c 0) * (r i / r 0) ^ t := by
  dsimp [modeRatio]
  have hr0_pow : r 0 ^ t ≠ 0 := pow_ne_zero t hr0
  rw [div_pow, div_mul_div_comm]

theorem pow_ratio_le_one (ri r0 : ℝ) (t : ℕ)
    (hri_pos : 0 < ri) (hr0_pos : 0 < r0) (hri_lt_r0 : ri < r0) :
    (ri / r0) ^ t ≤ 1 := by
  have hq_pos : 0 < ri / r0 := div_pos hri_pos hr0_pos
  have hq_lt_one : ri / r0 < 1 := (div_lt_one hr0_pos).mpr hri_lt_r0
  induction t with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ]
    have h1 : (ri / r0) ^ k * (ri / r0) ≤ 1 * (ri / r0) :=
      mul_le_mul_of_nonneg_right ih (le_of_lt hq_pos)
    have h2 : 1 * (ri / r0) ≤ 1 := by
      simpa [one_mul] using (le_of_lt hq_lt_one)
    exact le_trans h1 h2

theorem pow_ratio_succ_lt_self (ri r0 : ℝ) (t : ℕ)
    (hri_pos : 0 < ri) (hr0_pos : 0 < r0) (hri_lt_r0 : ri < r0) :
    (ri / r0) ^ (t + 1) < (ri / r0) ^ t := by
  have hq_pos : 0 < ri / r0 := div_pos hri_pos hr0_pos
  have hq_lt_one : ri / r0 < 1 := (div_lt_one hr0_pos).mpr hri_lt_r0
  have hpow_pos : 0 < (ri / r0) ^ t := pow_pos hq_pos t
  have hmul : (ri / r0) ^ t * (ri / r0) < (ri / r0) ^ t * 1 :=
    mul_lt_mul_of_pos_left hq_lt_one hpow_pos
  simpa [pow_succ, mul_one] using hmul

theorem modeRatio_le_initial (c r : ℕ → ℝ) (i t : ℕ)
    (hci_nonneg : 0 ≤ c i) (hc0_pos : 0 < c 0)
    (hri_pos : 0 < ri) (hr0_pos : 0 < r0) (hri_lt_r0 : ri < r0)
    (hr_eq : r i = ri) (hr0_eq : r 0 = r0) :
    modeRatio c r i t ≤ c i / c 0 := by
  rw [modeRatio_eq_div_pow c r i t (by simpa [hr0_eq] using ne_of_gt hr0_pos)]
  rw [hr_eq, hr0_eq]
  have hq_pow_le : (ri / r0) ^ t ≤ 1 := pow_ratio_le_one ri r0 t hri_pos hr0_pos hri_lt_r0
  have hci_div_nonneg : 0 ≤ c i / c 0 := div_nonneg hci_nonneg (le_of_lt hc0_pos)
  have hmul : (c i / c 0) * (ri / r0) ^ t ≤ (c i / c 0) * 1 :=
    mul_le_mul_of_nonneg_left hq_pow_le hci_div_nonneg
  simpa [mul_one] using hmul

theorem modeRatio_step_lt (c r : ℕ → ℝ) (i t : ℕ)
    (hci_pos : 0 < c i) (hc0_pos : 0 < c 0)
    (hri_pos : 0 < ri) (hr0_pos : 0 < r0) (hri_lt_r0 : ri < r0)
    (hr_eq : r i = ri) (hr0_eq : r 0 = r0) :
    modeRatio c r i (t + 1) < modeRatio c r i t := by
  rw [modeRatio_eq_div_pow c r i (t + 1) (by simpa [hr0_eq] using ne_of_gt hr0_pos)]
  rw [modeRatio_eq_div_pow c r i t (by simpa [hr0_eq] using ne_of_gt hr0_pos)]
  rw [hr_eq, hr0_eq]
  have hq_lt : (ri / r0) ^ (t + 1) < (ri / r0) ^ t :=
    pow_ratio_succ_lt_self ri r0 t hri_pos hr0_pos hri_lt_r0
  have hci_div_pos : 0 < c i / c 0 := div_pos hci_pos hc0_pos
  exact mul_lt_mul_of_pos_left hq_lt hci_div_pos

theorem excitedResidueRatio_le_initial_sum (c r : ℕ → ℝ) (N t : ℕ)
    (hc_nonneg : ∀ i < N, 0 ≤ c i) (hc0_pos : 0 < c 0)
    (hr_pos : ∀ i < N, 0 < r i) (hr0_pos : 0 < r 0)
    (hr_lt_r0 : ∀ i < N, r i < r 0) :
    excitedResidueRatio c r N t ≤ ∑ i ∈ (Finset.range N).erase 0, (c i / c 0) := by
  dsimp [excitedResidueRatio]
  rw [Finset.sum_div]
  refine Finset.sum_le_sum ?_
  intro i hi
  have hi_range : i ∈ Finset.range N := Finset.mem_of_mem_erase hi
  have hi_lt : i < N := Finset.mem_range.mp hi_range
  have hq_pow_le : (r i / r 0) ^ t ≤ 1 :=
    pow_ratio_le_one (r i) (r 0) t (hr_pos i hi_lt) hr0_pos (hr_lt_r0 i hi_lt)
  have hci_div_nonneg : 0 ≤ c i / c 0 := div_nonneg (hc_nonneg i hi_lt) (le_of_lt hc0_pos)
  have hmul : (c i / c 0) * (r i / r 0) ^ t ≤ (c i / c 0) * 1 :=
    mul_le_mul_of_nonneg_left hq_pow_le hci_div_nonneg
  have hrew : (c i * r i ^ t) / (c 0 * r 0 ^ t) = (c i / c 0) * (r i / r 0) ^ t := by
    have hr0_pow : r 0 ^ t ≠ 0 := pow_ne_zero t (ne_of_gt hr0_pos)
    rw [div_pow, div_mul_div_comm]
  rw [hrew]
  simpa [mul_one] using hmul

end YangMillsCocienteModosExcitados
