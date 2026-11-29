import Mathlib

namespace YangMillsNTerminosDominancia

-- Suma finita de N terminos de decaimiento discreto:
-- corrN c r N t = sum_{i in range N} (c i * r i ^ t).
-- El indice 0 representa el modo de menor brecha (mayor tasa r 0 > r i para i < N).

noncomputable def corrN (c r : ℕ → ℝ) (N t : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, (c i * r i ^ t)

theorem term_step_lt (ci ri : ℝ) (t : ℕ)
    (hci : 0 < ci) (hri_pos : 0 < ri) (hri_lt : ri < 1) :
    ci * ri ^ (t + 1) < ci * ri ^ t := by
  have hpow_pos : 0 < ri ^ t := pow_pos hri_pos t
  have hmul_r : ri ^ t * ri < ri ^ t * 1 := mul_lt_mul_of_pos_left hri_lt hpow_pos
  have hstep : ri ^ (t + 1) < ri ^ t := by
    simpa [pow_succ, mul_one] using hmul_r
  exact mul_lt_mul_of_pos_left hstep hci

theorem corrN_step_lt (c r : ℕ → ℝ) (N t : ℕ)
    (hN_pos : 0 < N)
    (hc_pos : ∀ i < N, 0 < c i)
    (hr_pos : ∀ i < N, 0 < r i)
    (hr_lt : ∀ i < N, r i < 1) :
    corrN c r N (t + 1) < corrN c r N t := by
  dsimp [corrN]
  have h0_lt : 0 < N := hN_pos
  have h0_mem : 0 ∈ Finset.range N := Finset.mem_range.mpr h0_lt
  refine Finset.sum_lt_sum ?_ ?_
  · intro i hi
    have hi_lt : i < N := Finset.mem_range.mp hi
    exact le_of_lt (term_step_lt (c i) (r i) t (hc_pos i hi_lt) (hr_pos i hi_lt) (hr_lt i hi_lt))
  · exact ⟨0, h0_mem, term_step_lt (c 0) (r 0) t (hc_pos 0 h0_lt) (hr_pos 0 h0_lt) (hr_lt 0 h0_lt)⟩

theorem pow_le_of_lt_pos (ri r0 : ℝ) (t : ℕ)
    (hri_pos : 0 < ri) (hri_lt_r0 : ri < r0) :
    ri ^ t ≤ r0 ^ t := by
  induction t with
  | zero =>
    simp
  | succ k ih =>
    have hr0_pos : 0 < r0 := lt_trans hri_pos hri_lt_r0
    have hk1 : ri ^ k * ri ≤ r0 ^ k * ri :=
      mul_le_mul_of_nonneg_right ih (le_of_lt hri_pos)
    have hk2 : r0 ^ k * ri ≤ r0 ^ k * r0 :=
      mul_le_mul_of_nonneg_left (le_of_lt hri_lt_r0) (pow_nonneg (le_of_lt hr0_pos) k)
    have htrans : ri ^ k * ri ≤ r0 ^ k * r0 := le_trans hk1 hk2
    simpa [pow_succ] using htrans

theorem pow_lt_succ_of_lt_pos (ri r0 : ℝ) (k : ℕ)
    (hri_pos : 0 < ri) (hri_lt_r0 : ri < r0) :
    ri ^ (k + 1) < r0 ^ (k + 1) := by
  have hr0_pos : 0 < r0 := lt_trans hri_pos hri_lt_r0
  have hpow_le : ri ^ k ≤ r0 ^ k := pow_le_of_lt_pos ri r0 k hri_pos hri_lt_r0
  have hk1 : ri ^ k * ri ≤ r0 ^ k * ri :=
    mul_le_mul_of_nonneg_right hpow_le (le_of_lt hri_pos)
  have hk2 : r0 ^ k * ri < r0 ^ k * r0 :=
    mul_lt_mul_of_pos_left hri_lt_r0 (pow_pos hr0_pos k)
  have htrans : ri ^ k * ri < r0 ^ k * r0 := lt_of_le_of_lt hk1 hk2
  simpa [pow_succ] using htrans

theorem corrN_le_envelope (c r : ℕ → ℝ) (N t : ℕ)
    (hc_nonneg : ∀ i < N, 0 ≤ c i)
    (hr_pos : ∀ i < N, 0 < r i)
    (hr_lt_r0 : ∀ i < N, r i < r 0) :
    corrN c r N t ≤ (∑ i ∈ Finset.range N, c i) * r 0 ^ t := by
  dsimp [corrN]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro i hi
  have hi_lt : i < N := Finset.mem_range.mp hi
  have hpow : r i ^ t ≤ r 0 ^ t :=
    pow_le_of_lt_pos (r i) (r 0) t (hr_pos i hi_lt) (hr_lt_r0 i hi_lt)
  exact mul_le_mul_of_nonneg_left hpow (hc_nonneg i hi_lt)

theorem corrN_lt_envelope_succ (c r : ℕ → ℝ) (N k j : ℕ)
    (hj_lt : j < N)
    (hcj_pos : 0 < c j)
    (hc_nonneg : ∀ i < N, 0 ≤ c i)
    (hr_pos : ∀ i < N, 0 < r i)
    (hr_lt_r0 : ∀ i < N, r i < r 0) :
    corrN c r N (k + 1) < (∑ i ∈ Finset.range N, c i) * r 0 ^ (k + 1) := by
  dsimp [corrN]
  rw [Finset.sum_mul]
  have hj_mem : j ∈ Finset.range N := Finset.mem_range.mpr hj_lt
  refine Finset.sum_lt_sum ?_ ?_
  · intro i hi
    have hi_lt : i < N := Finset.mem_range.mp hi
    have hpow : r i ^ (k + 1) ≤ r 0 ^ (k + 1) :=
      pow_le_of_lt_pos (r i) (r 0) (k + 1) (hr_pos i hi_lt) (hr_lt_r0 i hi_lt)
    exact mul_le_mul_of_nonneg_left hpow (hc_nonneg i hi_lt)
  · have hpow_lt : r j ^ (k + 1) < r 0 ^ (k + 1) :=
      pow_lt_succ_of_lt_pos (r j) (r 0) k (hr_pos j hj_lt) (hr_lt_r0 j hj_lt)
    exact ⟨j, hj_mem, mul_lt_mul_of_pos_left hpow_lt hcj_pos⟩

end YangMillsNTerminosDominancia
