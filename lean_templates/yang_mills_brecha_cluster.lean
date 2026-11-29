import Mathlib

namespace YangMillsBrechaCluster

def connectedCorrelator (corrAB vacA vacB : ℝ) : ℝ :=
  corrAB - vacA * vacB

theorem pow_nonneg_of_nonneg (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    0 ≤ r ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    exact mul_nonneg ih hr

theorem pow_le_pow_right_of_le_one (r : ℝ) (hr_nonneg : 0 ≤ r) (hr_le_one : r ≤ 1)
    {d1 d2 : ℕ} (hd : d1 ≤ d2) :
    r ^ d2 ≤ r ^ d1 := by
  induction hd with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hstep : r ^ (m + 1) ≤ r ^ m := by
      rw [pow_succ, one_mul]
      exact mul_le_of_le_one_left (pow_nonneg_of_nonneg r hr_nonneg m) hr_le_one
    exact le_trans hstep ih

theorem cluster_bound_monotone_in_separation (C r : ℝ)
    (hC_nonneg : 0 ≤ C) (hr_nonneg : 0 ≤ r) (hr_le_one : r ≤ 1)
    {d1 d2 : ℕ} (hd : d1 ≤ d2) :
    C * r ^ d2 ≤ C * r ^ d1 := by
  have hpow : r ^ d2 ≤ r ^ d1 :=
    pow_le_pow_right_of_le_one r hr_nonneg hr_le_one hd
  exact mul_le_mul_of_nonneg_left hpow hC_nonneg

theorem connectedCorrelator_bounded_by_decay (corrAB vacA vacB C r : ℝ) (d : ℕ)
    (habs : |connectedCorrelator corrAB vacA vacB| ≤ C * r ^ d) :
    connectedCorrelator corrAB vacA vacB ≤ C * r ^ d :=
  le_trans (le_abs_self _) habs

end YangMillsBrechaCluster
