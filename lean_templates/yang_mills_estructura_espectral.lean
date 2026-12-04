import Mathlib

namespace YangMillsEstructuraEspectral

structure SpectralClusterModel where
  a : ℝ
  Δ : ℝ
  C : ℝ
  r : ℝ
  corrAt : ℕ → ℝ
  ha_pos : 0 < a
  hΔ_pos : 0 < Δ
  hC_nonneg : 0 ≤ C
  hr_eq : r = Real.exp (-(a * Δ))
  hdecay : ∀ d : ℕ, |corrAt d| ≤ C * r ^ d

theorem r_pos (m : SpectralClusterModel) : 0 < m.r := by
  rw [m.hr_eq]
  exact Real.exp_pos _

theorem r_nonneg (m : SpectralClusterModel) : 0 ≤ m.r :=
  le_of_lt (r_pos m)

theorem r_lt_one (m : SpectralClusterModel) : m.r < 1 := by
  rw [m.hr_eq, Real.exp_lt_one_iff]
  have hprod_pos : 0 < m.a * m.Δ := mul_pos m.ha_pos m.hΔ_pos
  exact neg_lt_zero.mpr hprod_pos

theorem r_le_one (m : SpectralClusterModel) : m.r ≤ 1 :=
  le_of_lt (r_lt_one m)

theorem pow_le_pow_right_of_r_le_one (m : SpectralClusterModel)
    {d1 d2 : ℕ} (hd : d1 ≤ d2) :
    m.r ^ d2 ≤ m.r ^ d1 := by
  induction hd with
  | refl => exact le_rfl
  | @step k _ ih =>
    have hstep : m.r ^ (k + 1) ≤ m.r ^ k := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg (r_nonneg m) k) (r_le_one m)
    exact le_trans hstep ih

theorem corrAt_le_bound (m : SpectralClusterModel) (d : ℕ) :
    m.corrAt d ≤ m.C * m.r ^ d :=
  le_trans (le_abs_self _) (m.hdecay d)

theorem bound_monotone_in_separation (m : SpectralClusterModel)
    {d1 d2 : ℕ} (hd : d1 ≤ d2) :
    m.C * m.r ^ d2 ≤ m.C * m.r ^ d1 :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right_of_r_le_one m hd) m.hC_nonneg

theorem corrAt_le_earlier_separation_bound (m : SpectralClusterModel)
    {d1 d2 : ℕ} (hd : d1 ≤ d2) :
    m.corrAt d2 ≤ m.C * m.r ^ d1 :=
  le_trans (corrAt_le_bound m d2) (bound_monotone_in_separation m hd)

theorem corrAt_le_eps_of_earlier_bound (m : SpectralClusterModel) {d0 d : ℕ} {eps : ℝ}
    (hd : d0 ≤ d) (hbound_eps : m.C * m.r ^ d0 ≤ eps) :
    m.corrAt d ≤ eps :=
  le_trans (corrAt_le_earlier_separation_bound m hd) hbound_eps

theorem shifted_bound_factorization (m : SpectralClusterModel) (d1 k : ℕ) :
    m.C * m.r ^ (d1 + k) ≤ m.C * m.r ^ d1 * m.r ^ k := by
  rw [pow_add, ← mul_assoc]

theorem bound_shifted_le_eps_of_le_one (m : SpectralClusterModel)
    (d1 k : ℕ) {eps : ℝ}
    (hbound_eps : m.C * m.r ^ d1 ≤ eps) (hr_le_one : m.r ≤ 1) :
    m.C * m.r ^ (d1 + k) ≤ eps := by
  have hpow_nonneg : 0 ≤ m.r ^ k := pow_nonneg (r_nonneg m) k
  have hrk_le_one : m.r ^ k ≤ 1 := pow_le_one₀ (r_nonneg m) hr_le_one
  have hbase_nonneg : 0 ≤ m.C * m.r ^ d1 :=
    mul_nonneg m.hC_nonneg (pow_nonneg (r_nonneg m) d1)
  have hmul_le_base : m.C * m.r ^ d1 * m.r ^ k ≤ m.C * m.r ^ d1 := by
    calc
      m.C * m.r ^ d1 * m.r ^ k
          ≤ m.C * m.r ^ d1 * 1 := mul_le_mul_of_nonneg_left hrk_le_one hbase_nonneg
      _ = m.C * m.r ^ d1 := mul_one _
  exact le_trans
    (le_trans (shifted_bound_factorization m d1 k) hmul_le_base)
    hbound_eps

theorem corrAt_shifted_le_eps_of_le_one (m : SpectralClusterModel)
    (d1 k : ℕ) {eps : ℝ}
    (hbound_eps : m.C * m.r ^ d1 ≤ eps) (hr_le_one : m.r ≤ 1) :
    m.corrAt (d1 + k) ≤ eps :=
  le_trans
    (corrAt_le_bound m (d1 + k))
    (bound_shifted_le_eps_of_le_one m d1 k hbound_eps hr_le_one)

theorem corrAt_shifted_by_factor (m : SpectralClusterModel) (d1 k : ℕ) :
    m.corrAt (d1 + k) ≤ m.C * m.r ^ d1 * m.r ^ k :=
  le_trans (corrAt_le_bound m (d1 + k)) (shifted_bound_factorization m d1 k)

theorem corrAt_shifted_by_factor_comm (m : SpectralClusterModel) (d1 k : ℕ) :
    m.corrAt (d1 + k) ≤ m.C * m.r ^ k * m.r ^ d1 := by
  have h : m.corrAt (d1 + k) ≤ m.C * m.r ^ d1 * m.r ^ k :=
    corrAt_shifted_by_factor m d1 k
  rw [mul_right_comm] at h
  exact h

theorem corrAt_shifted_le_eps_of_min_bound (m : SpectralClusterModel)
    {d_min d1 : ℕ} (k : ℕ) {eps : ℝ}
    (hd_min : d_min ≤ d1) (hbound_eps : m.C * m.r ^ d_min ≤ eps) :
    m.corrAt (d1 + k) ≤ eps := by
  have hd_total : d_min ≤ d1 + k := Nat.le_trans hd_min (Nat.le_add_right d1 k)
  exact corrAt_le_eps_of_earlier_bound m hd_total hbound_eps

theorem exp_decay_rate_monotone_in_gap {a Δ1 Δ2 : ℝ}
    (ha_pos : 0 < a) (hΔ : Δ1 ≤ Δ2) :
    Real.exp (-(a * Δ2)) ≤ Real.exp (-(a * Δ1)) := by
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  exact mul_le_mul_of_nonneg_left hΔ (le_of_lt ha_pos)

theorem exp_bound_monotone_in_gap {a C Δ1 Δ2 : ℝ} (d : ℕ)
    (ha_pos : 0 < a) (hC_nonneg : 0 ≤ C) (hΔ : Δ1 ≤ Δ2) :
    C * Real.exp (-(a * Δ2)) ^ d ≤ C * Real.exp (-(a * Δ1)) ^ d := by
  have hr_nonneg : 0 ≤ Real.exp (-(a * Δ2)) := le_of_lt (Real.exp_pos _)
  have hr_le : Real.exp (-(a * Δ2)) ≤ Real.exp (-(a * Δ1)) :=
    exp_decay_rate_monotone_in_gap ha_pos hΔ
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_nonneg hr_le d) hC_nonneg

noncomputable def sampleModel : SpectralClusterModel where
  a := 1 / 2
  Δ := 1 / 2
  C := 4 / 5
  r := Real.exp (-(1 / 4))
  corrAt := fun d => (1 / 2 : ℝ) * ((4 / 5 : ℝ) * Real.exp (-(1 / 4)) ^ d)
  ha_pos := by norm_num
  hΔ_pos := by norm_num
  hC_nonneg := by norm_num
  hr_eq := by
    have hmul : (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 := by norm_num
    rw [hmul]
  hdecay := by
    intro d
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ((4 / 5 : ℝ) * Real.exp (-(1 / 4)) ^ d) := by
      positivity
    rw [abs_of_nonneg hnonneg]
    have hbound_nonneg : 0 ≤ (4 / 5 : ℝ) * Real.exp (-(1 / 4)) ^ d := by
      positivity
    have hhalf : (1 / 2 : ℝ) ≤ 1 := by norm_num
    calc
      (1 / 2 : ℝ) * ((4 / 5 : ℝ) * Real.exp (-(1 / 4)) ^ d)
          ≤ 1 * ((4 / 5 : ℝ) * Real.exp (-(1 / 4)) ^ d) :=
            mul_le_mul_of_nonneg_right hhalf hbound_nonneg
      _ = (4 / 5 : ℝ) * Real.exp (-(1 / 4)) ^ d := one_mul _

theorem sampleModel_corrAt_eight_le :
    sampleModel.corrAt 8 ≤ (4 / 5 : ℝ) * Real.exp (-(1 / 4 : ℝ)) ^ 2 :=
  corrAt_le_earlier_separation_bound sampleModel (by norm_num : (2 : ℕ) ≤ 8)

end YangMillsEstructuraEspectral
