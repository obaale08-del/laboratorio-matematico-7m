import Mathlib

namespace YangMillsPlaquetaCorrelacion

-- Conexión formal entre un observable gauge-invariante de plaqueta,
-- su amplitud y el decaimiento discreto de una serie temporal c1 * r ^ t.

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

section PlaquetaObservable

variable {G : Type*} [Group G]

def linkGaugeTransform (ga U gb : G) : G :=
  ga * U * gb⁻¹

def plaquetteGaugeTransform (g0 g1 g2 g3 U01 U12 U23 U30 : G) : G :=
  linkGaugeTransform g0 U01 g1 *
  linkGaugeTransform g1 U12 g2 *
  linkGaugeTransform g2 U23 g3 *
  linkGaugeTransform g3 U30 g0

theorem plaquette_conjugacy (g0 g1 g2 g3 U01 U12 U23 U30 : G) :
    plaquetteGaugeTransform g0 g1 g2 g3 U01 U12 U23 U30 =
      g0 * (U01 * U12 * U23 * U30) * g0⁻¹ := by
  dsimp [plaquetteGaugeTransform, linkGaugeTransform]
  calc
    (g0 * U01 * g1⁻¹) * (g1 * U12 * g2⁻¹) * (g2 * U23 * g3⁻¹) * (g3 * U30 * g0⁻¹)
        = g0 * (U01 * (g1⁻¹ * g1) * U12 * (g2⁻¹ * g2) * U23 * (g3⁻¹ * g3) * U30) * g0⁻¹ := by
          simp only [mul_assoc]
    _ = g0 * (U01 * 1 * U12 * 1 * U23 * 1 * U30) * g0⁻¹ := by
          simp only [inv_mul_cancel]
    _ = g0 * (U01 * U12 * U23 * U30) * g0⁻¹ := by
          simp only [mul_one]

theorem obs_invariant_under_gauge (obs : G → ℝ)
    (hobs_conj : ∀ g x : G, obs (g * x * g⁻¹) = obs x)
    (g0 g1 g2 g3 U01 U12 U23 U30 : G) :
    obs (plaquetteGaugeTransform g0 g1 g2 g3 U01 U12 U23 U30) =
      obs (U01 * U12 * U23 * U30) := by
  rw [plaquette_conjugacy]
  exact hobs_conj g0 (U01 * U12 * U23 * U30)

theorem gauge_obs_decay_step_lt (obs : G → ℝ)
    (hobs_conj : ∀ g x : G, obs (g * x * g⁻¹) = obs x)
    (g0 g1 g2 g3 U01 U12 U23 U30 : G)
    (r : ℝ) (t : ℕ)
    (hobs_pos : 0 < obs (U01 * U12 * U23 * U30))
    (hr_pos : 0 < r) (hr_lt : r < 1) :
    corr (obs (plaquetteGaugeTransform g0 g1 g2 g3 U01 U12 U23 U30)) r (t + 1) <
      corr (obs (plaquetteGaugeTransform g0 g1 g2 g3 U01 U12 U23 U30)) r t := by
  have h_eq : obs (plaquetteGaugeTransform g0 g1 g2 g3 U01 U12 U23 U30) =
      obs (U01 * U12 * U23 * U30) :=
    obs_invariant_under_gauge obs hobs_conj g0 g1 g2 g3 U01 U12 U23 U30
  have hc1_pos : 0 < obs (plaquetteGaugeTransform g0 g1 g2 g3 U01 U12 U23 U30) := by
    rw [h_eq]
    exact hobs_pos
  exact corr_step_lt (obs (plaquetteGaugeTransform g0 g1 g2 g3 U01 U12 U23 U30)) r t
    hc1_pos hr_pos hr_lt

end PlaquetaObservable

end YangMillsPlaquetaCorrelacion
