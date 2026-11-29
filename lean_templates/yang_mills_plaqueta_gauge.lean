import Mathlib

namespace YangMillsPlaquetaGauge

-- Plaqueta de 4 enlaces (0->1->2->3->0) sobre un grupo G y transformaciones
-- gauge locales g0, g1, g2, g3 en los 4 vertices.

section GroupGauge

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

theorem trace_invariant_under_gauge (tr : G → ℝ)
    (htr_conj : ∀ g x : G, tr (g * x * g⁻¹) = tr x)
    (g0 g1 g2 g3 U01 U12 U23 U30 : G) :
    tr (plaquetteGaugeTransform g0 g1 g2 g3 U01 U12 U23 U30) =
      tr (U01 * U12 * U23 * U30) := by
  rw [plaquette_conjugacy]
  exact htr_conj g0 (U01 * U12 * U23 * U30)

end GroupGauge

end YangMillsPlaquetaGauge
