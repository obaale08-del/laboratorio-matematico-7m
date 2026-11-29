import Mathlib

namespace YangMillsDosNiveles

-- Núcleo de orden y brecha espectral (sin depender de módulos analíticos no cacheados):
-- Si E1 - E0 > 0, entonces E0 < E1; y si un operador de transferencia respeta
-- la ordenación inversa respecto a la energía (0 < a -> E0 < E1 -> lam E1 < lam E0),
-- la primera excitación tiene autovalor estrictamente menor que el vacío.

theorem spectral_gap_pos_iff (E0 E1 : ℝ) :
    0 < E1 - E0 ↔ E0 < E1 := by
  constructor <;> intro h <;> linarith

theorem transfer_order_from_monotone (lam : ℝ → ℝ) (E0 E1 : ℝ)
    (hmono : ∀ x y : ℝ, x < y → lam y < lam x)
    (hgap : 0 < E1 - E0) :
    lam E1 < lam E0 := by
  exact hmono E0 E1 ((spectral_gap_pos_iff E0 E1).mp hgap)

end YangMillsDosNiveles
