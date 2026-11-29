# Arquitectura y Alcance — Bloque Yang-Mills

## 1. Propósito del laboratorio
Laboratorio de exploración numérica en Python y verificación formal en Lean 4 sobre modelos discretos, de red, espectros de $N$ modos finitos y cocientes/residuos de modos excitados frente a un modo dominante de menor brecha.

## 2. Alcance y separación respecto al problema abierto
* **Lo que este laboratorio verifica:** propiedades algebraicas y analíticas elementales en Lean 4 (`sorry=0`), puentes entre brecha $\Delta$ y tasa $r = e^{-a\Delta}$, decrecimiento paso a paso, envolventes por el modo de menor brecha y comportamiento de cocientes/residuos excitados, contrastados numéricamente en Python con salidas JSON en `docs/`.
* **Lo que NO resuelve:** el problema abierto de Yang-Mills y la existencia de brecha de masa en $\mathbb{R}^4$ (construcción rigurosa de la teoría cuántica de campos en 4D con grupo de gauge compacto simple y demostración de $\Delta > 0$ en el límite continuo y de volumen infinito). Ese límite se mantiene explícitamente aislado en `lean_templates/rigorous_yang_mills.lean` mediante `yang_mills_universal_open_problem`.

## 3. Módulos formales y scripts asociados
* **Base y brecha:** `rigorous_yang_mills.lean`, `yang_mills.lean`, `yang_mills_mass_gap.lean`, `yang_mills_mass_gap_positivity.lean`.
* **Puentes y plaqueta:** `yang_mills_puente.lean`, `yang_mills_puente_brecha_r.lean`, `yang_mills_puente_enlace.lean`, `yang_mills_plaqueta_gauge.lean`, `yang_mills_plaqueta_correlacion.lean`.
* **Dos niveles, $N$ términos y cocientes de modos excitados:** `yang_mills_dos_niveles.lean`, `yang_mills_dos_terminos_decaimiento.lean`, `yang_mills_dominancia_brecha.lean`, `yang_mills_n_terminos_dominancia.lean`, `yang_mills_cociente_modos_excitados.lean`.
