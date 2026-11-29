# Arquitectura y Alcance — Bloque Yang-Mills

## 1. Propósito del laboratorio
Laboratorio de exploración numérica en Python y verificación formal en Lean 4 sobre modelos discretos, de red, espectros de $N$ modos finitos, cocientes/residuos de modos excitados y cotas geométricas de convergencia asintótica frente a un modo dominante de menor brecha.

## 2. Alcance y separación respecto al problema abierto
* **Lo que este laboratorio verifica:** propiedades algebraicas y analíticas elementales en Lean 4 (`sorry=0`), puentes entre brecha $\Delta$ y tasa $r = e^{-a\Delta}$, decrecimiento paso a paso, envolventes por el modo de menor brecha, comportamiento de cocientes/residuos excitados y cotas geométricas de convergencia asintótica, contrastados numéricamente en Python con salidas JSON en `docs/`.
* **Lo que NO resuelve:** el problema abierto de Yang-Mills y la existencia de brecha de masa en $\mathbb{R}^4$ (construcción rigurosa de la teoría cuántica de campos en 4D con grupo de gauge compacto simple y demostración de $\Delta > 0$ en el límite continuo y de volumen infinito). Ese límite se mantiene explícitamente aislado en `lean_templates/rigorous_yang_mills.lean` mediante `yang_mills_universal_open_problem`.

## 3. Módulos formales y scripts asociados
* **Base y brecha:** `rigorous_yang_mills.lean`, `yang_mills.lean`, `yang_mills_mass_gap.lean`, `yang_mills_mass_gap_positivity.lean`.
* **Puentes y plaqueta:** `yang_mills_puente.lean`, `yang_mills_puente_brecha_r.lean`, `yang_mills_puente_enlace.lean`, `yang_mills_plaqueta_gauge.lean`, `yang_mills_plaqueta_correlacion.lean`.
* **Dos niveles, $N$ términos, cocientes y convergencia asintótica:** `yang_mills_dos_niveles.lean`, `yang_mills_dos_terminos_decaimiento.lean`, `yang_mills_dominancia_brecha.lean`, `yang_mills_n_terminos_dominancia.lean`, `yang_mills_cociente_modos_excitados.lean`, `yang_mills_convergencia_asintotica.lean`.
* **Simulación numérica y artefactos:** `scripts/simular_cociente_modos_excitados.py`, `scripts/simular_convergencia_asintotica.py`, `docs/convergencia_asintotica_ym.json`.
### Modulos Lean recientes (brecha, cluster, escala y estructura espectral)

* `lean_templates/yang_mills_brecha_cluster.lean`: correlacion conectada y monotonia decreciente de cotas exponenciales al crecer la separacion.
* `lean_templates/yang_mills_escala_continuo.lean`: monotonia de sumas sobre subconjuntos finitos de modos y del tiempo euclideo frente a los pasos discretos.
* `lean_templates/yang_mills_estructura_espectral.lean`: estructura `SpectralClusterModel` con brecha positiva, tasa `r = Real.exp (-(a * Δ))`, decaimiento acotado y ejemplo concreto `sampleModel`.

### Scripts y salidas JSON recientes

* `scripts/simular_brecha_cluster.py` -> `docs/brecha_cluster_ym.json`: decaimiento de correlacion conectada y cota exponencial segun brecha `Δ` y separacion `d`.
* `scripts/simular_escala_continuo.py` -> `docs/escala_continuo_ym.json`: refinamiento del paso `a` a tiempo euclideo fijo y escalado del numero de modos `N`.
* `scripts/analizar_brecha_cota_ym.py` -> `docs/brecha_cota_delta1_ym.json`: estadisticos (`min`, `max`, `promedio`) de `dt` y `dtau` por valor de `Δ_1`.
