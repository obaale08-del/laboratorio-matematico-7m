# Arquitectura y Alcance — Laboratorio Matemático Yang-Mills

## 1. Principio de separación estricta
Este entorno separa en capas auditables:
- **Simulación numérica (`scripts/`):** evaluación de fórmulas, series de decaimiento y comparaciones paramétricas en JSON/JSONL.
- **Verificación formal (`lean_templates/`):** demostraciones comprobadas por el kernel de Lean 4 (`lake env lean`) con `0` `sorry`.
- **Auditoría (`scripts/auditar_lean_ym.py` y `#print axioms`):** trazabilidad de declaraciones, `sorry` y dependencias axiomáticas.

## 2. Estado de dependencias axiomáticas
- **Módulos con base estándar (`[propext, Classical.choice, Quot.sound]`):** `yang_mills.lean`, `yang_mills_dos_niveles.lean`, `yang_mills_mass_gap.lean`, `yang_mills_mass_gap_positivity.lean`, `yang_mills_puente.lean` y `yang_mills_puente_enlace.lean`.
- **Módulo con axioma postulado (`yang_mills_universal_open_problem`):** `rigorous_yang_mills.lean`, donde se encapsula el enunciado abierto universal sin tratarlo como teorema demostrado.

## 3. Alcance frente al problema de Yang-Mills en 4D
Los resultados actuales cubren desigualdades reales, orden espectral abstracto, decaimiento discreto $C(t) = c_1 r^t$ y comparaciones entre brechas/tasas. No constituyen una prueba constructiva de existencia ni de brecha de masa $\Delta > 0$ para una teoría cuántica de Yang-Mills en $\mathbb{R}^4$ con grupo compacto simple no abeliano.
