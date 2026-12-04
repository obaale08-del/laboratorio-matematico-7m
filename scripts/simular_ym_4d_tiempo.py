import json
import math
from pathlib import Path

PHI = (1.0 + math.sqrt(5.0)) / 2.0


def temperatura_en_tiempo(t: float, temp_inicial: float = 1.2, temp_eq: float = 0.6, enfriamiento: float = 0.18) -> float:
    """Temperatura efectiva `T(t) > 0` partiendo de `temp_inicial` hacia `temp_eq`."""
    t_val = temp_eq + (temp_inicial - temp_eq) * math.exp(-enfriamiento * t)
    return max(t_val, 1e-6)


def pesos_4d_en_tiempo(t: float, temp_t: float, escala: float = PHI) -> list[float]:
    """Pesos de las 4 dimensiones modulados por tiempo `t`, temperatura `T(t)` y escala."""
    factor_termico = 1.0 / (1.0 + 0.10 * temp_t)
    return [
        (1.0 / (1.0 + 0.08 * t)) * (0.85 + 0.15 * factor_termico),
        (1.0 / escala) * (1.0 + 0.12 * math.cos(t) * factor_termico),
        (1.0 / (escala ** 2)) * (1.0 + 0.12 * math.sin(t) * factor_termico),
        (1.0 / (escala ** 3)) * (1.0 + 0.08 * math.cos(0.5 * t) * factor_termico),
    ]


def acoplamiento_simultaneo_4d(t: float, temp_t: float, pesos: list[float]) -> float:
    """Acoplamiento simultáneo de las 4 dimensiones ponderado por la temperatura `T(t)`."""
    w0, w1, w2, w3 = pesos
    escala_termica = min(1.5, 0.6 + 0.5 * temp_t)
    return escala_termica * (
        0.18 * w0 * math.sin(1.1 * t)
        + 0.14 * w1 * math.cos(0.8 * t)
        + 0.10 * w2 * math.sin(1.4 * t)
        + 0.08 * w3 * math.cos(0.6 * t)
    )


def simular_evolucion_4d(
    pasos: int = 32,
    dt: float = 0.25,
    brecha_inicial: float = 0.45,
    brecha_asintotica: float = 0.24,
    brecha_min: float = 0.15,
    tasa_relajacion: float = 0.20,
    temp_inicial: float = 1.2,
    temp_eq: float = 0.6,
    tasa_enfriamiento: float = 0.18,
    amplitud: float = 1.0,
    escala_factor: float = PHI,
):
    trayectoria = []
    brecha_min_observada = float("inf")
    punto_estrechamiento = None
    margen_minimo = float("inf")
    pasos_truncados = 0

    for n in range(pasos + 1):
        t = n * dt
        temp_t = temperatura_en_tiempo(t, temp_inicial, temp_eq, tasa_enfriamiento)
        beta_t = 1.0 / temp_t
        pesos = pesos_4d_en_tiempo(t, temp_t, escala_factor)
        norma_4d = math.sqrt(sum(p * p for p in pesos))
        acople_4d = acoplamiento_simultaneo_4d(t, temp_t, pesos)

        tasa_ef = tasa_relajacion * (0.7 + 0.4 * temp_t)
        relajacion_t = brecha_asintotica + (brecha_inicial - brecha_asintotica) * math.exp(-tasa_ef * t)
        brecha_bruta = relajacion_t + acople_4d
        brecha_t = max(brecha_min, brecha_bruta)
        if brecha_bruta < brecha_min:
            pasos_truncados += 1
        margen = brecha_t - brecha_min

        cota_correlador_min = amplitud * math.exp(-brecha_min * t)
        cota_correlador_din = amplitud * math.exp(-brecha_t * t)

        if brecha_t < brecha_min_observada:
            brecha_min_observada = brecha_t
            punto_estrechamiento = {
                "paso": n,
                "t": round(t, 4),
                "temperatura_t": round(temp_t, 6),
                "beta_t": round(beta_t, 6),
                "norma_4d": round(norma_4d, 6),
                "acople_4d": round(acople_4d, 6),
                "brecha_bruta": round(brecha_bruta, 6),
                "brecha_t": round(brecha_t, 6),
                "margen_sobre_min": round(margen, 6),
            }

        if margen < margen_minimo:
            margen_minimo = margen

        trayectoria.append({
            "paso": n,
            "t": round(t, 4),
            "temperatura_t": round(temp_t, 6),
            "beta_t": round(beta_t, 6),
            "norma_4d": round(norma_4d, 6),
            "pesos_4d": [round(p, 6) for p in pesos],
            "relajacion_t": round(relajacion_t, 6),
            "acople_4d": round(acople_4d, 6),
            "brecha_bruta": round(brecha_bruta, 6),
            "brecha_t": round(brecha_t, 6),
            "margen_sobre_min": round(margen, 6),
            "cota_correlador_min": round(cota_correlador_min, 8),
            "cota_correlador_din": round(cota_correlador_din, 8),
        })

    return {
        "parametros": {
            "pasos": pasos,
            "dt": dt,
            "brecha_inicial": brecha_inicial,
            "brecha_asintotica": brecha_asintotica,
            "brecha_min": brecha_min,
            "tasa_relajacion": tasa_relajacion,
            "temp_inicial": temp_inicial,
            "temp_eq": temp_eq,
            "tasa_enfriamiento": tasa_enfriamiento,
            "amplitud": amplitud,
            "escala_factor": round(escala_factor, 8),
            "phi": round(PHI, 8),
        },
        "resumen": {
            "temp_inicial": trayectoria[0]["temperatura_t"],
            "temp_final": trayectoria[-1]["temperatura_t"],
            "brecha_min_observada": round(brecha_min_observada, 6),
            "margen_minimo_sobre_brecha_min": round(margen_minimo, 6),
            "pasos_bajo_umbral_bruto": pasos_truncados,
            "punto_estrechamiento_maximo": punto_estrechamiento,
            "brecha_final": trayectoria[-1]["brecha_t"],
            "cota_correlador_min_final": trayectoria[-1]["cota_correlador_min"],
            "cota_correlador_din_final": trayectoria[-1]["cota_correlador_din"],
        },
        "trayectoria": trayectoria,
    }


def comparar_escalas():
    res_aurea = simular_evolucion_4d(escala_factor=PHI)
    res_uniforme = simular_evolucion_4d(escala_factor=1.0)

    diff_brecha_final = round(
        res_aurea["resumen"]["brecha_final"] - res_uniforme["resumen"]["brecha_final"], 6
    )
    diff_cota_din_final = round(
        res_aurea["resumen"]["cota_correlador_din_final"] - res_uniforme["resumen"]["cota_correlador_din_final"], 8
    )

    return {
        "escala_aurea_phi": res_aurea,
        "escala_uniforme_1": res_uniforme,
        "comparativa": {
            "temp_inicial": res_aurea["resumen"]["temp_inicial"],
            "temp_final": res_aurea["resumen"]["temp_final"],
            "brecha_min_aurea": res_aurea["resumen"]["brecha_min_observada"],
            "brecha_min_uniforme": res_uniforme["resumen"]["brecha_min_observada"],
            "pasos_truncados_aurea": res_aurea["resumen"]["pasos_bajo_umbral_bruto"],
            "pasos_truncados_uniforme": res_uniforme["resumen"]["pasos_bajo_umbral_bruto"],
            "brecha_final_aurea": res_aurea["resumen"]["brecha_final"],
            "brecha_final_uniforme": res_uniforme["resumen"]["brecha_final"],
            "diff_brecha_final_aurea_menos_uniforme": diff_brecha_final,
            "cota_din_final_aurea": res_aurea["resumen"]["cota_correlador_din_final"],
            "cota_din_final_uniforme": res_uniforme["resumen"]["cota_correlador_din_final"],
            "diff_cota_din_final_aurea_menos_uniforme": diff_cota_din_final,
        },
    }


def main():
    comparacion = comparar_escalas()
    out_path = Path("docs/ym_4d_tiempo_aureo.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(comparacion, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    cmp = comparacion["comparativa"]
    print("=== COMPARATIVA YM 4D CON TEMPERATURA T(t), TIEMPO t Y ESCALA φ ===")
    print(f"Temperatura T(0) -> T(T): {cmp['temp_inicial']} -> {cmp['temp_final']}")
    print(f"Brecha mín. (φ / 1.0)  : {cmp['brecha_min_aurea']} / {cmp['brecha_min_uniforme']}")
    print(f"Pasos truncados (φ/1.0): {cmp['pasos_truncados_aurea']} / {cmp['pasos_truncados_uniforme']}")
    print(f"Brecha final (φ / 1.0) : {cmp['brecha_final_aurea']} / {cmp['brecha_final_uniforme']} (Δ={cmp['diff_brecha_final_aurea_menos_uniforme']})")
    print(f"Cota din. final (φ/1.0): {cmp['cota_din_final_aurea']} / {cmp['cota_din_final_uniforme']} (Δ={cmp['diff_cota_din_final_aurea_menos_uniforme']})")
    print(f"Guardado en            : {out_path}")


if __name__ == "__main__":
    main()
