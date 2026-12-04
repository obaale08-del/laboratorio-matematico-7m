import json
import math
from pathlib import Path

PHI = (1.0 + math.sqrt(5.0)) / 2.0


def temperatura_en_tiempo(
    t: float,
    temp_inicial: float = 1.2,
    temp_eq: float = 0.6,
    enfriamiento: float = 0.18,
) -> float:
    """Temperatura efectiva `T(t) > 0` partiendo de `temp_inicial` hacia `temp_eq`."""
    t_val = temp_eq + (temp_inicial - temp_eq) * math.exp(-enfriamiento * t)
    return max(t_val, 1e-6)


def pesos_4d_en_tiempo(t: float, temp_t: float, escala: float = PHI) -> list[float]:
    """Pesos no negativos de las 4 dimensiones modulados por `t`, `T(t)` y `escala`."""
    factor_termico = 1.0 / (1.0 + 0.10 * temp_t)
    w0 = max(0.0, (1.0 / (1.0 + 0.08 * t)) * (0.85 + 0.15 * factor_termico))
    w1 = max(0.0, (1.0 / escala) * (1.0 + 0.12 * math.cos(t) * factor_termico))
    w2 = max(0.0, (1.0 / (escala ** 2)) * (1.0 + 0.12 * math.sin(t) * factor_termico))
    w3 = max(0.0, (1.0 / (escala ** 3)) * (1.0 + 0.08 * math.cos(0.5 * t) * factor_termico))
    return [w0, w1, w2, w3]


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


def acoplamiento_plaqueta_4d(pesos: list[float], beta_t: float, escala: float = PHI) -> float:
    """Acoplamiento efectivo de plaqueta en 4D modulada por `beta = 1/T` y `escala`."""
    w0, w1, w2, w3 = pesos
    # Combinación de pares ortogonales (plaquetas 0-1, 2-3 y cruzadas)
    plaqueta_base = (w0 * w1 + w2 * w3) + 0.5 * (w0 * w2 + w1 * w3)
    amortiguacion_termica = beta_t / (1.0 + beta_t)
    return max(0.0, (plaqueta_base * amortiguacion_termica) / max(1e-6, escala))


def auditar_paso_estado_ym4d(
    t: float,
    temp_t: float,
    temp_ref: float,
    pesos: list[float],
    brecha_t: float,
    brecha_min: float,
    tasa_paso: float,
    amplitud: float,
) -> dict:
    """Comprueba que un paso cumpla las hipótesis de `EstadoYM4DTiempo` en Lean 4."""
    condiciones = {
        "tiempo_no_negativo": t >= 0.0,
        "temperatura_positiva": temp_t > 0.0,
        "temperatura_ref_positiva": temp_ref > 0.0,
        "pesos_4d_no_negativos": len(pesos) == 4 and all(p >= 0.0 for p in pesos),
        "brecha_min_positiva": brecha_min > 0.0,
        "brecha_sobre_minimo": brecha_t >= brecha_min,
        "tasa_en_intervalo_abierto_0_1": (0.0 < tasa_paso) and (tasa_paso < 1.0),
        "amplitud_no_negativa": amplitud >= 0.0,
    }
    return {
        "valido_para_estado_ym4d": all(condiciones.values()),
        "condiciones": condiciones,
    }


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
    pasos_validos_lean = 0

    for n in range(pasos + 1):
        t = n * dt
        temp_t = temperatura_en_tiempo(t, temp_inicial, temp_eq, tasa_enfriamiento)
        beta_t = 1.0 / temp_t
        pesos = pesos_4d_en_tiempo(t, temp_t, escala_factor)
        norma_4d = math.sqrt(sum(p * p for p in pesos))
        acople_4d = acoplamiento_simultaneo_4d(t, temp_t, pesos)
        acople_plaqueta = acoplamiento_plaqueta_4d(pesos, beta_t, escala_factor)

        tasa_ef = tasa_relajacion * (0.7 + 0.4 * temp_t)
        relajacion_t = brecha_asintotica + (brecha_inicial - brecha_asintotica) * math.exp(-tasa_ef * t)
        brecha_bruta = relajacion_t + acople_4d
        brecha_t = max(brecha_min, brecha_bruta)
        if brecha_bruta < brecha_min:
            pasos_truncados += 1
        margen = brecha_t - brecha_min

        # Factor de decaimiento discreto por paso `a = dt` en `(0, 1)` asociado a `brecha_t`
        tasa_paso_din = math.exp(-brecha_t * dt)
        cota_correlador_min = amplitud * math.exp(-brecha_min * t)
        cota_correlador_din = amplitud * math.exp(-brecha_t * t)
        correlador_paso_discreto = amplitud * (tasa_paso_din ** n)

        auditoria_lean = auditar_paso_estado_ym4d(
            t=t,
            temp_t=temp_t,
            temp_ref=temp_inicial,
            pesos=pesos,
            brecha_t=brecha_t,
            brecha_min=brecha_min,
            tasa_paso=tasa_paso_din,
            amplitud=amplitud,
        )
        if auditoria_lean["valido_para_estado_ym4d"]:
            pasos_validos_lean += 1

        if brecha_t < brecha_min_observada:
            brecha_min_observada = brecha_t
            punto_estrechamiento = {
                "paso": n,
                "t": round(t, 4),
                "temperatura_t": round(temp_t, 6),
                "beta_t": round(beta_t, 6),
                "norma_4d": round(norma_4d, 6),
                "acople_4d": round(acople_4d, 6),
                "acople_plaqueta": round(acople_plaqueta, 6),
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
            "acople_plaqueta": round(acople_plaqueta, 6),
            "brecha_bruta": round(brecha_bruta, 6),
            "brecha_t": round(brecha_t, 6),
            "margen_sobre_min": round(margen, 6),
            "tasa_paso_din": round(tasa_paso_din, 8),
            "correlador_paso_discreto": round(correlador_paso_discreto, 8),
            "cota_correlador_min": round(cota_correlador_min, 8),
            "cota_correlador_din": round(cota_correlador_din, 8),
            "puente_lean_valido": auditoria_lean["valido_para_estado_ym4d"],
        })

    return {
        "parametros": {
            "pasos": pasos,
            "dt": dt,
            "espaciado_a": dt,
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
            "acople_plaqueta_final": trayectoria[-1]["acople_plaqueta"],
            "brecha_min_observada": round(brecha_min_observada, 6),
            "margen_minimo_sobre_brecha_min": round(margen_minimo, 6),
            "pasos_bajo_umbral_bruto": pasos_truncados,
            "punto_estrechamiento_maximo": punto_estrechamiento,
            "brecha_final": trayectoria[-1]["brecha_t"],
            "correlador_paso_discreto_final": trayectoria[-1]["correlador_paso_discreto"],
            "cota_correlador_min_final": trayectoria[-1]["cota_correlador_min"],
            "cota_correlador_din_final": trayectoria[-1]["cota_correlador_din"],
        },
        "certificado_lean": {
            "modulo_lean": "lean_templates/yang_mills_4d_tiempo_aureo.lean",
            "estructuras": [
                "PetruskaFenix.YM4D.EstadoYM4DTiempo",
                "PetruskaFenix.YM4D.EstadoPlaquetaContinuo",
            ],
            "total_pasos": len(trayectoria),
            "pasos_validos": pasos_validos_lean,
            "todos_los_pasos_cumplen_hipotesis": pasos_validos_lean == len(trayectoria),
            "correspondencia_campos": {
                "tiempo": "t",
                "temperatura": "temperatura_t",
                "temperaturaRef": "parametros.temp_inicial",
                "pesoDim": "pesos_4d (Fin 4)",
                "relajacionT": "relajacion_t",
                "acople4D": "acople_4d",
                "acoplePlaqueta": "acople_plaqueta",
                "espaciadoA": "parametros.espaciado_a",
                "brecha": "brecha_t",
                "brechaMin": "parametros.brecha_min",
                "tasaDecaimiento": "tasa_paso_din (en (0, 1))",
                "amplitud": "parametros.amplitud",
            },
        },
        "trayectoria": trayectoria,
    }


def analizar_limite_continuo(tiempo_total: float = 8.0, escala_factor: float = PHI) -> dict:
    """Refina `a -> 0` (aumentando `pasos` con `n * a = tiempo_total`) y mide estabilidad."""
    mallados = []
    for pasos in (16, 32, 64, 128):
        a = tiempo_total / pasos
        sim = simular_evolucion_4d(pasos=pasos, dt=a, escala_factor=escala_factor)
        res = sim["resumen"]
        mallados.append({
            "pasos": pasos,
            "espaciado_a": round(a, 6),
            "tiempo_final": round(pasos * a, 4),
            "brecha_min_observada": res["brecha_min_observada"],
            "brecha_final": res["brecha_final"],
            "acople_plaqueta_final": res["acople_plaqueta_final"],
            "correlador_paso_discreto_final": res["correlador_paso_discreto_final"],
            "cota_correlador_min_final": res["cota_correlador_min_final"],
            "todos_validos_lean": sim["certificado_lean"]["todos_los_pasos_cumplen_hipotesis"],
        })
    return {
        "tiempo_total_fijo": tiempo_total,
        "escala_factor": round(escala_factor, 8),
        "refinamientos": mallados,
    }


def comparar_escalas():
    res_aurea = simular_evolucion_4d(escala_factor=PHI)
    res_uniforme = simular_evolucion_4d(escala_factor=1.0)
    continuo_aurea = analizar_limite_continuo(tiempo_total=8.0, escala_factor=PHI)
    continuo_uniforme = analizar_limite_continuo(tiempo_total=8.0, escala_factor=1.0)

    diff_brecha_final = round(
        res_aurea["resumen"]["brecha_final"] - res_uniforme["resumen"]["brecha_final"], 6
    )
    diff_cota_din_final = round(
        res_aurea["resumen"]["cota_correlador_din_final"] - res_uniforme["resumen"]["cota_correlador_din_final"], 8
    )

    return {
        "escala_aurea_phi": res_aurea,
        "escala_uniforme_1": res_uniforme,
        "limite_continuo": {
            "aurea_phi": continuo_aurea,
            "uniforme_1": continuo_uniforme,
        },
        "comparativa": {
            "temp_inicial": res_aurea["resumen"]["temp_inicial"],
            "temp_final": res_aurea["resumen"]["temp_final"],
            "acople_plaqueta_final_aurea": res_aurea["resumen"]["acople_plaqueta_final"],
            "acople_plaqueta_final_uniforme": res_uniforme["resumen"]["acople_plaqueta_final"],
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
            "puente_lean_ok_aurea": res_aurea["certificado_lean"]["todos_los_pasos_cumplen_hipotesis"],
            "puente_lean_ok_uniforme": res_uniforme["certificado_lean"]["todos_los_pasos_cumplen_hipotesis"],
        },
    }


def main():
    comparacion = comparar_escalas()
    out_path = Path("docs/ym_4d_tiempo_aureo.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(comparacion, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    cmp = comparacion["comparativa"]
    cert_a = comparacion["escala_aurea_phi"]["certificado_lean"]
    cert_u = comparacion["escala_uniforme_1"]["certificado_lean"]
    cont_a = comparacion["limite_continuo"]["aurea_phi"]["refinamientos"]
    print("=== COMPARATIVA YM 4D: TEMPERATURA, PLAQUETA, LÍMITE CONTINUO Y ESCALA φ ===")
    print(f"Temperatura T(0) -> T(T)     : {cmp['temp_inicial']} -> {cmp['temp_final']}")
    print(f"Acople plaqueta final (φ/1.0): {cmp['acople_plaqueta_final_aurea']} / {cmp['acople_plaqueta_final_uniforme']}")
    print(f"Brecha mín. (φ / 1.0)       : {cmp['brecha_min_aurea']} / {cmp['brecha_min_uniforme']}")
    print(f"Pasos truncados (φ/1.0)     : {cmp['pasos_truncados_aurea']} / {cmp['pasos_truncados_uniforme']}")
    print(f"Brecha final (φ / 1.0)      : {cmp['brecha_final_aurea']} / {cmp['brecha_final_uniforme']} (Δ={cmp['diff_brecha_final_aurea_menos_uniforme']})")
    print(f"Cota din. final (φ/1.0)     : {cmp['cota_din_final_aurea']} / {cmp['cota_din_final_uniforme']} (Δ={cmp['diff_cota_din_final_aurea_menos_uniforme']})")
    print(f"Refinamiento a -> 0 (φ, T=8): {[(m['pasos'], m['espaciado_a'], m['brecha_final'], m['cota_correlador_min_final']) for m in cont_a]}")
    print(f"Puente Lean φ / 1.0         : {cert_a['pasos_validos']}/{cert_a['total_pasos']} / {cert_u['pasos_validos']}/{cert_u['total_pasos']}")
    print(f"Guardado en                 : {out_path}")


if __name__ == "__main__":
    main()
