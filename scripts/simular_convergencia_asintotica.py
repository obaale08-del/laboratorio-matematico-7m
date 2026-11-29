import json
import math
from pathlib import Path

REPO = Path.home() / "repo_petruska_fenix"
OUT_JSON = REPO / "docs" / "convergencia_asintotica_ym.json"


def _evaluar_caso(
    pesos: list[float],
    brechas: list[float],
    a: float,
    umbrales: list[float],
    max_pasos: int,
):
    n_modos = len(pesos)
    tasas = [math.exp(-a * d) for d in brechas]
    c0, r0 = pesos[0], tasas[0]

    idx_excitados = list(range(1, n_modos))
    r1_exc = max(tasas[i] for i in idx_excitados)
    q1 = r1_exc / r0
    assert 0.0 < q1 < 1.0, "Se requiere r1_exc < r0 para convergencia geometrica."

    tasa_relativa_dominante = -math.log(q1) / a
    cocientes_iniciales = [pesos[i] / c0 for i in idx_excitados]
    suma_cocientes_iniciales = sum(cocientes_iniciales)

    umbrales_alcanzados = {}
    for eps in umbrales:
        paso_exacto = None
        paso_cota = None
        for t in range(max_pasos + 1):
            res_exacto = sum(
                (pesos[i] * (tasas[i] ** t)) / (c0 * (r0 ** t))
                for i in idx_excitados
            )
            res_cota = suma_cocientes_iniciales * (q1 ** t)
            if paso_exacto is None and res_exacto <= eps:
                paso_exacto = t
            if paso_cota is None and res_cota <= eps:
                paso_cota = t
            if paso_exacto is not None and paso_cota is not None:
                break

        umbrales_alcanzados[str(eps)] = {
            "paso_exacto": paso_exacto,
            "tiempo_euclideo_exacto": round(paso_exacto * a, 6) if paso_exacto is not None else None,
            "paso_cota_geometrica": paso_cota,
            "tiempo_euclideo_cota": round(paso_cota * a, 6) if paso_cota is not None else None,
        }

    muestras = []
    for t in range(0, min(max_pasos, 32) + 1, 4):
        res_exacto = sum(
            (pesos[i] * (tasas[i] ** t)) / (c0 * (r0 ** t))
            for i in idx_excitados
        )
        res_cota = suma_cocientes_iniciales * (q1 ** t)
        muestras.append({
            "t": t,
            "tiempo_euclideo": round(t * a, 6),
            "residuo_exacto": res_exacto,
            "cota_geometrica": res_cota,
            "cota_domina_exacto": res_exacto <= res_cota + 1e-15,
        })

    return {
        "a": a,
        "tasas_r": tasas,
        "r1_excitado_dominante": r1_exc,
        "razon_q1": q1,
        "tasa_decaimiento_relativo_euclideo": tasa_relativa_dominante,
        "suma_cocientes_iniciales": suma_cocientes_iniciales,
        "umbrales": umbrales_alcanzados,
        "muestras": muestras,
    }


def simular_convergencia(
    pesos: list[float] | None = None,
    brechas: list[float] | None = None,
    a: float = 0.5,
    valores_a: list[float] | None = None,
    valores_delta1: list[float] | None = None,
    umbrales: list[float] | None = None,
    max_pasos: int = 400,
):
    if pesos is None:
        pesos = [0.15, 0.25, 0.35, 0.25]
    if brechas is None:
        brechas = [0.22, 0.55, 0.90, 1.35]
    if valores_a is None:
        valores_a = [0.1, 0.25, 0.5, 1.0, 2.0]
    if valores_delta1 is None:
        valores_delta1 = [0.35, 0.55, 0.75, 0.95, 1.20]
    if umbrales is None:
        umbrales = [0.1, 0.01, 0.001, 0.0001]

    assert len(pesos) == len(brechas) and len(pesos) >= 2
    assert a > 0.0 and max_pasos >= 1
    assert all(val > 0.0 for val in valores_a)
    assert all(d1 > brechas[0] for d1 in valores_delta1)
    assert all(c > 0.0 for c in pesos)
    assert all(d > 0.0 for d in brechas)

    caso_base = _evaluar_caso(pesos, brechas, a, umbrales, max_pasos)

    barrido_a = []
    for val_a in valores_a:
        res_a = _evaluar_caso(pesos, brechas, val_a, umbrales, max_pasos)
        u01 = res_a["umbrales"].get("0.01", {})
        barrido_a.append({
            "a": val_a,
            "razon_q1": res_a["razon_q1"],
            "tasa_decaimiento_relativo_euclideo": res_a["tasa_decaimiento_relativo_euclideo"],
            "paso_exacto_eps_0_01": u01.get("paso_exacto"),
            "tau_exacto_eps_0_01": u01.get("tiempo_euclideo_exacto"),
            "paso_cota_eps_0_01": u01.get("paso_cota_geometrica"),
            "tau_cota_eps_0_01": u01.get("tiempo_euclideo_cota"),
            "umbrales": res_a["umbrales"],
        })

    barrido_delta1 = []
    for d1 in valores_delta1:
        brechas_mod = list(brechas)
        brechas_mod[1] = d1
        # Mantener orden no decreciente de brechas excitadas si se elige d1 alto
        for idx in range(2, len(brechas_mod)):
            if brechas_mod[idx] < brechas_mod[idx - 1]:
                brechas_mod[idx] = brechas_mod[idx - 1]
        res_d1 = _evaluar_caso(pesos, brechas_mod, a, umbrales, max_pasos)
        u01 = res_d1["umbrales"].get("0.01", {})
        barrido_delta1.append({
            "delta1": d1,
            "delta_relativa_1_0": round(d1 - brechas[0], 6),
            "brechas_ajustadas": brechas_mod,
            "razon_q1": res_d1["razon_q1"],
            "tasa_decaimiento_relativo_euclideo": res_d1["tasa_decaimiento_relativo_euclideo"],
            "paso_exacto_eps_0_01": u01.get("paso_exacto"),
            "tau_exacto_eps_0_01": u01.get("tiempo_euclideo_exacto"),
            "paso_cota_eps_0_01": u01.get("paso_cota_geometrica"),
            "tau_cota_eps_0_01": u01.get("tiempo_euclideo_cota"),
            "umbrales": res_d1["umbrales"],
        })

    salida = {
        "N": len(pesos),
        "a": a,
        "valores_a": valores_a,
        "valores_delta1": valores_delta1,
        "max_pasos": max_pasos,
        "pesos": pesos,
        "brechas": brechas,
        "tasas_r": caso_base["tasas_r"],
        "r1_excitado_dominante": caso_base["r1_excitado_dominante"],
        "razon_q1": caso_base["razon_q1"],
        "tasa_decaimiento_relativo_euclideo": caso_base["tasa_decaimiento_relativo_euclideo"],
        "suma_cocientes_iniciales": caso_base["suma_cocientes_iniciales"],
        "umbrales": caso_base["umbrales"],
        "muestras": caso_base["muestras"],
        "barrido_a": barrido_a,
        "barrido_delta1": barrido_delta1,
    }
    OUT_JSON.write_text(json.dumps(salida, indent=2), encoding="utf-8")

    print(f"Barrido Delta_1 con a={a:.2f} (Delta_0={brechas[0]:.2f}):")
    print("Delta1 | q1       | t_ex(0.01) | tau_ex(0.01) | t_cota(0.01) | tau_cota(0.01)")
    for fila in barrido_delta1:
        print(
            f"{fila['delta1']:<6.2f} | {fila['razon_q1']:<8.6f} | "
            f"{str(fila['paso_exacto_eps_0_01']):<10} | {str(fila['tau_exacto_eps_0_01']):<12} | "
            f"{str(fila['paso_cota_eps_0_01']):<12} | {str(fila['tau_cota_eps_0_01']):<13}"
        )
    print(f"Guardado en: {OUT_JSON}")


if __name__ == "__main__":
    simular_convergencia()
