import json
import math
from pathlib import Path

REPO = Path.home() / "repo_petruska_fenix"
OUT_JSON = REPO / "docs" / "convergencia_asintotica_ym.json"


def simular_convergencia(
    pesos: list[float] | None = None,
    brechas: list[float] | None = None,
    a: float = 0.5,
    umbrales: list[float] | None = None,
    max_pasos: int = 200,
):
    if pesos is None:
        pesos = [0.15, 0.25, 0.35, 0.25]
    if brechas is None:
        brechas = [0.22, 0.55, 0.90, 1.35]
    if umbrales is None:
        umbrales = [0.1, 0.01, 0.001, 0.0001]

    assert len(pesos) == len(brechas) and len(pesos) >= 2
    assert a > 0.0 and max_pasos >= 1
    assert all(c > 0.0 for c in pesos)
    assert all(d > 0.0 for d in brechas)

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

    salida = {
        "N": n_modos,
        "a": a,
        "pesos": pesos,
        "brechas": brechas,
        "tasas_r": tasas,
        "r1_excitado_dominante": r1_exc,
        "razon_q1": q1,
        "tasa_decaimiento_relativo_euclideo": tasa_relativa_dominante,
        "suma_cocientes_iniciales": suma_cocientes_iniciales,
        "umbrales": umbrales_alcanzados,
        "muestras": muestras,
    }
    OUT_JSON.write_text(json.dumps(salida, indent=2), encoding="utf-8")
    print(
        f"q1={q1:.6f} | gamma_rel={tasa_relativa_dominante:.4f} | "
        f"t(eps=0.01) exacto={umbrales_alcanzados.get('0.01', {}).get('paso_exacto')} "
        f"(cota={umbrales_alcanzados.get('0.01', {}).get('paso_cota_geometrica')})"
    )
    print(f"Guardado en: {OUT_JSON}")


if __name__ == "__main__":
    simular_convergencia()
