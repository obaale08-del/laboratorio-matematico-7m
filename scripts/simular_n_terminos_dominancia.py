import json
import math
from pathlib import Path

REPO = Path.home() / "repo_petruska_fenix"
OUT_JSON = REPO / "docs" / "n_terminos_dominancia_ym.json"


def simular_n_terminos(
    pesos: list[float] | None = None,
    brechas: list[float] | None = None,
    a: float = 0.5,
    pasos: int = 16,
):
    if pesos is None:
        pesos = [0.15, 0.25, 0.35, 0.25]
    if brechas is None:
        brechas = [0.22, 0.55, 0.90, 1.35]

    assert len(pesos) == len(brechas) and len(pesos) >= 1, "Debe haber al menos 1 modo con igual longitud."
    assert a > 0.0, "El paso temporal a debe ser mayor que 0."
    assert all(c > 0.0 for c in pesos), "Todos los pesos c_i deben ser mayores que 0."
    assert all(d > 0.0 for d in brechas), "Todas las brechas delta_i deben ser mayores que 0."

    n_modos = len(pesos)
    tasas = [math.exp(-a * d) for d in brechas]
    r0 = tasas[0]
    suma_pesos = sum(pesos)

    serie = []
    for t in range(pasos + 1):
        contribuciones = [pesos[i] * (tasas[i] ** t) for i in range(n_modos)]
        contribuciones_next = [pesos[i] * (tasas[i] ** (t + 1)) for i in range(n_modos)]

        cn_t = sum(contribuciones)
        cn_next = sum(contribuciones_next)
        env_t = suma_pesos * (r0 ** t)
        frac_modo_0 = contribuciones[0] / cn_t

        cota_ok = (cn_t <= env_t) if t == 0 else (cn_t < env_t)

        serie.append({
            "t": t,
            "tiempo_euclideo": round(t * a, 6),
            "contribuciones_por_modo": contribuciones,
            "CN_t": cn_t,
            "CN_t_mas_1": cn_next,
            "decrece_estricto": cn_next < cn_t,
            "envolvente_modo_0": env_t,
            "cumple_cota_modo_0": cota_ok,
            "fraccion_modo_0": frac_modo_0,
        })

    salida = {
        "N": n_modos,
        "a": a,
        "pesos": pesos,
        "brechas": brechas,
        "tasas_r": tasas,
        "r0_menor_brecha": r0,
        "r0_es_maxima": all(tasas[i] < r0 for i in range(1, n_modos)),
        "todos_los_pasos_decrecen": all(item["decrece_estricto"] for item in serie),
        "todas_las_cotas_cumplen": all(item["cumple_cota_modo_0"] for item in serie),
        "serie": serie,
    }
    OUT_JSON.write_text(json.dumps(salida, indent=2), encoding="utf-8")
    print(
        f"N={n_modos} | delta_0={brechas[0]} (r0={r0:.6f}) | "
        f"frac_modo_0(t=0)={serie[0]['fraccion_modo_0']:.4f} -> "
        f"frac_modo_0(t={pasos})={serie[-1]['fraccion_modo_0']:.4f}"
    )
    print(f"decrece_estricto={salida['todos_los_pasos_decrecen']} | cotas_ok={salida['todas_las_cotas_cumplen']}")
    print(f"Guardado en: {OUT_JSON}")


if __name__ == "__main__":
    simular_n_terminos()
