import json
import math
from pathlib import Path

REPO = Path.home() / "repo_petruska_fenix"
OUT_JSON = REPO / "docs" / "cociente_modos_excitados_ym.json"


def simular_cocientes(
    pesos: list[float] | None = None,
    brechas: list[float] | None = None,
    a: float = 0.5,
    pasos: int = 16,
):
    if pesos is None:
        pesos = [0.15, 0.25, 0.35, 0.25]
    if brechas is None:
        brechas = [0.22, 0.55, 0.90, 1.35]

    assert len(pesos) == len(brechas) and len(pesos) >= 2, "Se requieren al menos 2 modos (modo 0 y excitados)."
    assert a > 0.0, "El paso temporal a debe ser mayor que 0."
    assert all(c > 0.0 for c in pesos), "Todos los pesos c_i deben ser mayores que 0."
    assert all(d > 0.0 for d in brechas), "Todas las brechas delta_i deben ser mayores que 0."

    n_modos = len(pesos)
    tasas = [math.exp(-a * d) for d in brechas]
    c0 = pesos[0]
    r0 = tasas[0]

    cocientes_iniciales = {
        f"modo_{i}": pesos[i] / c0 for i in range(1, n_modos)
    }
    cota_residuo_inicial = sum(cocientes_iniciales.values())

    serie = []
    for t in range(pasos + 1):
        denom_t = c0 * (r0 ** t)
        denom_next = c0 * (r0 ** (t + 1))

        ratios_t = {
            f"modo_{i}": (pesos[i] * (tasas[i] ** t)) / denom_t
            for i in range(1, n_modos)
        }
        ratios_next = {
            f"modo_{i}": (pesos[i] * (tasas[i] ** (t + 1))) / denom_next
            for i in range(1, n_modos)
        }

        residuo_t = sum(ratios_t.values())
        residuo_next = sum(ratios_next.values())

        decrece_cada_cociente = all(
            ratios_next[k] < ratios_t[k] for k in ratios_t
        )
        cumple_cota_residuo = residuo_t <= cota_residuo_inicial + 1e-15

        serie.append({
            "t": t,
            "tiempo_euclideo": round(t * a, 6),
            "cocientes_excitados": ratios_t,
            "residuo_excitado_normalizado": residuo_t,
            "residuo_siguiente": residuo_next,
            "cota_residuo_inicial": cota_residuo_inicial,
            "decrece_estricto_cada_cociente": decrece_cada_cociente,
            "cumple_cota_residuo": cumple_cota_residuo,
        })

    salida = {
        "N": n_modos,
        "a": a,
        "pesos": pesos,
        "brechas": brechas,
        "tasas_r": tasas,
        "cocientes_iniciales": cocientes_iniciales,
        "cota_residuo_inicial": cota_residuo_inicial,
        "todos_los_cocientes_decrecen": all(item["decrece_estricto_cada_cociente"] for item in serie),
        "todas_las_cotas_cumplen": all(item["cumple_cota_residuo"] for item in serie),
        "serie": serie,
    }
    OUT_JSON.write_text(json.dumps(salida, indent=2), encoding="utf-8")
    print(
        f"N={n_modos} | residuo_exc(t=0)={serie[0]['residuo_excitado_normalizado']:.4f} "
        f"(cota={cota_residuo_inicial:.4f}) -> residuo_exc(t={pasos})={serie[-1]['residuo_excitado_normalizado']:.6f}"
    )
    print(
        f"decrece_cocientes={salida['todos_los_cocientes_decrecen']} | "
        f"cotas_ok={salida['todas_las_cotas_cumplen']}"
    )
    print(f"Guardado en: {OUT_JSON}")


if __name__ == "__main__":
    simular_cocientes()
