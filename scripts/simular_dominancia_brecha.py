import json
import math
from pathlib import Path

REPO = Path.home() / "repo_petruska_fenix"
OUT_JSON = REPO / "docs" / "dominancia_brecha_ym.json"


def simular_dominancia(
    c1: float = 0.25,
    c2: float = 0.75,
    delta_1: float = 0.25,
    delta_2: float = 0.90,
    a: float = 0.5,
    pasos: int = 16,
):
    assert c1 > 0.0 and c2 > 0.0, "Ambas amplitudes deben ser mayores que 0."
    assert delta_1 > 0.0 and delta_2 > 0.0, "Ambas brechas deben ser mayores que 0."
    assert a > 0.0, "El paso temporal a debe ser mayor que 0."

    r1 = math.exp(-a * delta_1)
    r2 = math.exp(-a * delta_2)

    serie = []
    for t in range(pasos + 1):
        m1 = c1 * (r1 ** t)
        m2 = c2 * (r2 ** t)
        c2_t = m1 + m2
        env_t = (c1 + c2) * (r1 ** t)
        frac_dominante = m1 / c2_t
        razon_submodo = m2 / m1

        serie.append({
            "t": t,
            "tiempo_euclideo": round(t * a, 6),
            "modo_menor_brecha_m1": m1,
            "modo_mayor_brecha_m2": m2,
            "C2_t": c2_t,
            "envolvente_r1_t": env_t,
            "C2_menor_que_envolvente": c2_t < env_t if t > 0 else c2_t <= env_t,
            "fraccion_modo_dominante": frac_dominante,
            "razon_m2_entre_m1": razon_submodo,
        })

    salida = {
        "c1": c1,
        "c2": c2,
        "delta_1": delta_1,
        "delta_2": delta_2,
        "a": a,
        "r1": r1,
        "r2": r2,
        "delta_1_menor_que_delta_2": delta_1 < delta_2,
        "r2_menor_que_r1": r2 < r1,
        "serie": serie,
    }
    OUT_JSON.write_text(json.dumps(salida, indent=2), encoding="utf-8")
    print(
        f"delta_1={delta_1} (r1={r1:.6f}) < delta_2={delta_2} (r2={r2:.6f}) | "
        f"frac_m1(t=0)={serie[0]['fraccion_modo_dominante']:.4f} -> "
        f"frac_m1(t={pasos})={serie[-1]['fraccion_modo_dominante']:.4f}"
    )
    print(f"Guardado en: {OUT_JSON}")


if __name__ == "__main__":
    simular_dominancia()
