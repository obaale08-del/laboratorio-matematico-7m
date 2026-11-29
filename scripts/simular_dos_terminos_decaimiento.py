import json
import math
from pathlib import Path

REPO = Path.home() / "repo_petruska_fenix"
OUT_JSON = REPO / "docs" / "dos_terminos_decaimiento_ym.json"


def simular_dos_terminos(
    c1: float = 0.65,
    c2: float = 0.35,
    delta_1: float = 0.35,
    delta_2: float = 0.85,
    a: float = 0.5,
    pasos: int = 10,
):
    assert c1 > 0.0 and c2 > 0.0, "Ambas amplitudes c1 y c2 deben ser mayores que 0."
    assert delta_1 > 0.0 and delta_2 > 0.0, "Ambas brechas deben ser mayores que 0."
    assert a > 0.0, "El paso temporal a debe ser mayor que 0."

    r1 = math.exp(-a * delta_1)
    r2 = math.exp(-a * delta_2)

    serie = []
    for t in range(pasos + 1):
        t1 = c1 * (r1 ** t)
        t2 = c2 * (r2 ** t)
        suma_t = t1 + t2

        t1_next = c1 * (r1 ** (t + 1))
        t2_next = c2 * (r2 ** (t + 1))
        suma_next = t1_next + t2_next

        serie.append({
            "t": t,
            "tiempo_euclideo": round(t * a, 6),
            "termino_1": t1,
            "termino_2": t2,
            "C2_t": suma_t,
            "C2_t_mas_1": suma_next,
            "decrece_estricto": suma_next < suma_t,
        })

    salida = {
        "c1": c1,
        "c2": c2,
        "delta_1": delta_1,
        "delta_2": delta_2,
        "a": a,
        "r1": r1,
        "r2": r2,
        "r1_en_0_1": (0.0 < r1 < 1.0),
        "r2_en_0_1": (0.0 < r2 < 1.0),
        "todos_los_pasos_decrecen": all(item["decrece_estricto"] for item in serie),
        "serie": serie,
    }
    OUT_JSON.write_text(json.dumps(salida, indent=2), encoding="utf-8")
    print(f"r1={r1:.6f} (delta_1={delta_1}) | r2={r2:.6f} (delta_2={delta_2})")
    print(f"C2(0)={serie[0]['C2_t']:.6f} -> C2(5)={serie[5]['C2_t']:.6f} -> C2(10)={serie[10]['C2_t']:.6f}")
    print(f"todos_los_pasos_decrecen={salida['todos_los_pasos_decrecen']}")
    print(f"Guardado en: {OUT_JSON}")


if __name__ == "__main__":
    simular_dos_terminos()
