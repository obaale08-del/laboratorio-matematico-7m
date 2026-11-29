import json
import math
from pathlib import Path

REPO = Path.home() / "repo_petruska_fenix"
OUT_JSON = REPO / "docs" / "brecha_a_r_ym.json"


def simular_barrido_brecha(
    deltas: list[float] | None = None,
    a: float = 0.5,
    c1: float = 1.0,
    pasos: int = 8,
):
    if deltas is None:
        deltas = [0.05, 0.20, 0.35, 0.70, 1.20]

    assert a > 0.0, "El paso temporal 'a' debe ser mayor que 0."
    assert c1 > 0.0, "La amplitud 'c1' debe ser mayor que 0."

    registros = []
    for delta in deltas:
        assert delta > 0.0, f"La brecha delta={delta} debe ser mayor que 0."
        r = math.exp(-a * delta)
        serie = [c1 * (r ** t) for t in range(pasos + 1)]
        decaimiento_todos_pasos = all(serie[t + 1] < serie[t] for t in range(pasos))
        registros.append({
            "delta": delta,
            "a": a,
            "a_por_delta": a * delta,
            "r_exp_menos_a_delta": r,
            "r_en_0_1": (0.0 < r < 1.0),
            "c1_por_r": c1 * r,
            "decaimiento_todos_pasos": decaimiento_todos_pasos,
            "serie_C_t": serie,
        })

    salida = {
        "a": a,
        "c1": c1,
        "pasos": pasos,
        "resultados": registros,
    }
    OUT_JSON.write_text(json.dumps(salida, indent=2), encoding="utf-8")
    for item in registros:
        print(
            f"delta={item['delta']:.2f} -> r={item['r_exp_menos_a_delta']:.6f} "
            f"(en (0,1): {item['r_en_0_1']}) | C(1)={item['serie_C_t'][1]:.6f} | "
            f"todos_pasos_lt={item['decaimiento_todos_pasos']}"
        )
    print(f"Guardado en: {OUT_JSON}")


if __name__ == "__main__":
    simular_barrido_brecha()
