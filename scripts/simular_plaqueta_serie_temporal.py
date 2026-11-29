import json
import math
from pathlib import Path

from simular_plaqueta_gauge import (
    mat_mul,
    norm_traza_real,
    su2_elem,
    su2_inv,
)

REPO = Path.home() / "repo_petruska_fenix"
OUT_JSON = REPO / "docs" / "plaqueta_serie_temporal_ym.json"


def simular_plaqueta_y_serie(
    delta: float = 0.45,
    a: float = 0.5,
    pasos: int = 8,
):
    assert delta > 0.0, "La brecha delta debe ser mayor que 0."
    assert a > 0.0, "El paso temporal a debe ser mayor que 0."

    U01 = su2_elem(0.25, 1.0, 0.2, -0.4)
    U12 = su2_elem(0.40, -0.3, 1.0, 0.5)
    U23 = su2_elem(-0.15, 0.6, -0.5, 0.8)
    U30 = su2_elem(0.30, -0.7, 0.4, 0.2)
    P = mat_mul(mat_mul(mat_mul(U01, U12), U23), U30)

    g0 = su2_elem(0.70, 0.5, -0.8, 0.3)
    g1 = su2_elem(-0.55, 0.2, 0.9, -0.4)
    g2 = su2_elem(1.10, -0.6, 0.1, 0.7)
    g3 = su2_elem(0.15, 0.8, 0.3, -0.9)

    P_prime = mat_mul(
        mat_mul(
            mat_mul(
                mat_mul(mat_mul(g0, U01), su2_inv(g1)),
                mat_mul(mat_mul(g1, U12), su2_inv(g2)),
            ),
            mat_mul(mat_mul(g2, U23), su2_inv(g3)),
        ),
        mat_mul(mat_mul(g3, U30), su2_inv(g0)),
    )

    obs_orig = norm_traza_real(P)
    obs_gauge = norm_traza_real(P_prime)
    r = math.exp(-a * delta)

    serie_orig = []
    serie_gauge = []
    for t in range(pasos + 1):
        c_orig_t = obs_orig * (r ** t)
        c_gauge_t = obs_gauge * (r ** t)
        serie_orig.append({
            "t": t,
            "C_t": c_orig_t,
            "C_t_mas_1": obs_orig * (r ** (t + 1)),
            "decrece_estricto": (obs_orig * (r ** (t + 1))) < c_orig_t,
        })
        serie_gauge.append({
            "t": t,
            "C_t": c_gauge_t,
            "C_t_mas_1": obs_gauge * (r ** (t + 1)),
            "decrece_estricto": (obs_gauge * (r ** (t + 1))) < c_gauge_t,
        })

    max_diff_serie = max(
        abs(serie_orig[t]["C_t"] - serie_gauge[t]["C_t"]) for t in range(pasos + 1)
    )

    salida = {
        "delta": delta,
        "a": a,
        "r": r,
        "r_en_0_1": (0.0 < r < 1.0),
        "observable_plaqueta_original": obs_orig,
        "observable_plaqueta_gauge": obs_gauge,
        "diferencia_observable": abs(obs_orig - obs_gauge),
        "max_diff_serie_orig_vs_gauge": max_diff_serie,
        "serie_original": serie_orig,
        "serie_gauge": serie_gauge,
    }
    OUT_JSON.write_text(json.dumps(salida, indent=2), encoding="utf-8")
    print(f"obs_orig={obs_orig:.12f} | obs_gauge={obs_gauge:.12f} | r={r:.6f}")
    print(f"max_diff_serie={max_diff_serie:.2e} | C_gauge(0)={serie_gauge[0]['C_t']:.6f} -> C_gauge(4)={serie_gauge[4]['C_t']:.6f}")
    print(f"Guardado en: {OUT_JSON}")


if __name__ == "__main__":
    simular_plaqueta_y_serie()
