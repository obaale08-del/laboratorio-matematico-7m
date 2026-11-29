import json
import math
from pathlib import Path

REPO = Path.home() / "repo_petruska_fenix"
OUT_JSON = REPO / "docs" / "modelo_dos_niveles_ym.json"


def simular_dos_niveles(
    e0: float = 0.0,
    e1: float = 0.35,
    a: float = 0.5,
    pasos: int = 12,
    c1: float = 1.0,
):
    delta = e1 - e0
    lam0 = math.exp(-a * e0)
    lam1 = math.exp(-a * e1)
    r = lam1 / lam0  # igual a exp(-a * delta)

    correlacion = []
    for t in range(pasos + 1):
        ct = c1 * (r ** t)
        ct_next = c1 * (r ** (t + 1))
        correlacion.append({
            "t_pasos": t,
            "tiempo_euclideo": round(t * a, 6),
            "C_t": ct,
            "C_t_mas_1": ct_next,
            "delta_paso": ct_next - ct,
            "decaimiento_estricto": (0.0 < c1) and (0.0 < r < 1.0) and (ct_next < ct),
        })

    return {
        "E0": e0,
        "E1": e1,
        "delta": delta,
        "a": a,
        "c1": c1,
        "lambda_0": lam0,
        "lambda_1": lam1,
        "r": r,
        "exp_menos_a_delta": math.exp(-a * delta),
        "r_en_0_1": (0.0 < r < 1.0),
        "lambda1_menor_que_lambda0": lam1 < lam0,
        "correlacion": correlacion,
    }


def main():
    res = simular_dos_niveles()
    OUT_JSON.write_text(json.dumps(res, indent=2), encoding="utf-8")
    p0 = res["correlacion"][0]
    p1 = res["correlacion"][1]
    print(f"E0={res['E0']}, E1={res['E1']}, delta={res['delta']:.4f}, a={res['a']:.4f}, r={res['r']:.6f}")
    print(f"t=0: C(0)={p0['C_t']:.6f}, C(1)={p1['C_t']:.6f}, C(1)<C(0): {p0['decaimiento_estricto']}")
    print(f"Guardado en: {OUT_JSON}")


if __name__ == "__main__":
    main()
