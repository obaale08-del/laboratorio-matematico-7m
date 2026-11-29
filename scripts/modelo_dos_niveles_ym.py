import json
import math
from pathlib import Path

REPO = Path.home() / "repo_petruska_fenix"
OUT_JSON = REPO / "docs" / "modelo_dos_niveles_ym.json"


def simular_dos_niveles(e0: float = 0.0, e1: float = 0.35, a: float = 0.5, pasos: int = 12, c1: float = 1.0):
    delta = e1 - e0
    lam0 = math.exp(-a * e0)
    lam1 = math.exp(-a * e1)
    ratio = lam1 / lam0
    correlacion = []
    for t in range(pasos + 1):
        ct = c1 * (ratio ** t)
        correlacion.append({"t_pasos": t, "tiempo_euclideo": round(t * a, 6), "C_t": ct})
    return {
        "E0": e0,
        "E1": e1,
        "delta": delta,
        "a": a,
        "lambda_0": lam0,
        "lambda_1": lam1,
        "ratio_lambda1_lambda0": ratio,
        "exp_menos_a_delta": math.exp(-a * delta),
        "lambda1_menor_que_lambda0": lam1 < lam0,
        "correlacion": correlacion,
    }


def main():
    res = simular_dos_niveles()
    OUT_JSON.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(f"E0={res['E0']}, E1={res['E1']}, delta={res['delta']:.4f}, a={res['a']:.4f}")
    print(f"lambda_0={res['lambda_0']:.6f}, lambda_1={res['lambda_1']:.6f}, lambda_1 < lambda_0: {res['lambda1_menor_que_lambda0']}")
    print(f"Guardado en: {OUT_JSON}")


if __name__ == "__main__":
    main()
