import json
import math
from pathlib import Path

REPO = Path.home() / "repo_petruska_fenix"
OUT_JSON = REPO / "docs" / "modelo_dos_niveles_ym.json"


def simular_dos_niveles(
    e0: float = 0.0,
    e1: float = 0.35,
    e1_alt: float = 0.70,
    a: float = 0.5,
    pasos: int = 12,
    c1: float = 1.0,
):
    delta_1 = e1 - e0
    delta_2 = e1_alt - e0

    lam0 = math.exp(-a * e0)
    lam1_d1 = math.exp(-a * e1)
    lam1_d2 = math.exp(-a * e1_alt)

    r_1 = lam1_d1 / lam0  # igual a exp(-a * delta_1)
    r_2 = lam1_d2 / lam0  # igual a exp(-a * delta_2)

    correlacion = []
    comparacion_brechas = []

    for t in range(pasos + 1):
        ct = c1 * (r_1 ** t)
        ct_next = c1 * (r_1 ** (t + 1))

        c_d1_t = c1 * (r_1 ** t)
        c_d2_t = c1 * (r_2 ** t)

        correlacion.append({
            "t_pasos": t,
            "tiempo_euclideo": round(t * a, 6),
            "C_t": ct,
            "C_t_mas_1": ct_next,
            "delta_paso": ct_next - ct,
            "decaimiento_estricto": (0.0 < c1) and (0.0 < r_1 < 1.0) and (ct_next < ct),
        })

        comparacion_brechas.append({
            "t_pasos": t,
            "tiempo_euclideo": round(t * a, 6),
            "C_delta_1_t": c_d1_t,
            "C_delta_2_t": c_d2_t,
            "diferencia_C1_menos_C2": c_d1_t - c_d2_t,
            "cociente_C2_entre_C1": (c_d2_t / c_d1_t) if c_d1_t != 0.0 else None,
            "mayor_brecha_decae_mas_en_t_ge_1": (c_d2_t < c_d1_t) if t >= 1 else False,
        })

    return {
        "E0": e0,
        "E1_brecha_1": e1,
        "E1_brecha_2": e1_alt,
        "delta_1": delta_1,
        "delta_2": delta_2,
        "a": a,
        "c1": c1,
        "lambda_0": lam0,
        "lambda_1_delta_1": lam1_d1,
        "lambda_1_delta_2": lam1_d2,
        "r_1": r_1,
        "r_2": r_2,
        "exp_menos_a_delta_1": math.exp(-a * delta_1),
        "exp_menos_a_delta_2": math.exp(-a * delta_2),
        "r_1_en_0_1": (0.0 < r_1 < 1.0),
        "r_2_en_0_1": (0.0 < r_2 < 1.0),
        "lambda1_menor_que_lambda0": (lam1_d1 < lam0) and (lam1_d2 < lam0),
        "correlacion": correlacion,
        "comparacion_brechas": comparacion_brechas,
    }


def main():
    res = simular_dos_niveles()
    OUT_JSON.write_text(json.dumps(res, indent=2), encoding="utf-8")
    p_t1 = res["comparacion_brechas"][1]
    p_t6 = res["comparacion_brechas"][6]
    print(f"delta_1={res['delta_1']:.4f} (r_1={res['r_1']:.6f}) vs delta_2={res['delta_2']:.4f} (r_2={res['r_2']:.6f})")
    print(f"t=1: C(d1)={p_t1['C_delta_1_t']:.6f}, C(d2)={p_t1['C_delta_2_t']:.6f}, C(d2)<C(d1): {p_t1['mayor_brecha_decae_mas_en_t_ge_1']}")
    print(f"t=6: C(d1)={p_t6['C_delta_1_t']:.6f}, C(d2)={p_t6['C_delta_2_t']:.6f}, C(d2)<C(d1): {p_t6['mayor_brecha_decae_mas_en_t_ge_1']}")
    print(f"Guardado en: {OUT_JSON}")


if __name__ == "__main__":
    main()
