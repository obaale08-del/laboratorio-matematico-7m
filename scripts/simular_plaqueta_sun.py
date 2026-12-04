import cmath
import json
import math
import random
from pathlib import Path

from simular_ym_4d_tiempo import PHI, acoplamiento_plaqueta_4d, pesos_4d_en_tiempo, temperatura_en_tiempo


def mat_mul(a: list[list[complex]], b: list[list[complex]]) -> list[list[complex]]:
    n = len(a)
    m = len(b[0])
    k_len = len(b)
    out = [[0j for _ in range(m)] for _ in range(n)]
    for i in range(n):
        for j in range(m):
            s = 0j
            for k in range(k_len):
                s += a[i][k] * b[k][j]
            out[i][j] = s
    return out


def mat_dagger(a: list[list[complex]]) -> list[list[complex]]:
    rows = len(a)
    cols = len(a[0])
    return [[a[r][c].conjugate() for r in range(rows)] for c in range(cols)]


def mat_trace(a: list[list[complex]]) -> complex:
    return sum(a[i][i] for i in range(len(a)))


def det_2x2(a: list[list[complex]]) -> complex:
    return a[0][0] * a[1][1] - a[0][1] * a[1][0]


def det_3x3(a: list[list[complex]]) -> complex:
    return (
        a[0][0] * (a[1][1] * a[2][2] - a[1][2] * a[2][1])
        - a[0][1] * (a[1][0] * a[2][2] - a[1][2] * a[2][0])
        + a[0][2] * (a[1][0] * a[2][1] - a[1][1] * a[2][0])
    )


def random_su2(rng: random.Random, ruido: float) -> list[list[complex]]:
    """Genera matriz en SU(2) mediante cuaternión unitario modulado por `ruido`."""
    q0 = 1.0 + rng.gauss(0.0, ruido)
    q1 = rng.gauss(0.0, ruido)
    q2 = rng.gauss(0.0, ruido)
    q3 = rng.gauss(0.0, ruido)
    norm = math.sqrt(q0 * q0 + q1 * q1 + q2 * q2 + q3 * q3)
    if norm == 0.0:
        q0, norm = 1.0, 1.0
    a0, a1, a2, a3 = q0 / norm, q1 / norm, q2 / norm, q3 / norm
    return [
        [complex(a0, a3), complex(a2, a1)],
        [complex(-a2, a1), complex(a0, -a3)],
    ]


def gram_schmidt_columns(cols: list[list[complex]]) -> list[list[complex]]:
    """Ortonormaliza columnas complejas con producto interno <u, v> = sum(u_i^* v_i)."""
    ortho: list[list[complex]] = []
    for col in cols:
        v = list(col)
        for u in ortho:
            proj = sum(u[i].conjugate() * v[i] for i in range(len(v)))
            v = [v[i] - proj * u[i] for i in range(len(v))]
        norm = math.sqrt(sum(abs(x) ** 2 for x in v))
        if norm < 1e-12:
            v = [1.0 + 0j if idx == len(ortho) else 0j for idx in range(len(v))]
            norm = 1.0
        ortho.append([x / norm for x in v])
    n = len(ortho)
    return [[ortho[c][r] for c in range(n)] for r in range(n)]


def random_su3(rng: random.Random, ruido: float) -> list[list[complex]]:
    """Genera matriz unitaria especial en SU(3) (U^† U = I, det(U) = 1)."""
    cols = []
    for j in range(3):
        col = []
        for i in range(3):
            base = 1.0 + 0j if i == j else 0j
            pert = complex(rng.gauss(0.0, ruido), rng.gauss(0.0, ruido))
            col.append(base + pert)
        cols.append(col)
    u = gram_schmidt_columns(cols)
    d = det_3x3(u)
    phase = cmath.phase(d)
    rot = cmath.exp(-1j * (phase / 3.0))
    return [[entry * rot for entry in row] for row in u]


def traza_plaqueta_sun(
    u_mu: list[list[complex]],
    u_nu: list[list[complex]],
    u_mu_shift: list[list[complex]],
    u_nu_shift: list[list[complex]],
) -> tuple[float, float]:
    """Calcula (1/N) Re Tr(U_munu) en [-1, 1] y defecto de plaqueta 1 - (1/N) Re Tr(U_munu)."""
    n = len(u_mu)
    prod1 = mat_mul(u_mu, u_nu_shift)
    prod2 = mat_mul(prod1, mat_dagger(u_mu_shift))
    u_plaq = mat_mul(prod2, mat_dagger(u_nu))
    tr_norm = (mat_trace(u_plaq).real) / float(n)
    tr_acotada = max(-1.0, min(1.0, tr_norm))
    defecto = 1.0 - tr_acotada
    return tr_acotada, defecto


def evaluar_grupo_sun(
    grupo: str,
    pasos: int = 32,
    dt: float = 0.25,
    escala_factor: float = PHI,
    muestras_por_paso: int = 24,
    seed: int = 20261204,
) -> dict:
    rng = random.Random(seed)
    gen_fn = random_su2 if grupo == "SU(2)" else random_su3
    serie = []

    for n in range(pasos + 1):
        t = n * dt
        temp_t = temperatura_en_tiempo(t)
        beta_t = 1.0 / temp_t
        pesos = pesos_4d_en_tiempo(t, temp_t, escala_factor)
        acople_4d = acoplamiento_plaqueta_4d(pesos, beta_t, escala_factor)

        ruido = min(1.2, 0.25 * temp_t)
        trazas = []
        defectos = []
        max_ortogonalidad_err = 0.0
        max_det_err = 0.0

        for _ in range(muestras_por_paso):
            u0 = gen_fn(rng, ruido)
            u1 = gen_fn(rng, ruido)
            u0_s = gen_fn(rng, ruido)
            u1_s = gen_fn(rng, ruido)

            tr_p, def_p = traza_plaqueta_sun(u0, u1, u0_s, u1_s)
            trazas.append(tr_p)
            defectos.append(def_p)

            ut_u = mat_mul(mat_dagger(u0), u0)
            dim = len(u0)
            err_u = max(
                abs(ut_u[r][c] - (1.0 + 0j if r == c else 0j))
                for r in range(dim)
                for c in range(dim)
            )
            det_u = det_2x2(u0) if dim == 2 else det_3x3(u0)
            err_det = abs(det_u - (1.0 + 0j))
            if err_u > max_ortogonalidad_err:
                max_ortogonalidad_err = err_u
            if err_det > max_det_err:
                max_det_err = err_det

        tr_media = sum(trazas) / len(trazas)
        def_media = sum(defectos) / len(defectos)
        energia_plaqueta_ef = beta_t * def_media

        serie.append({
            "paso": n,
            "t": round(t, 4),
            "temperatura_t": round(temp_t, 6),
            "beta_t": round(beta_t, 6),
            "traza_normalizada_media": round(tr_media, 6),
            "defecto_plaqueta_medio": round(def_media, 6),
            "energia_plaqueta_beta_x_defecto": round(energia_plaqueta_ef, 6),
            "acople_plaqueta_4d_escalar": round(acople_4d, 6),
            "dentro_de_menos1_a_1": all(-1.0 <= x <= 1.0 for x in trazas),
            "defecto_en_0_a_2": all(0.0 <= d <= 2.0 for d in defectos),
            "max_err_unitariedad": round(max_ortogonalidad_err, 8),
            "max_err_det1": round(max_det_err, 8),
        })

    return {
        "grupo": grupo,
        "escala_factor": round(escala_factor, 8),
        "pasos": pasos,
        "dt": dt,
        "muestras_por_paso": muestras_por_paso,
        "todos_pasos_en_menos1_a_1": all(item["dentro_de_menos1_a_1"] for item in serie),
        "todos_defectos_en_0_a_2": all(item["defecto_en_0_a_2"] for item in serie),
        "resumen": {
            "traza_norm_inicial": serie[0]["traza_normalizada_media"],
            "traza_norm_final": serie[-1]["traza_normalizada_media"],
            "defecto_medio_inicial": serie[0]["defecto_plaqueta_medio"],
            "defecto_medio_final": serie[-1]["defecto_plaqueta_medio"],
            "energia_plaqueta_final": serie[-1]["energia_plaqueta_beta_x_defecto"],
            "acople_4d_escalar_final": serie[-1]["acople_plaqueta_4d_escalar"],
        },
        "serie": serie,
    }


def evaluar_refinamiento_sun(
    grupo: str,
    escala_factor: float = PHI,
    espaciado_inicial: float = 0.5,
    factor_ref: float = 0.5,
    alpha_ref: float = 1.0,
    niveles: int = 5,
    t_objetivo: float = 4.0,
    muestras: int = 32,
    seed: int = 20261204,
) -> list[dict]:
    """Evalúa SU(N) en `t_objetivo` reduciendo el espaciado a_m = a_0 * factor_ref^m
    y reescalando el acoplamiento de plaqueta por (a_0 / a_m)^alpha_ref."""
    rng = random.Random(seed)
    gen_fn = random_su2 if grupo == "SU(2)" else random_su3
    temp_t = temperatura_en_tiempo(t_objetivo)
    beta_t = 1.0 / temp_t
    pesos = pesos_4d_en_tiempo(t_objetivo, temp_t, escala_factor)
    acople_4d = acoplamiento_plaqueta_4d(pesos, beta_t, escala_factor)

    a_actual = espaciado_inicial
    resultados = []
    for m in range(niveles):
        ruido = min(1.2, max(0.02, 0.35 * temp_t * a_actual))
        trazas = []
        defectos = []
        for _ in range(muestras):
            tr_p, def_p = traza_plaqueta_sun(
                gen_fn(rng, ruido),
                gen_fn(rng, ruido),
                gen_fn(rng, ruido),
                gen_fn(rng, ruido),
            )
            trazas.append(tr_p)
            defectos.append(def_p)

        tr_media = sum(trazas) / len(trazas)
        def_media = sum(defectos) / len(defectos)
        energia_ef = beta_t * def_media
        factor_comp = (espaciado_inicial / a_actual) ** alpha_ref
        acople_reescalado = energia_ef * factor_comp

        resultados.append({
            "nivel_refinamiento": m,
            "espaciado_a": round(a_actual, 8),
            "factor_compensacion_a": round(factor_comp, 6),
            "t": t_objetivo,
            "temperatura_t": round(temp_t, 6),
            "beta_t": round(beta_t, 6),
            "traza_normalizada_media": round(tr_media, 6),
            "defecto_plaqueta_medio": round(def_media, 6),
            "energia_plaqueta_beta_x_defecto": round(energia_ef, 6),
            "acople_plaqueta_reescalado": round(acople_reescalado, 6),
            "acople_plaqueta_4d_escalar": round(acople_4d, 6),
            "diferencia_abs_energia_vs_acople": round(abs(energia_ef - acople_4d), 6),
            "diferencia_reescalado_vs_acople4d": round(abs(acople_reescalado - acople_4d), 6),
            "compatible_lean_traza_y_defecto": (
                all(-1.0 <= x <= 1.0 for x in trazas) and all(0.0 <= d <= 2.0 for d in defectos)
            ),
        })
        a_actual = a_actual * factor_ref

    return resultados


def main():
    su2_phi = evaluar_grupo_sun("SU(2)", escala_factor=PHI, seed=101)
    su3_phi = evaluar_grupo_sun("SU(3)", escala_factor=PHI, seed=202)
    su2_uno = evaluar_grupo_sun("SU(2)", escala_factor=1.0, seed=101)
    su3_uno = evaluar_grupo_sun("SU(3)", escala_factor=1.0, seed=202)

    refinamientos = {
        "SU2_phi": evaluar_refinamiento_sun("SU(2)", escala_factor=PHI, alpha_ref=1.0, seed=101),
        "SU3_phi": evaluar_refinamiento_sun("SU(3)", escala_factor=PHI, alpha_ref=1.0, seed=202),
        "SU2_escala_1": evaluar_refinamiento_sun("SU(2)", escala_factor=1.0, alpha_ref=1.0, seed=101),
        "SU3_escala_1": evaluar_refinamiento_sun("SU(3)", escala_factor=1.0, alpha_ref=1.0, seed=202),
    }

    salida = {
        "SU2_phi": su2_phi,
        "SU3_phi": su3_phi,
        "SU2_escala_1": su2_uno,
        "SU3_escala_1": su3_uno,
        "refinamientos_espaciado": refinamientos,
    }
    out_path = Path("docs/plaqueta_sun_comparativa.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(salida, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    for nombre, rep in [("SU(2) [φ]", su2_phi), ("SU(3) [φ]", su3_phi), ("SU(2) [1.0]", su2_uno), ("SU(3) [1.0]", su3_uno)]:
        r = rep["resumen"]
        ref_last = refinamientos[
            {"SU(2) [φ]": "SU2_phi", "SU(3) [φ]": "SU3_phi", "SU(2) [1.0]": "SU2_escala_1", "SU(3) [1.0]": "SU3_escala_1"}[nombre]
        ][-1]
        print(
            f"{nombre:11s} | def_fin: {r['defecto_medio_final']} "
            f"| beta*def_fin: {r['energia_plaqueta_final']} vs acople4d: {r['acople_4d_escalar_final']} "
            f"| ref_a={ref_last['espaciado_a']}: sin_comp={ref_last['energia_plaqueta_beta_x_defecto']} -> reescalado(a=1)={ref_last['acople_plaqueta_reescalado']}"
        )
    print(f"Guardado en: {out_path}")


if __name__ == "__main__":
    main()
