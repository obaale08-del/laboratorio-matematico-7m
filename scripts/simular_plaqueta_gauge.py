import cmath
import json
import math
from pathlib import Path

REPO = Path.home() / "repo_petruska_fenix"
OUT_JSON = REPO / "docs" / "plaqueta_gauge_ym.json"


def mat_mul(A, B):
    return [
        [
            A[0][0] * B[0][0] + A[0][1] * B[1][0],
            A[0][0] * B[0][1] + A[0][1] * B[1][1],
        ],
        [
            A[1][0] * B[0][0] + A[1][1] * B[1][0],
            A[1][0] * B[0][1] + A[1][1] * B[1][1],
        ],
    ]


def su2_elem(theta: float, nx: float, ny: float, nz: float):
    # U = cos(theta)*I + i * sin(theta) * (nx*sigma_x + ny*sigma_y + nz*sigma_z)
    norm = math.sqrt(nx * nx + ny * ny + nz * nz)
    nx, ny, nz = nx / norm, ny / norm, nz / norm
    c = math.cos(theta)
    s = math.sin(theta)
    i = 1j
    return [
        [c + i * s * nz, i * s * (nx - i * ny)],
        [i * s * (nx + i * ny), c - i * s * nz],
    ]


def su2_inv(U):
    # Para U in SU(2), U^{-1} = U^dagger
    return [
        [U[0][0].conjugate(), U[1][0].conjugate()],
        [U[0][1].conjugate(), U[1][1].conjugate()],
    ]


def norm_traza_real(P) -> float:
    # (1/2) Re Tr(P), normalizada a 1.0 cuando P = I_2
    return 0.5 * (P[0][0] + P[1][1]).real


def simular_plaqueta():
    # 4 enlaces de la plaqueta
    U01 = su2_elem(0.25, 1.0, 0.2, -0.4)
    U12 = su2_elem(0.40, -0.3, 1.0, 0.5)
    U23 = su2_elem(-0.15, 0.6, -0.5, 0.8)
    U30 = su2_elem(0.30, -0.7, 0.4, 0.2)

    P = mat_mul(mat_mul(mat_mul(U01, U12), U23), U30)

    # 4 transformaciones gauge locales distintas en los vértices
    g0 = su2_elem(0.70, 0.5, -0.8, 0.3)
    g1 = su2_elem(-0.55, 0.2, 0.9, -0.4)
    g2 = su2_elem(1.10, -0.6, 0.1, 0.7)
    g3 = su2_elem(0.15, 0.8, 0.3, -0.9)

    U01_p = mat_mul(mat_mul(g0, U01), su2_inv(g1))
    U12_p = mat_mul(mat_mul(g1, U12), su2_inv(g2))
    U23_p = mat_mul(mat_mul(g2, U23), su2_inv(g3))
    U30_p = mat_mul(mat_mul(g3, U30), su2_inv(g0))

    P_p = mat_mul(mat_mul(mat_mul(U01_p, U12_p), U23_p), U30_p)
    P_conj_g0 = mat_mul(mat_mul(g0, P), su2_inv(g0))

    tr_orig = norm_traza_real(P)
    tr_gauge = norm_traza_real(P_p)
    diff_traza = abs(tr_gauge - tr_orig)

    diff_conjugacion = max(
        abs(P_p[r][c] - P_conj_g0[r][c]) for r in range(2) for c in range(2)
    )
    diff_identidad_gauge = max(
        abs(U01_p[r][c] - U01[r][c]) for r in range(2) for c in range(2)
    )

    salida = {
        "traza_normalizada_original": tr_orig,
        "traza_normalizada_transformada": tr_gauge,
        "diferencia_absoluta_traza": diff_traza,
        "max_diff_P_prime_vs_g0_P_g0_inv": diff_conjugacion,
        "max_diff_enlace_U01_prime_vs_U01": diff_identidad_gauge,
        "invariante_gauge_numerico": diff_traza < 1e-12 and diff_conjugacion < 1e-12,
    }
    OUT_JSON.write_text(json.dumps(salida, indent=2), encoding="utf-8")
    print(f"Traza orig: {tr_orig:.12f} | Traza gauge: {tr_gauge:.12f} | |diff_traza|={diff_traza:.2e}")
    print(f"|P' - g0 P g0^-1|_max={diff_conjugacion:.2e} | |U01' - U01|_max={diff_identidad_gauge:.6f}")
    print(f"Guardado en: {OUT_JSON}")


if __name__ == "__main__":
    simular_plaqueta()
