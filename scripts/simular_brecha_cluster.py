import json
import math
from pathlib import Path

REPO = Path.home() / "repo_petruska_fenix"
OUT_JSON = REPO / "docs" / "brecha_cluster_ym.json"


def separacion_minima_bajo_umbral(
    amplitud_c: float,
    tasa_r: float,
    umbral_eps: float,
    max_d: int = 10000,
) -> int | None:
    if amplitud_c <= umbral_eps:
        return 0
    if tasa_r <= 0.0 or tasa_r >= 1.0 or amplitud_c == 0.0:
        return None
    for d in range(1, max_d + 1):
        if amplitud_c * (tasa_r ** d) <= umbral_eps:
            return d
    return None


def simular_cluster(
    brechas: list[float] | None = None,
    a: float = 0.5,
    amplitud_c: float = 0.8,
    separaciones: list[int] | None = None,
    umbral_eps: float = 0.01,
    max_d_busqueda: int = 10000,
):
    if brechas is None:
        brechas = [0.20, 0.50, 0.90, 1.40]
    if separaciones is None:
        separaciones = [0, 2, 4, 8, 12, 16, 24]

    assert a > 0.0 and amplitud_c >= 0.0 and umbral_eps > 0.0
    assert all(d > 0.0 for d in brechas)
    assert all(s >= 0 for s in separaciones)

    series = []
    for delta in brechas:
        r = math.exp(-a * delta)
        d_min = separacion_minima_bajo_umbral(amplitud_c, r, umbral_eps, max_d_busqueda)
        puntos = []
        for d in separaciones:
            cota_cluster = amplitud_c * (r ** d)
            signo = -1.0 if (d % 2 == 1) else 1.0
            corr_conectada = signo * 0.75 * cota_cluster
            puntos.append({
                "separacion_d": d,
                "distancia_euclidea": round(d * a, 6),
                "correlacion_conectada": corr_conectada,
                "cota_exponencial": cota_cluster,
                "bajo_umbral_eps": cota_cluster <= umbral_eps,
            })
        series.append({
            "delta": delta,
            "tasa_r": r,
            "d_min_umbral": d_min,
            "distancia_euclidea_min_umbral": round(d_min * a, 6) if d_min is not None else None,
            "puntos": puntos,
        })

    salida = {
        "a": a,
        "amplitud_c": amplitud_c,
        "umbral_eps": umbral_eps,
        "separaciones": separaciones,
        "series_por_brecha": series,
    }
    OUT_JSON.write_text(json.dumps(salida, indent=2), encoding="utf-8")
    print(f"umbral_eps={umbral_eps} | delta | r        | d_min | cota(d=8)")
    for s in series:
        p_map = {p["separacion_d"]: p["cota_exponencial"] for p in s["puntos"]}
        d_min_str = str(s["d_min_umbral"]) if s["d_min_umbral"] is not None else "N/A"
        print(
            f"{'':<{len(f'umbral_eps={umbral_eps} | ')}}"
            f"{s['delta']:<5.2f} | {s['tasa_r']:<8.6f} | {d_min_str:<5} | {p_map.get(8, 0.0):<9.6f}"
        )
    print(f"Guardado en: {OUT_JSON}")


if __name__ == "__main__":
    simular_cluster()
