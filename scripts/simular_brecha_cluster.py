import json
import math
from pathlib import Path

REPO = Path.home() / "repo_petruska_fenix"
OUT_JSON = REPO / "docs" / "brecha_cluster_ym.json"


def simular_cluster(
    brechas: list[float] | None = None,
    a: float = 0.5,
    amplitud_c: float = 0.8,
    separaciones: list[int] | None = None,
):
    if brechas is None:
        brechas = [0.20, 0.50, 0.90, 1.40]
    if separaciones is None:
        separaciones = [0, 2, 4, 8, 12, 16, 24]

    assert a > 0.0 and amplitud_c >= 0.0
    assert all(d > 0.0 for d in brechas)
    assert all(s >= 0 for s in separaciones)

    series = []
    for delta in brechas:
        r = math.exp(-a * delta)
        puntos = []
        for d in separaciones:
            cota_cluster = amplitud_c * (r ** d)
            # Modelo ilustrativo de correlacion conectada alternante acotada por la cota
            signo = -1.0 if (d % 2 == 1) else 1.0
            corr_conectada = signo * 0.75 * cota_cluster
            puntos.append({
                "separacion_d": d,
                "distancia_euclidea": round(d * a, 6),
                "correlacion_conectada": corr_conectada,
                "cota_exponencial": cota_cluster,
            })
        series.append({
            "delta": delta,
            "tasa_r": r,
            "puntos": puntos,
        })

    salida = {
        "a": a,
        "amplitud_c": amplitud_c,
        "separaciones": separaciones,
        "series_por_brecha": series,
    }
    OUT_JSON.write_text(json.dumps(salida, indent=2), encoding="utf-8")
    print("delta | r        | cota(d=0) | cota(d=8) | cota(d=16)")
    for s in series:
        p_map = {p["separacion_d"]: p["cota_exponencial"] for p in s["puntos"]}
        print(
            f"{s['delta']:<5.2f} | {s['tasa_r']:<8.6f} | "
            f"{p_map.get(0, 0.0):<9.6f} | {p_map.get(8, 0.0):<9.6f} | {p_map.get(16, 0.0):<9.6f}"
        )
    print(f"Guardado en: {OUT_JSON}")


if __name__ == "__main__":
    simular_cluster()
