import json
from pathlib import Path

REPO = Path.home() / "repo_petruska_fenix"
IN_JSON = REPO / "docs" / "convergencia_asintotica_ym.json"
OUT_JSON = REPO / "docs" / "brecha_cota_delta1_ym.json"


def _resumen_estadistico(valores: list[int | float]) -> dict:
    if not valores:
        return {"min": None, "max": None, "promedio": None, "n_umbrales_validos": 0}
    return {
        "min": round(min(valores), 6),
        "max": round(max(valores), 6),
        "promedio": round(sum(valores) / len(valores), 6),
        "n_umbrales_validos": len(valores),
    }


def calcular_brechas(in_path: Path = IN_JSON, out_path: Path = OUT_JSON):
    datos = json.loads(in_path.read_text(encoding="utf-8"))
    barrido_d1 = datos.get("barrido_delta1", [])
    assert barrido_d1, "No se encontro 'barrido_delta1' en el JSON; ejecuta simular_convergencia_asintotica.py primero."

    resumen = []
    print("Delta1 | eps    | t_ex | t_cota | dt (cota-ex) | tau_ex   | tau_cota | dtau (cota-ex)")
    for entrada in barrido_d1:
        d1 = entrada["delta1"]
        umbrales = entrada.get("umbrales", {})
        filas_eps = {}
        lista_dt = []
        lista_dtau = []

        for eps_str, info in umbrales.items():
            t_ex = info.get("paso_exacto")
            t_cota = info.get("paso_cota_geometrica")
            tau_ex = info.get("tiempo_euclideo_exacto")
            tau_cota = info.get("tiempo_euclideo_cota")

            dt = (t_cota - t_ex) if (t_ex is not None and t_cota is not None) else None
            dtau = (
                round(tau_cota - tau_ex, 6)
                if (tau_ex is not None and tau_cota is not None)
                else None
            )

            if dt is not None:
                lista_dt.append(dt)
            if dtau is not None:
                lista_dtau.append(dtau)

            filas_eps[eps_str] = {
                "paso_exacto": t_ex,
                "paso_cota_geometrica": t_cota,
                "diff_pasos_t": dt,
                "tiempo_euclideo_exacto": tau_ex,
                "tiempo_euclideo_cota": tau_cota,
                "diff_tiempo_euclideo_tau": dtau,
            }

            print(
                f"{d1:<6.2f} | {eps_str:<6} | {str(t_ex):<4} | {str(t_cota):<6} | "
                f"{str(dt):<12} | {str(tau_ex):<8} | {str(tau_cota):<8} | {str(dtau)}"
            )

        stats_dt = _resumen_estadistico(lista_dt)
        stats_dtau = _resumen_estadistico(lista_dtau)

        resumen.append({
            "delta1": d1,
            "delta_relativa_1_0": entrada.get("delta_relativa_1_0"),
            "razon_q1": entrada.get("razon_q1"),
            "estadisticas_dt": stats_dt,
            "estadisticas_dtau": stats_dtau,
            "diferencias_por_umbral": filas_eps,
        })

    print("\n--- RESUMEN POR DELTA_1 (min / max / promedio) ---")
    print("Delta1 | dt_min | dt_max | dt_prom  | dtau_min | dtau_max | dtau_prom")
    for r in resumen:
        sdt = r["estadisticas_dt"]
        sdtau = r["estadisticas_dtau"]
        print(
            f"{r['delta1']:<6.2f} | {str(sdt['min']):<6} | {str(sdt['max']):<6} | "
            f"{str(sdt['promedio']):<8} | {str(sdtau['min']):<8} | {str(sdtau['max']):<8} | "
            f"{str(sdtau['promedio'])}"
        )

    out_path.write_text(json.dumps(resumen, indent=2), encoding="utf-8")
    print(f"\nGuardado en: {out_path}")


if __name__ == "__main__":
    calcular_brechas()
