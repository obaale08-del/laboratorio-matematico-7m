import json
import math
from pathlib import Path

REPO = Path.home() / "repo_petruska_fenix"
OUT_JSON = REPO / "docs" / "escala_continuo_ym.json"


def simular_escala_continuo(
    pasos_a: list[float] | None = None,
    tamanos_n: list[int] | None = None,
    tiempo_euclideo_objetivo: float = 10.0,
    delta_base: float = 0.25,
    brecha_excitada_1: float = 0.65,
    incremento_brecha: float = 0.25,
):
    if pasos_a is None:
        pasos_a = [0.5, 0.25, 0.1, 0.05]
    if tamanos_n is None:
        tamanos_n = [4, 8, 16, 32]

    assert all(a > 0.0 for a in pasos_a)
    assert all(n >= 2 for n in tamanos_n)
    assert tiempo_euclideo_objetivo > 0.0

    resultados = []
    for n_modos in tamanos_n:
        brechas = [delta_base + i * incremento_brecha for i in range(n_modos)]
        # Pesos normalizados decrecientes en modos altos
        pesos_crudos = [1.0 / ((i + 1) ** 1.3) for i in range(n_modos)]
        suma_pesos = sum(pesos_crudos)
        pesos = [w / suma_pesos for w in pesos_crudos]

        fila_n = {
            "N": n_modos,
            "delta_0": brechas[0],
            "delta_1": brechas[1],
            "refinamientos_a": [],
        }
        for a in pasos_a:
            pasos_t = max(1, math.ceil(tiempo_euclideo_objetivo / a))
            tau_real = pasos_t * a
            tasas = [math.exp(-a * d) for d in brechas]
            c0, r0 = pesos[0], tasas[0]
            residuo_en_tau = sum(
                (pesos[i] * (tasas[i] ** pasos_t)) / (c0 * (r0 ** pasos_t))
                for i in range(1, n_modos)
            )
            fila_n["refinamientos_a"].append({
                "a": a,
                "pasos_t": pasos_t,
                "tiempo_euclideo": round(tau_real, 6),
                "residuo_excitado": residuo_en_tau,
            })
        resultados.append(fila_n)

    salida = {
        "tiempo_euclideo_objetivo": tiempo_euclideo_objetivo,
        "pasos_a": pasos_a,
        "tamanos_n": tamanos_n,
        "resultados": resultados,
    }
    OUT_JSON.write_text(json.dumps(salida, indent=2), encoding="utf-8")
    print(f"tau_objetivo={tiempo_euclideo_objetivo} | Guardado en: {OUT_JSON}")
    for r in resultados:
        muestra = ", ".join(
            f"a={x['a']}: t={x['pasos_t']}, res={x['residuo_excitado']:.3e}"
            for x in r["refinamientos_a"]
        )
        print(f"N={r['N']:<2} -> {muestra}")


if __name__ == "__main__":
    simular_escala_continuo()
