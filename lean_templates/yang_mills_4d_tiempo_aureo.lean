import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.Field.Basic

namespace PetruskaFenix.YM4D

/-- Proporción áurea φ = (1 + √5) / 2. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

lemma sqrt_five_pos : 0 < Real.sqrt 5 :=
  Real.sqrt_pos.mpr (by norm_num)

lemma phi_pos : 0 < phi := by
  unfold phi
  have h1 : 0 < 1 + Real.sqrt 5 := by linarith [sqrt_five_pos]
  linarith

lemma phi_gt_one : 1 < phi := by
  unfold phi
  have hsqrt : (1 : ℝ) < Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  linarith

/-- Estado temporal, térmico y dimensional en 4D indexado por `Fin 4` y tiempo `t`. -/
structure EstadoYM4DTiempo where
  /-- Instante/parámetro temporal `t`. -/
  tiempo : ℝ
  /-- Temperatura efectiva `T(t)` en el instante `t`. -/
  temperatura : ℝ
  /-- Temperatura de referencia o estado inicial `T_0`. -/
  temperaturaRef : ℝ
  /-- Pesos de las 4 dimensiones en el instante `t`. -/
  pesoDim : Fin 4 → ℝ
  /-- Componente de relajación temporal hacia el régimen asintótico. -/
  relajacionT : ℝ
  /-- Acoplamiento simultáneo de las 4 dimensiones en el instante `t`. -/
  acople4D : ℝ
  /-- Brecha espectral efectiva en el instante `t`. -/
  brecha : ℝ
  /-- Cota mínima garantizada de brecha. -/
  brechaMin : ℝ
  /-- Factor de decaimiento por paso discreto `r ∈ (0, 1)`. -/
  tasaDecaimiento : ℝ
  /-- Amplitud inicial del correlador. -/
  amplitud : ℝ
  hTiempoNonneg : 0 ≤ tiempo
  hTempPos : 0 < temperatura
  hTempRefPos : 0 < temperaturaRef
  hPesoNonneg : ∀ i, 0 ≤ pesoDim i
  hBrechaMinPos : 0 < brechaMin
  hBrechaCota : brechaMin ≤ brecha
  hBrechaTrunc : brecha = max brechaMin (relajacionT + acople4D)
  hTasaPos : 0 < tasaDecaimiento
  hTasaLtOne : tasaDecaimiento < 1
  hAmplitudNonneg : 0 ≤ amplitud

/-- Brecha bruta antes de aplicar el umbral mínimo garantizado `brechaMin`. -/
def brechaBruta (est : EstadoYM4DTiempo) : ℝ :=
  est.relajacionT + est.acople4D

/-- Correlador acotado tras `n` pasos con tasa `r` y amplitud `C`. -/
noncomputable def correladorPaso (est : EstadoYM4DTiempo) (n : ℕ) : ℝ :=
  est.amplitud * (est.tasaDecaimiento ^ n)

/-- Margen positivo de la brecha efectiva sobre la cota mínima garantizada. -/
def margenBrecha (est : EstadoYM4DTiempo) : ℝ :=
  est.brecha - est.brechaMin

/-- La temperatura efectiva permanece estrictamente positiva. -/
lemma temperatura_positiva (est : EstadoYM4DTiempo) : 0 < est.temperatura :=
  est.hTempPos

/-- La brecha efectiva permanece estrictamente positiva en todo estado válido. -/
lemma brecha_positiva (est : EstadoYM4DTiempo) : 0 < est.brecha :=
  lt_of_lt_of_le est.hBrechaMinPos est.hBrechaCota

/-- El margen sobre `brechaMin` es siempre no negativo. -/
lemma margen_no_negativo (est : EstadoYM4DTiempo) : 0 ≤ margenBrecha est := by
  unfold margenBrecha
  linarith [est.hBrechaCota]

/-- La brecha truncada nunca queda por debajo de `brechaBruta`. -/
lemma brecha_ge_bruta (est : EstadoYM4DTiempo) : brechaBruta est ≤ est.brecha := by
  unfold brechaBruta
  rw [est.hBrechaTrunc]
  exact le_max_right _ _

/-- La brecha truncada nunca queda por debajo de `brechaMin`. -/
lemma brecha_ge_min (est : EstadoYM4DTiempo) : est.brechaMin ≤ est.brecha := by
  rw [est.hBrechaTrunc]
  exact le_max_left _ _

/-- Potencia estrictamente positiva de la tasa de decaimiento. -/
lemma tasa_pow_pos (est : EstadoYM4DTiempo) (n : ℕ) : 0 < est.tasaDecaimiento ^ n :=
  pow_pos est.hTasaPos n

/-- La potencia de la tasa de decaimiento `r ∈ (0, 1)` está acotada superiormente por `1`
    en cualquier paso `n`. -/
lemma tasa_pow_le_one (est : EstadoYM4DTiempo) (n : ℕ) : est.tasaDecaimiento ^ n ≤ 1 :=
  pow_le_one₀ (le_of_lt est.hTasaPos) (le_of_lt est.hTasaLtOne)

/-- Para `0 ≤ r ≤ 1` y `n ≤ m`, se cumple `r ^ m ≤ r ^ n`. -/
lemma tasa_pow_antitono_de_le (est : EstadoYM4DTiempo) {n m : ℕ} (hnm : n ≤ m) :
    est.tasaDecaimiento ^ m ≤ est.tasaDecaimiento ^ n :=
  pow_le_pow_of_le_one (le_of_lt est.hTasaPos) (le_of_lt est.hTasaLtOne) hnm

/-- Compara `correladorPaso` tras `m` pasos frente a `n` pasos cuando `n ≤ m`. -/
lemma correlador_paso_mono_antitono (est : EstadoYM4DTiempo) {n m : ℕ} (hnm : n ≤ m) :
    correladorPaso est m ≤ correladorPaso est n := by
  unfold correladorPaso
  exact mul_le_mul_of_nonneg_left (tasa_pow_antitono_de_le est hnm) est.hAmplitudNonneg

/-- Teorema de decaimiento acotado: en cualquier paso `n`, `correladorPaso` es no negativo
    y queda acotado superiormente por la amplitud inicial `est.amplitud`. -/
theorem correlador_acotado_por_amplitud (est : EstadoYM4DTiempo) (n : ℕ) :
    0 ≤ correladorPaso est n ∧ correladorPaso est n ≤ est.amplitud := by
  unfold correladorPaso
  constructor
  · exact mul_nonneg est.hAmplitudNonneg (le_of_lt (tasa_pow_pos est n))
  · have hmul : est.amplitud * est.tasaDecaimiento ^ n ≤ est.amplitud * 1 :=
      mul_le_mul_of_nonneg_left (tasa_pow_le_one est n) est.hAmplitudNonneg
    simpa using hmul

/-- Al avanzar un paso (`n + 1`), el correlador estrictamente decrece si `amplitud > 0`. -/
lemma correlador_paso_estricto_decreciente (est : EstadoYM4DTiempo) (n : ℕ)
    (hAmp : 0 < est.amplitud) :
    correladorPaso est (n + 1) < correladorPaso est n := by
  unfold correladorPaso
  have hpow_lt : est.tasaDecaimiento ^ (n + 1) < est.tasaDecaimiento ^ n := by
    rw [pow_succ]
    have hmul : est.tasaDecaimiento ^ n * est.tasaDecaimiento < est.tasaDecaimiento ^ n * 1 :=
      mul_lt_mul_of_pos_left est.hTasaLtOne (tasa_pow_pos est n)
    simpa using hmul
  simpa [mul_comm] using mul_lt_mul_of_pos_right hpow_lt hAmp

end PetruskaFenix.YM4D
