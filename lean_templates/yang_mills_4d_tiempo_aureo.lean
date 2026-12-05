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
  tiempo : ℝ
  temperatura : ℝ
  temperaturaRef : ℝ
  pesoDim : Fin 4 → ℝ
  relajacionT : ℝ
  acople4D : ℝ
  brecha : ℝ
  brechaMin : ℝ
  tasaDecaimiento : ℝ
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

/-- Extensión de plaqueta y paso de discretización `a > 0` con traza normalizada en `[-1, 1]`. -/
structure EstadoPlaquetaContinuo where
  base : EstadoYM4DTiempo
  espaciadoA : ℝ
  acoplePlaqueta : ℝ
  trazaNormalizada : ℝ
  hEspaciadoPos : 0 < espaciadoA
  hAcoplePlaquetaNonneg : 0 ≤ acoplePlaqueta
  hTrazaGeNegOne : -1 ≤ trazaNormalizada
  hTrazaLeOne : trazaNormalizada ≤ 1

/-- Datos de transición para avanzar un paso discreto desde `EstadoYM4DTiempo`. -/
structure ParametrosTransicion where
  dt : ℝ
  tempSiguiente : ℝ
  pesosSiguiente : Fin 4 → ℝ
  relajacionSiguiente : ℝ
  acopleSiguiente : ℝ
  tasaSiguiente : ℝ
  hDtNonneg : 0 ≤ dt
  hTempSigPos : 0 < tempSiguiente
  hPesosSigNonneg : ∀ i, 0 ≤ pesosSiguiente i
  hTasaSigPos : 0 < tasaSiguiente
  hTasaSigLtOne : tasaSiguiente < 1

def brechaBruta (est : EstadoYM4DTiempo) : ℝ :=
  est.relajacionT + est.acople4D

noncomputable def correladorPaso (est : EstadoYM4DTiempo) (n : ℕ) : ℝ :=
  est.amplitud * (est.tasaDecaimiento ^ n)

def margenBrecha (est : EstadoYM4DTiempo) : ℝ :=
  est.brecha - est.brechaMin

def defectoPlaqueta (pc : EstadoPlaquetaContinuo) : ℝ :=
  1 - pc.trazaNormalizada

/-- Acoplamiento de plaqueta reescalado mediante un factor de compensación `factorComp`. -/
def acoplePlaquetaReescalado (pc : EstadoPlaquetaContinuo) (factorComp : ℝ) : ℝ :=
  pc.acoplePlaqueta * defectoPlaqueta pc * factorComp

/-- Transición de estado paso a paso preservando `brechaMin`, positividad térmica y cotas. -/
def avanzarEstado (est : EstadoYM4DTiempo) (p : ParametrosTransicion) : EstadoYM4DTiempo where
  tiempo := est.tiempo + p.dt
  temperatura := p.tempSiguiente
  temperaturaRef := est.temperaturaRef
  pesoDim := p.pesosSiguiente
  relajacionT := p.relajacionSiguiente
  acople4D := p.acopleSiguiente
  brecha := max est.brechaMin (p.relajacionSiguiente + p.acopleSiguiente)
  brechaMin := est.brechaMin
  tasaDecaimiento := p.tasaSiguiente
  amplitud := est.amplitud
  hTiempoNonneg := add_nonneg est.hTiempoNonneg p.hDtNonneg
  hTempPos := p.hTempSigPos
  hTempRefPos := est.hTempRefPos
  hPesoNonneg := p.hPesosSigNonneg
  hBrechaMinPos := est.hBrechaMinPos
  hBrechaCota := le_max_left _ _
  hBrechaTrunc := rfl
  hTasaPos := p.hTasaSigPos
  hTasaLtOne := p.hTasaSigLtOne
  hAmplitudNonneg := est.hAmplitudNonneg

/-- Iteración de `n` pasos de transición a partir de un estado inicial. -/
def iterarEstado (est : EstadoYM4DTiempo) (p : ParametrosTransicion) : ℕ → EstadoYM4DTiempo
  | 0 => est
  | n + 1 => avanzarEstado (iterarEstado est p n) p

/-- Transición de plaqueta que avanza su estado base y conserva espaciado, acople y traza. -/
def avanzarPlaqueta (pc : EstadoPlaquetaContinuo) (p : ParametrosTransicion) :
    EstadoPlaquetaContinuo where
  base := avanzarEstado pc.base p
  espaciadoA := pc.espaciadoA
  acoplePlaqueta := pc.acoplePlaqueta
  trazaNormalizada := pc.trazaNormalizada
  hEspaciadoPos := pc.hEspaciadoPos
  hAcoplePlaquetaNonneg := pc.hAcoplePlaquetaNonneg
  hTrazaGeNegOne := pc.hTrazaGeNegOne
  hTrazaLeOne := pc.hTrazaLeOne

/-- Transición de refinamiento que reduce `espaciadoA` mediante `factorRef ∈ (0, 1)`
    y avanza el estado base con `p`. -/
def refinarPlaqueta (pc : EstadoPlaquetaContinuo) (p : ParametrosTransicion) (factorRef : ℝ)
    (hFactorPos : 0 < factorRef) (_hFactorLtOne : factorRef < 1) : EstadoPlaquetaContinuo where
  base := avanzarEstado pc.base p
  espaciadoA := pc.espaciadoA * factorRef
  acoplePlaqueta := pc.acoplePlaqueta
  trazaNormalizada := pc.trazaNormalizada
  hEspaciadoPos := mul_pos pc.hEspaciadoPos hFactorPos
  hAcoplePlaquetaNonneg := pc.hAcoplePlaquetaNonneg
  hTrazaGeNegOne := pc.hTrazaGeNegOne
  hTrazaLeOne := pc.hTrazaLeOne

/-- Iteración de `n` pasos de refinamiento con factor constante `factorRef ∈ (0, 1)`. -/
def iterarRefinamiento (pc : EstadoPlaquetaContinuo) (p : ParametrosTransicion) (factorRef : ℝ)
    (hFactorPos : 0 < factorRef) (_hFactorLtOne : factorRef < 1) : ℕ → EstadoPlaquetaContinuo
  | 0 => pc
  | n + 1 =>
    refinarPlaqueta (iterarRefinamiento pc p factorRef hFactorPos _hFactorLtOne n) p
      factorRef hFactorPos _hFactorLtOne

lemma temperatura_positiva (est : EstadoYM4DTiempo) : 0 < est.temperatura :=
  est.hTempPos

lemma brecha_positiva (est : EstadoYM4DTiempo) : 0 < est.brecha :=
  lt_of_lt_of_le est.hBrechaMinPos est.hBrechaCota

lemma margen_no_negativo (est : EstadoYM4DTiempo) : 0 ≤ margenBrecha est := by
  unfold margenBrecha
  linarith [est.hBrechaCota]

lemma brecha_ge_bruta (est : EstadoYM4DTiempo) : brechaBruta est ≤ est.brecha := by
  unfold brechaBruta
  rw [est.hBrechaTrunc]
  exact le_max_right _ _

lemma brecha_ge_min (est : EstadoYM4DTiempo) : est.brechaMin ≤ est.brecha := by
  rw [est.hBrechaTrunc]
  exact le_max_left _ _

lemma tasa_pow_pos (est : EstadoYM4DTiempo) (n : ℕ) : 0 < est.tasaDecaimiento ^ n :=
  pow_pos est.hTasaPos n

lemma tasa_pow_le_one (est : EstadoYM4DTiempo) (n : ℕ) : est.tasaDecaimiento ^ n ≤ 1 :=
  pow_le_one₀ (le_of_lt est.hTasaPos) (le_of_lt est.hTasaLtOne)

lemma tasa_pow_antitono_de_le (est : EstadoYM4DTiempo) {n m : ℕ} (hnm : n ≤ m) :
    est.tasaDecaimiento ^ m ≤ est.tasaDecaimiento ^ n :=
  pow_le_pow_of_le_one (le_of_lt est.hTasaPos) (le_of_lt est.hTasaLtOne) hnm

lemma correlador_paso_mono_antitono (est : EstadoYM4DTiempo) {n m : ℕ} (hnm : n ≤ m) :
    correladorPaso est m ≤ correladorPaso est n := by
  unfold correladorPaso
  exact mul_le_mul_of_nonneg_left (tasa_pow_antitono_de_le est hnm) est.hAmplitudNonneg

theorem correlador_acotado_por_amplitud (est : EstadoYM4DTiempo) (n : ℕ) :
    0 ≤ correladorPaso est n ∧ correladorPaso est n ≤ est.amplitud := by
  unfold correladorPaso
  constructor
  · exact mul_nonneg est.hAmplitudNonneg (le_of_lt (tasa_pow_pos est n))
  · have hmul : est.amplitud * est.tasaDecaimiento ^ n ≤ est.amplitud * 1 :=
      mul_le_mul_of_nonneg_left (tasa_pow_le_one est n) est.hAmplitudNonneg
    simpa using hmul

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

lemma correlador_paso_mono_estado (e1 e2 : EstadoYM4DTiempo) (n : ℕ)
    (hAmp : e1.amplitud ≤ e2.amplitud) (hr : e1.tasaDecaimiento ≤ e2.tasaDecaimiento) :
    correladorPaso e1 n ≤ correladorPaso e2 n := by
  unfold correladorPaso
  have hpow : e1.tasaDecaimiento ^ n ≤ e2.tasaDecaimiento ^ n :=
    pow_le_pow_left₀ (le_of_lt e1.hTasaPos) hr n
  exact mul_le_mul hAmp hpow (pow_nonneg (le_of_lt e1.hTasaPos) n) e2.hAmplitudNonneg

lemma brecha_base_le_con_plaqueta (pc : EstadoPlaquetaContinuo) :
    pc.base.brecha ≤ pc.base.brecha + pc.acoplePlaqueta :=
  le_add_of_nonneg_right pc.hAcoplePlaquetaNonneg

theorem correlador_plaqueta_acotado (pc : EstadoPlaquetaContinuo) (n : ℕ) :
    0 ≤ correladorPaso pc.base n ∧ correladorPaso pc.base n ≤ pc.base.amplitud :=
  correlador_acotado_por_amplitud pc.base n

theorem traza_normalizada_en_rango (pc : EstadoPlaquetaContinuo) :
    -1 ≤ pc.trazaNormalizada ∧ pc.trazaNormalizada ≤ 1 :=
  ⟨pc.hTrazaGeNegOne, pc.hTrazaLeOne⟩

lemma defecto_plaqueta_nonneg (pc : EstadoPlaquetaContinuo) :
    0 ≤ defectoPlaqueta pc := by
  unfold defectoPlaqueta
  linarith [pc.hTrazaLeOne]

lemma defecto_plaqueta_le_dos (pc : EstadoPlaquetaContinuo) :
    defectoPlaqueta pc ≤ 2 := by
  unfold defectoPlaqueta
  linarith [pc.hTrazaGeNegOne]

/-- Con un factor de compensación positivo `factorComp > 0`, el acoplamiento de plaqueta
    reescalado queda acotado en `[0, 2 * acoplePlaqueta * factorComp]`. -/
theorem acoplePlaquetaReescalado_acotado_pos (pc : EstadoPlaquetaContinuo) (factorComp : ℝ)
    (hCompPos : 0 < factorComp) :
    0 ≤ acoplePlaquetaReescalado pc factorComp ∧
      acoplePlaquetaReescalado pc factorComp ≤ 2 * pc.acoplePlaqueta * factorComp := by
  unfold acoplePlaquetaReescalado
  have hdef0 : 0 ≤ defectoPlaqueta pc := defecto_plaqueta_nonneg pc
  have hdef2 : defectoPlaqueta pc ≤ 2 := defecto_plaqueta_le_dos pc
  have hac_def0 : 0 ≤ pc.acoplePlaqueta * defectoPlaqueta pc :=
    mul_nonneg pc.hAcoplePlaquetaNonneg hdef0
  have hac_def2 : pc.acoplePlaqueta * defectoPlaqueta pc ≤ pc.acoplePlaqueta * 2 :=
    mul_le_mul_of_nonneg_left hdef2 pc.hAcoplePlaquetaNonneg
  constructor
  · exact mul_nonneg hac_def0 (le_of_lt hCompPos)
  · have hmul : pc.acoplePlaqueta * defectoPlaqueta pc * factorComp ≤
        (pc.acoplePlaqueta * 2) * factorComp :=
      mul_le_mul_of_nonneg_right hac_def2 (le_of_lt hCompPos)
    linarith

lemma avanzarEstado_preserva_brechaMin (est : EstadoYM4DTiempo) (p : ParametrosTransicion) :
    (avanzarEstado est p).brechaMin = est.brechaMin :=
  rfl

lemma avanzarEstado_amplitud_eq (est : EstadoYM4DTiempo) (p : ParametrosTransicion) :
    (avanzarEstado est p).amplitud = est.amplitud :=
  rfl

lemma iterarEstado_amplitud_eq (est : EstadoYM4DTiempo) (p : ParametrosTransicion) (n : ℕ) :
    (iterarEstado est p n).amplitud = est.amplitud := by
  induction n with
  | zero => rfl
  | succ k ih => simpa [iterarEstado, avanzarEstado] using ih

lemma avanzarEstado_brecha_ge_min (est : EstadoYM4DTiempo) (p : ParametrosTransicion) :
    est.brechaMin ≤ (avanzarEstado est p).brecha := by
  unfold avanzarEstado
  exact le_max_left _ _

lemma avanzarEstado_temperatura_pos (est : EstadoYM4DTiempo) (p : ParametrosTransicion) :
    0 < (avanzarEstado est p).temperatura :=
  p.hTempSigPos

lemma avanzarEstado_tiempo_mono (est : EstadoYM4DTiempo) (p : ParametrosTransicion) :
    est.tiempo ≤ (avanzarEstado est p).tiempo := by
  unfold avanzarEstado
  exact le_add_of_nonneg_right p.hDtNonneg

lemma iterarEstado_brechaMin_eq (est : EstadoYM4DTiempo) (p : ParametrosTransicion) (n : ℕ) :
    (iterarEstado est p n).brechaMin = est.brechaMin := by
  induction n with
  | zero => rfl
  | succ k ih => simpa [iterarEstado, avanzarEstado] using ih

theorem iterarEstado_estabilidad_n (est : EstadoYM4DTiempo) (p : ParametrosTransicion) (n : ℕ) :
    0 < (iterarEstado est p n).temperatura ∧ est.brechaMin ≤ (iterarEstado est p n).brecha := by
  induction n with
  | zero => exact ⟨est.hTempPos, est.hBrechaCota⟩
  | succ k _ =>
    constructor
    · exact p.hTempSigPos
    · simp only [iterarEstado, avanzarEstado]
      rw [← iterarEstado_brechaMin_eq]
      exact le_max_left _ _

theorem iterarEstado_correlador_acotado (est : EstadoYM4DTiempo) (p : ParametrosTransicion)
    (n k : ℕ) :
    0 ≤ correladorPaso (iterarEstado est p n) k ∧
      correladorPaso (iterarEstado est p n) k ≤ est.amplitud := by
  have h := correlador_acotado_por_amplitud (iterarEstado est p n) k
  rw [iterarEstado_amplitud_eq] at h
  exact h

theorem avanzarPlaqueta_conserva_cotas (pc : EstadoPlaquetaContinuo) (p : ParametrosTransicion) :
    pc.base.brechaMin ≤ (avanzarPlaqueta pc p).base.brecha ∧
      0 ≤ defectoPlaqueta (avanzarPlaqueta pc p) ∧
      defectoPlaqueta (avanzarPlaqueta pc p) ≤ 2 := by
  refine ⟨?_, defecto_plaqueta_nonneg (avanzarPlaqueta pc p),
    defecto_plaqueta_le_dos (avanzarPlaqueta pc p)⟩
  exact avanzarEstado_brecha_ge_min pc.base p

lemma refinarPlaqueta_reduce_espaciado (pc : EstadoPlaquetaContinuo) (p : ParametrosTransicion)
    (factorRef : ℝ) (hFactorPos : 0 < factorRef) (hFactorLtOne : factorRef < 1) :
    0 < (refinarPlaqueta pc p factorRef hFactorPos hFactorLtOne).espaciadoA ∧
      (refinarPlaqueta pc p factorRef hFactorPos hFactorLtOne).espaciadoA < pc.espaciadoA := by
  refine ⟨mul_pos pc.hEspaciadoPos hFactorPos, ?_⟩
  exact mul_lt_of_lt_one_right pc.hEspaciadoPos hFactorLtOne

theorem refinarPlaqueta_preserva_brecha_y_correlador (pc : EstadoPlaquetaContinuo)
    (p : ParametrosTransicion) (factorRef : ℝ)
    (hFactorPos : 0 < factorRef) (hFactorLtOne : factorRef < 1) (k : ℕ) :
    pc.base.brechaMin ≤ (refinarPlaqueta pc p factorRef hFactorPos hFactorLtOne).base.brecha ∧
      0 ≤ correladorPaso (refinarPlaqueta pc p factorRef hFactorPos hFactorLtOne).base k ∧
      correladorPaso (refinarPlaqueta pc p factorRef hFactorPos hFactorLtOne).base k ≤
        pc.base.amplitud ∧
      0 ≤ defectoPlaqueta (refinarPlaqueta pc p factorRef hFactorPos hFactorLtOne) ∧
      defectoPlaqueta (refinarPlaqueta pc p factorRef hFactorPos hFactorLtOne) ≤ 2 := by
  have hcorr := correlador_acotado_por_amplitud (avanzarEstado pc.base p) k
  simp only [avanzarEstado] at hcorr
  refine ⟨avanzarEstado_brecha_ge_min pc.base p, hcorr.1, hcorr.2, ?_, ?_⟩
  · exact defecto_plaqueta_nonneg (refinarPlaqueta pc p factorRef hFactorPos hFactorLtOne)
  · exact defecto_plaqueta_le_dos (refinarPlaqueta pc p factorRef hFactorPos hFactorLtOne)

/-- En un estado refinado, el acoplamiento de plaqueta reescalado con `factorComp > 0`
    sigue acotado en `[0, 2 * acoplePlaqueta * factorComp]`. -/
theorem refinarPlaqueta_acople_reescalado_acotado (pc : EstadoPlaquetaContinuo)
    (p : ParametrosTransicion) (factorRef : ℝ)
    (hFactorPos : 0 < factorRef) (hFactorLtOne : factorRef < 1)
    (factorComp : ℝ) (hCompPos : 0 < factorComp) :
    0 ≤ acoplePlaquetaReescalado
        (refinarPlaqueta pc p factorRef hFactorPos hFactorLtOne) factorComp ∧
      acoplePlaquetaReescalado
        (refinarPlaqueta pc p factorRef hFactorPos hFactorLtOne) factorComp ≤
        2 * pc.acoplePlaqueta * factorComp := by
  simpa [refinarPlaqueta] using
    acoplePlaquetaReescalado_acotado_pos
      (refinarPlaqueta pc p factorRef hFactorPos hFactorLtOne) factorComp hCompPos

lemma iterarRefinamiento_acoplePlaqueta_eq (pc : EstadoPlaquetaContinuo)
    (p : ParametrosTransicion) (factorRef : ℝ)
    (hFactorPos : 0 < factorRef) (hFactorLtOne : factorRef < 1) (n : ℕ) :
    (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n).acoplePlaqueta =
      pc.acoplePlaqueta := by
  induction n with
  | zero => rfl
  | succ m ih => simpa [iterarRefinamiento, refinarPlaqueta] using ih

/-- Tras `n` refinamientos con `factorComp > 0`, el acoplamiento de plaqueta reescalado
    permanece en `[0, 2 * pc.acoplePlaqueta * factorComp]`. -/
theorem iterarRefinamiento_acople_reescalado_acotado (pc : EstadoPlaquetaContinuo)
    (p : ParametrosTransicion) (factorRef : ℝ)
    (hFactorPos : 0 < factorRef) (hFactorLtOne : factorRef < 1)
    (factorComp : ℝ) (hCompPos : 0 < factorComp) (n : ℕ) :
    0 ≤ acoplePlaquetaReescalado
        (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n) factorComp ∧
      acoplePlaquetaReescalado
        (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n) factorComp ≤
        2 * pc.acoplePlaqueta * factorComp := by
  have h := acoplePlaquetaReescalado_acotado_pos
    (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n) factorComp hCompPos
  rw [iterarRefinamiento_acoplePlaqueta_eq] at h
  exact h

/-- `iterarRefinamiento` conserva exactamente el valor de `brechaMin` de la base inicial. -/
lemma iterarRefinamiento_brechaMin_eq (pc : EstadoPlaquetaContinuo)
    (p : ParametrosTransicion) (factorRef : ℝ)
    (hFactorPos : 0 < factorRef) (hFactorLtOne : factorRef < 1) (n : ℕ) :
    (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n).base.brechaMin =
      pc.base.brechaMin := by
  induction n with
  | zero => rfl
  | succ m ih => simpa [iterarRefinamiento, refinarPlaqueta, avanzarEstado] using ih

/-- Tras `n` pasos de `iterarRefinamiento`, la brecha del estado base sigue acotada por abajo
    por `pc.base.brechaMin`. -/
theorem iterarRefinamiento_preserva_brechaMin (pc : EstadoPlaquetaContinuo)
    (p : ParametrosTransicion) (factorRef : ℝ)
    (hFactorPos : 0 < factorRef) (hFactorLtOne : factorRef < 1) (n : ℕ) :
    pc.base.brechaMin ≤
      (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n).base.brecha := by
  induction n with
  | zero => exact pc.base.hBrechaCota
  | succ m _ =>
    simp only [iterarRefinamiento, refinarPlaqueta, avanzarEstado]
    rw [← iterarRefinamiento_brechaMin_eq pc p factorRef hFactorPos hFactorLtOne m]
    exact le_max_left _ _

lemma iterarRefinamiento_amplitud_eq (pc : EstadoPlaquetaContinuo)
    (p : ParametrosTransicion) (factorRef : ℝ)
    (hFactorPos : 0 < factorRef) (hFactorLtOne : factorRef < 1) (n : ℕ) :
    (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n).base.amplitud =
      pc.base.amplitud := by
  induction n with
  | zero => rfl
  | succ m ih => simpa [iterarRefinamiento, refinarPlaqueta, avanzarEstado] using ih

/-- Factor de compensación de espaciado `a_inicial / a_refinado`, positivo cuando ambos
    espaciados son positivos. -/
noncomputable def factorCompEspaciado (pcIni pcRef : EstadoPlaquetaContinuo) : ℝ :=
  pcIni.espaciadoA / pcRef.espaciadoA

lemma factorCompEspaciado_pos (pcIni pcRef : EstadoPlaquetaContinuo) :
    0 < factorCompEspaciado pcIni pcRef :=
  div_pos pcIni.hEspaciadoPos pcRef.hEspaciadoPos

/-- Tras `n` pasos de `iterarRefinamiento`, el espaciado escala exactamente como
    `pc.espaciadoA * factorRef ^ n`. -/
lemma iterarRefinamiento_espaciado_eq_pow (pc : EstadoPlaquetaContinuo)
    (p : ParametrosTransicion) (factorRef : ℝ)
    (hFactorPos : 0 < factorRef) (hFactorLtOne : factorRef < 1) (n : ℕ) :
    (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n).espaciadoA =
      pc.espaciadoA * (factorRef ^ n) := by
  induction n with
  | zero => simp [iterarRefinamiento]
  | succ m ih =>
    simp only [iterarRefinamiento, refinarPlaqueta, ih, pow_succ, mul_assoc]

/-- Con `0 < factorRef` y `factorRef < 1`, el factor de compensación por espaciado tras `n`
    refinamientos satisface `1 ≤ factorCompEspaciado pc (iterarRefinamiento ... n)`. -/
theorem iterarRefinamiento_factorCompEspaciado_ge_one (pc : EstadoPlaquetaContinuo)
    (p : ParametrosTransicion) (factorRef : ℝ)
    (hFactorPos : 0 < factorRef) (hFactorLtOne : factorRef < 1) (n : ℕ) :
    1 ≤ factorCompEspaciado pc
      (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n) := by
  unfold factorCompEspaciado
  have hle :
      (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n).espaciadoA ≤
        pc.espaciadoA := by
    induction n with
    | zero => exact le_rfl
    | succ m ih =>
      have hstep :
          (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne (m + 1)).espaciadoA <
            (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne m).espaciadoA :=
        (refinarPlaqueta_reduce_espaciado
          (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne m) p
          factorRef hFactorPos hFactorLtOne).2
      linarith
  have hpos :
      0 < (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n).espaciadoA := by
    rw [iterarRefinamiento_espaciado_eq_pow]
    exact mul_pos pc.hEspaciadoPos (pow_pos hFactorPos n)
  exact (one_le_div hpos).mpr hle

/-- Acota `acoplePlaquetaReescalado` usando `factorCompEspaciado pcIni pcRef` sin `sorry`. -/
theorem acoplePlaquetaReescalado_espaciado_acotado (pcIni pcRef : EstadoPlaquetaContinuo) :
    0 ≤ acoplePlaquetaReescalado pcRef (factorCompEspaciado pcIni pcRef) ∧
      acoplePlaquetaReescalado pcRef (factorCompEspaciado pcIni pcRef) ≤
        2 * pcRef.acoplePlaqueta * factorCompEspaciado pcIni pcRef :=
  acoplePlaquetaReescalado_acotado_pos pcRef (factorCompEspaciado pcIni pcRef)
    (factorCompEspaciado_pos pcIni pcRef)

/-- Acota `acoplePlaquetaReescalado` tras `n` refinamientos usando el cociente de espaciados
    `pc.espaciadoA / (iterarRefinamiento ... n).espaciadoA` como factor de compensación. -/
theorem iterarRefinamiento_acople_comp_espaciado_acotado (pc : EstadoPlaquetaContinuo)
    (p : ParametrosTransicion) (factorRef : ℝ)
    (hFactorPos : 0 < factorRef) (hFactorLtOne : factorRef < 1) (n : ℕ) :
    0 ≤ acoplePlaquetaReescalado
        (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n)
        (factorCompEspaciado pc (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n)) ∧
      acoplePlaquetaReescalado
        (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n)
        (factorCompEspaciado pc (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n)) ≤
        2 * pc.acoplePlaqueta *
          factorCompEspaciado pc (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n) := by
  let pcN := iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n
  have h := acoplePlaquetaReescalado_espaciado_acotado pc pcN
  rw [iterarRefinamiento_acoplePlaqueta_eq] at h
  exact h

/-- Combina la cota inferior `1 ≤ factorCompEspaciado` tras `n` refinamientos con el
    rango `[0, 2 * pc.acoplePlaqueta * factorCompEspaciado ...]` de `acoplePlaquetaReescalado`. -/
theorem iterarRefinamiento_comp_y_acople_espaciado_acotado (pc : EstadoPlaquetaContinuo)
    (p : ParametrosTransicion) (factorRef : ℝ)
    (hFactorPos : 0 < factorRef) (hFactorLtOne : factorRef < 1) (n : ℕ) :
    1 ≤ factorCompEspaciado pc
        (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n) ∧
      (0 ≤ acoplePlaquetaReescalado
          (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n)
          (factorCompEspaciado pc (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n)) ∧
        acoplePlaquetaReescalado
          (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n)
          (factorCompEspaciado pc (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n)) ≤
          2 * pc.acoplePlaqueta *
            factorCompEspaciado pc (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n)) := by
  refine ⟨iterarRefinamiento_factorCompEspaciado_ge_one pc p factorRef
    hFactorPos hFactorLtOne n, ?_⟩
  exact iterarRefinamiento_acople_comp_espaciado_acotado pc p factorRef
    hFactorPos hFactorLtOne n

/-- Tras `n` refinamientos con `0 < factorRef`, el factor de compensación por espaciado
    coincide con `(factorRef ^ n)⁻¹`. -/
lemma iterarRefinamiento_factorCompEspaciado_eq_inv_pow (pc : EstadoPlaquetaContinuo)
    (p : ParametrosTransicion) (factorRef : ℝ)
    (hFactorPos : 0 < factorRef) (hFactorLtOne : factorRef < 1) (n : ℕ) :
    factorCompEspaciado pc
      (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n) =
      (factorRef ^ n)⁻¹ := by
  unfold factorCompEspaciado
  rw [iterarRefinamiento_espaciado_eq_pow]
  have haNe : pc.espaciadoA ≠ 0 := ne_of_gt pc.hEspaciadoPos
  calc
    pc.espaciadoA / (pc.espaciadoA * factorRef ^ n)
        = (pc.espaciadoA / pc.espaciadoA) / (factorRef ^ n) := by
          rw [div_mul_eq_div_div]
    _ = 1 / (factorRef ^ n) := by
          rw [div_self haNe]
    _ = (factorRef ^ n)⁻¹ := by
          rw [one_div]

/-- Expresa la cota superior por espaciado tras `n` refinamientos en términos de
    `(factorRef ^ n)⁻¹`, evidenciando su dependencia explícita en `n` al refinar (`a_n → 0`). -/
theorem iterarRefinamiento_cotaSuperior_eq_inv_pow (pc : EstadoPlaquetaContinuo)
    (p : ParametrosTransicion) (factorRef : ℝ)
    (hFactorPos : 0 < factorRef) (hFactorLtOne : factorRef < 1) (n : ℕ) :
    2 * pc.acoplePlaqueta *
        factorCompEspaciado pc
          (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n) =
      2 * pc.acoplePlaqueta * (factorRef ^ n)⁻¹ := by
  rw [iterarRefinamiento_factorCompEspaciado_eq_inv_pow]

/-- Con `0 < factorRef` y `factorRef < 1`, el factor de compensación por espaciado
    aumenta estrictamente en cada refinamiento (`n` a `n + 1`). -/
lemma iterarRefinamiento_factorCompEspaciado_lt_succ (pc : EstadoPlaquetaContinuo)
    (p : ParametrosTransicion) (factorRef : ℝ)
    (hFactorPos : 0 < factorRef) (hFactorLtOne : factorRef < 1) (n : ℕ) :
    factorCompEspaciado pc
        (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n) <
      factorCompEspaciado pc
        (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne (n + 1)) := by
  rw [iterarRefinamiento_factorCompEspaciado_eq_inv_pow,
    iterarRefinamiento_factorCompEspaciado_eq_inv_pow]
  have hpow_pos : 0 < factorRef ^ (n + 1) := pow_pos hFactorPos (n + 1)
  have hpow_lt : factorRef ^ (n + 1) < factorRef ^ n := by
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos hFactorPos n) hFactorLtOne
  have hdiv : (1 : ℝ) / factorRef ^ n < 1 / factorRef ^ (n + 1) :=
    one_div_lt_one_div_of_lt hpow_pos hpow_lt
  simpa [one_div] using hdiv

/-- Con `0 < factorRef` y `factorRef < 1`, `factorCompEspaciado` es estrictamente creciente
    respecto al número de refinamientos `n`. -/
theorem iterarRefinamiento_factorCompEspaciado_strictMono (pc : EstadoPlaquetaContinuo)
    (p : ParametrosTransicion) (factorRef : ℝ)
    (hFactorPos : 0 < factorRef) (hFactorLtOne : factorRef < 1) :
    StrictMono (fun n : ℕ =>
      factorCompEspaciado pc
        (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n)) :=
  strictMono_nat_of_lt_succ
    (iterarRefinamiento_factorCompEspaciado_lt_succ pc p factorRef hFactorPos hFactorLtOne)

/-- Con `0 < factorRef` y `factorRef < 1`, para toda cota real `M` existe un número
    de refinamientos `n` a partir del cual `factorCompEspaciado` supera a `M`
    (evidenciando el crecimiento no acotado al refinar `a_n → 0`). -/
theorem iterarRefinamiento_factorCompEspaciado_exists_gt (pc : EstadoPlaquetaContinuo)
    (p : ParametrosTransicion) (factorRef : ℝ)
    (hFactorPos : 0 < factorRef) (hFactorLtOne : factorRef < 1) (M : ℝ) :
    ∃ n : ℕ, M <
      factorCompEspaciado pc
        (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n) := by
  by_cases hM : M ≤ 0
  · refine ⟨0, ?_⟩
    rw [iterarRefinamiento_factorCompEspaciado_eq_inv_pow]
    simp only [pow_zero, inv_one]
    linarith
  · push_neg at hM
    have hMinvPos : 0 < M⁻¹ := inv_pos.mpr hM
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hMinvPos hFactorLtOne
    refine ⟨n, ?_⟩
    rw [iterarRefinamiento_factorCompEspaciado_eq_inv_pow]
    have hpowPos : 0 < factorRef ^ n := pow_pos hFactorPos n
    have hdiv : (1 : ℝ) / M⁻¹ < 1 / factorRef ^ n :=
      one_div_lt_one_div_of_lt hpowPos hn
    simpa [one_div] using hdiv

/-- Con `0 < pc.acoplePlaqueta`, `0 < factorRef` y `factorRef < 1`, para toda cota real `M`
    existe un número de refinamientos `n` a partir del cual la cota superior por espaciado
    `2 * pc.acoplePlaqueta * factorCompEspaciado` supera a `M`. -/
theorem iterarRefinamiento_cotaSuperior_exists_gt (pc : EstadoPlaquetaContinuo)
    (p : ParametrosTransicion) (factorRef : ℝ)
    (hAcoplePos : 0 < pc.acoplePlaqueta)
    (hFactorPos : 0 < factorRef) (hFactorLtOne : factorRef < 1) (M : ℝ) :
    ∃ n : ℕ, M <
      2 * pc.acoplePlaqueta *
        factorCompEspaciado pc
          (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n) := by
  have hDosAcoplePos : 0 < 2 * pc.acoplePlaqueta := by linarith
  obtain ⟨n, hn⟩ := iterarRefinamiento_factorCompEspaciado_exists_gt
    pc p factorRef hFactorPos hFactorLtOne (M / (2 * pc.acoplePlaqueta))
  refine ⟨n, ?_⟩
  have hmul : 2 * pc.acoplePlaqueta * (M / (2 * pc.acoplePlaqueta)) <
      2 * pc.acoplePlaqueta *
        factorCompEspaciado pc
          (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n) :=
    mul_lt_mul_of_pos_left hn hDosAcoplePos
  have hdiv : 2 * pc.acoplePlaqueta * (M / (2 * pc.acoplePlaqueta)) = M := by
    field_simp [ne_of_gt hDosAcoplePos]
  linarith

/-- Condición abstracta de compensación asintótica: si un acoplamiento o defecto efectivo `c n`
    multiplicado por `(factorRef ^ n)⁻¹` permanece acotado uniformemente por `C` para todo `n`,
    entonces `c n * factorCompEspaciado` no crece sin cota al refinar. -/
theorem compensacion_asintotica_acotada (pc : EstadoPlaquetaContinuo)
    (p : ParametrosTransicion) (factorRef : ℝ)
    (hFactorPos : 0 < factorRef) (hFactorLtOne : factorRef < 1)
    (c : ℕ → ℝ) (C : ℝ)
    (hComp : ∀ n : ℕ, c n * (factorRef ^ n)⁻¹ ≤ C) (n : ℕ) :
    c n * factorCompEspaciado pc
      (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n) ≤ C := by
  rw [iterarRefinamiento_factorCompEspaciado_eq_inv_pow]
  exact hComp n

/-- Condición suficiente de decaimiento geométrico (`c n ≤ C * factorRef ^ n` con `0 ≤ C`
    y `0 < factorRef`) que cancela el crecimiento `(factorRef ^ n)⁻¹` para todo `n`. -/
lemma cota_por_decaimiento_geometrico (factorRef : ℝ) (hFactorPos : 0 < factorRef)
    (c : ℕ → ℝ) (C : ℝ)
    (hDec : ∀ n : ℕ, c n ≤ C * factorRef ^ n) (n : ℕ) :
    c n * (factorRef ^ n)⁻¹ ≤ C := by
  have hpowPos : 0 < factorRef ^ n := pow_pos hFactorPos n
  have hinvNonneg : 0 ≤ (factorRef ^ n)⁻¹ := inv_nonneg.mpr (le_of_lt hpowPos)
  have hmul : c n * (factorRef ^ n)⁻¹ ≤ (C * factorRef ^ n) * (factorRef ^ n)⁻¹ :=
    mul_le_mul_of_nonneg_right (hDec n) hinvNonneg
  have hpowNe : factorRef ^ n ≠ 0 := ne_of_gt hpowPos
  have hcancel : (C * factorRef ^ n) * (factorRef ^ n)⁻¹ = C := by
    calc
      (C * factorRef ^ n) * (factorRef ^ n)⁻¹
          = C * (factorRef ^ n * (factorRef ^ n)⁻¹) := mul_assoc C _ _
      _ = C * 1 := by rw [mul_inv_cancel₀ hpowNe]
      _ = C := mul_one C
  linarith

/-- Corolario directo: si un acoplamiento o defecto efectivo `c n` decae geométricamente
    como `c n ≤ C * factorRef ^ n` con `0 < factorRef < 1`, entonces el producto
    `c n * factorCompEspaciado` queda acotado uniformemente por `C` en todo refinamiento `n`. -/
theorem compensacion_geometrica_factorCompEspaciado (pc : EstadoPlaquetaContinuo)
    (p : ParametrosTransicion) (factorRef : ℝ)
    (hFactorPos : 0 < factorRef) (hFactorLtOne : factorRef < 1)
    (c : ℕ → ℝ) (C : ℝ)
    (hDec : ∀ n : ℕ, c n ≤ C * factorRef ^ n) (n : ℕ) :
    c n * factorCompEspaciado pc
      (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n) ≤ C := by
  refine compensacion_asintotica_acotada pc p factorRef hFactorPos hFactorLtOne c C ?_ n
  intro k
  exact cota_por_decaimiento_geometrico factorRef hFactorPos c C hDec k

/-- Si un acoplamiento o defecto efectivo `c n` decae como `C * factorRef ^ (k * n)`
    con `1 ≤ k`, `0 ≤ C` y `0 < factorRef < 1`, entonces domina a `C * factorRef ^ n`
    y mantiene `c n * factorCompEspaciado` acotado uniformemente por `C`. -/
theorem compensacion_potencia_superior (pc : EstadoPlaquetaContinuo)
    (p : ParametrosTransicion) (factorRef : ℝ)
    (hFactorPos : 0 < factorRef) (hFactorLtOne : factorRef < 1)
    (c : ℕ → ℝ) (C : ℝ) (hCPos : 0 ≤ C) (k : ℕ) (hk : 1 ≤ k)
    (hDecPow : ∀ n : ℕ, c n ≤ C * factorRef ^ (k * n)) (n : ℕ) :
    c n * factorCompEspaciado pc
      (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n) ≤ C := by
  apply compensacion_geometrica_factorCompEspaciado pc p factorRef hFactorPos hFactorLtOne c C
  intro m
  have hkm : m ≤ k * m := by
    nlinarith
  have hpowLe : factorRef ^ (k * m) ≤ factorRef ^ m :=
    pow_le_pow_of_le_one (le_of_lt hFactorPos) (le_of_lt hFactorLtOne) hkm
  have hmulLe : C * factorRef ^ (k * m) ≤ C * factorRef ^ m :=
    mul_le_mul_of_nonneg_left hpowLe hCPos
  exact le_trans (hDecPow m) hmulLe

/-- Teorema resumen de condiciones de compensación asintótica para `factorCompEspaciado`
    con `0 < factorRef < 1`: agrupa la cota directa compensada, el decaimiento geométrico
    (`c m ≤ C * factorRef ^ m`) y el decaimiento en potencias superiores (`c m ≤ C * factorRef ^ (k * m)`
    con `1 ≤ k` y `0 ≤ C`) en el refinamiento `n`. -/
theorem compensacion_resumen_condiciones (pc : EstadoPlaquetaContinuo)
    (p : ParametrosTransicion) (factorRef : ℝ)
    (hFactorPos : 0 < factorRef) (hFactorLtOne : factorRef < 1)
    (c : ℕ → ℝ) (C : ℝ) (hCPos : 0 ≤ C) (k : ℕ) (hk : 1 ≤ k)
    (hComp : ∀ m : ℕ, c m * (factorRef ^ m)⁻¹ ≤ C)
    (hDec : ∀ m : ℕ, c m ≤ C * factorRef ^ m)
    (hDecPow : ∀ m : ℕ, c m ≤ C * factorRef ^ (k * m)) (n : ℕ) :
    (c n * factorCompEspaciado pc
        (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n) ≤ C) ∧
    (c n * factorCompEspaciado pc
        (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n) ≤ C) ∧
    (c n * factorCompEspaciado pc
        (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n) ≤ C) := by
  refine ⟨?_, ?_, ?_⟩
  · exact compensacion_asintotica_acotada pc p factorRef hFactorPos hFactorLtOne c C hComp n
  · exact compensacion_geometrica_factorCompEspaciado pc p factorRef hFactorPos hFactorLtOne c C hDec n
  · exact compensacion_potencia_superior pc p factorRef hFactorPos hFactorLtOne c C hCPos k hk hDecPow n

/-- Construye la secuencia real `c n` evaluando `acoplePlaquetaReescalado` en un estado
    `pc` y una sucesión de factores de compensación `factorEnPaso n`. -/
def secuenciaAcopleReescalado (pc : EstadoPlaquetaContinuo)
    (factorEnPaso : ℕ → ℝ) (n : ℕ) : ℝ :=
  acoplePlaquetaReescalado pc (factorEnPaso n)

/-- Enlaza `acoplePlaquetaReescalado` (a través de `secuenciaAcopleReescalado`) con las
    condiciones de compensación asintótica respecto al refinamiento por `factorRef`. -/
theorem compensacion_acoplePlaquetaReescalado (pc pcBase : EstadoPlaquetaContinuo)
    (p : ParametrosTransicion) (factorRef : ℝ)
    (hFactorPos : 0 < factorRef) (hFactorLtOne : factorRef < 1)
    (factorEnPaso : ℕ → ℝ)
    (C : ℝ) (hCPos : 0 ≤ C) (k : ℕ) (hk : 1 ≤ k)
    (hComp : ∀ m : ℕ,
      secuenciaAcopleReescalado pc factorEnPaso m * (factorRef ^ m)⁻¹ ≤ C)
    (hDec : ∀ m : ℕ,
      secuenciaAcopleReescalado pc factorEnPaso m ≤ C * factorRef ^ m)
    (hDecPow : ∀ m : ℕ,
      secuenciaAcopleReescalado pc factorEnPaso m ≤ C * factorRef ^ (k * m))
    (n : ℕ) :
    (secuenciaAcopleReescalado pc factorEnPaso n *
        factorCompEspaciado pcBase
          (iterarRefinamiento pcBase p factorRef hFactorPos hFactorLtOne n) ≤ C) ∧
    (secuenciaAcopleReescalado pc factorEnPaso n *
        factorCompEspaciado pcBase
          (iterarRefinamiento pcBase p factorRef hFactorPos hFactorLtOne n) ≤ C) ∧
    (secuenciaAcopleReescalado pc factorEnPaso n *
        factorCompEspaciado pcBase
          (iterarRefinamiento pcBase p factorRef hFactorPos hFactorLtOne n) ≤ C) := by
  exact compensacion_resumen_condiciones pcBase p factorRef hFactorPos hFactorLtOne
    (secuenciaAcopleReescalado pc factorEnPaso) C hCPos k hk hComp hDec hDecPow n

/-- Formaliza la comparación de cotas uniformes entre dos trayectorias reescaladas
    (por ejemplo `SU(2)` y `SU(3)`): si `0 ≤ CSu2 ≤ CSu3` y cada trayectoria satisface
    las condiciones de compensación con su respectiva cota, ambas permanecen acotadas
    uniformemente bajo `factorCompEspaciado` (y `SU(3)` queda también acotado por `CSu3`). -/
theorem compensacion_comparativa_su2_su3 (pc2 pc3 pcBase : EstadoPlaquetaContinuo)
    (p : ParametrosTransicion) (factorRef : ℝ)
    (hFactorPos : 0 < factorRef) (hFactorLtOne : factorRef < 1)
    (factSU2 factSU3 : ℕ → ℝ)
    (CSu2 CSu3 : ℝ) (hCSu2Pos : 0 ≤ CSu2) (hCSuLe : CSu2 ≤ CSu3)
    (k : ℕ) (hk : 1 ≤ k)
    (hComp2 : ∀ m : ℕ,
      secuenciaAcopleReescalado pc2 factSU2 m * (factorRef ^ m)⁻¹ ≤ CSu2)
    (hDec2 : ∀ m : ℕ,
      secuenciaAcopleReescalado pc2 factSU2 m ≤ CSu2 * factorRef ^ m)
    (hDecPow2 : ∀ m : ℕ,
      secuenciaAcopleReescalado pc2 factSU2 m ≤ CSu2 * factorRef ^ (k * m))
    (hComp3 : ∀ m : ℕ,
      secuenciaAcopleReescalado pc3 factSU3 m * (factorRef ^ m)⁻¹ ≤ CSu3)
    (hDec3 : ∀ m : ℕ,
      secuenciaAcopleReescalado pc3 factSU3 m ≤ CSu3 * factorRef ^ m)
    (hDecPow3 : ∀ m : ℕ,
      secuenciaAcopleReescalado pc3 factSU3 m ≤ CSu3 * factorRef ^ (k * m))
    (n : ℕ) :
    (secuenciaAcopleReescalado pc2 factSU2 n *
        factorCompEspaciado pcBase
          (iterarRefinamiento pcBase p factorRef hFactorPos hFactorLtOne n) ≤ CSu2) ∧
    (secuenciaAcopleReescalado pc3 factSU3 n *
        factorCompEspaciado pcBase
          (iterarRefinamiento pcBase p factorRef hFactorPos hFactorLtOne n) ≤ CSu3) := by
  have hCSu3Pos : 0 ≤ CSu3 := le_trans hCSu2Pos hCSuLe
  refine ⟨?_, ?_⟩
  · exact (compensacion_acoplePlaquetaReescalado pc2 pcBase p factorRef
      hFactorPos hFactorLtOne factSU2 CSu2 hCSu2Pos k hk hComp2 hDec2 hDecPow2 n).1
  · exact (compensacion_acoplePlaquetaReescalado pc3 pcBase p factorRef
      hFactorPos hFactorLtOne factSU3 CSu3 hCSu3Pos k hk hComp3 hDec3 hDecPow3 n).1

/-- Instancia concreta de `compensacion_comparativa_su2_su3` con estado explícito `pc0`,
    `transicionMuestra4D`, `factorRef = 1 / 2`, `k = 1`, `CSu2 = 1 / 4` y `CSu3 = 1 / 2`,
    mostrando dos cotas uniformes ordenadas (`0 ≤ CSu2 ≤ CSu3`) sin `sorry`. -/
theorem ejemplo_cotas_uniformes_su2_su3 (n : ℕ) :
    let pc0 : EstadoPlaquetaContinuo :=
      { base := estadoMuestra4D
        espaciadoA := 1 / 4
        acoplePlaqueta := 1 / 2
        trazaNormalizada := 1 / 2
        hEspaciadoPos := by norm_num
        hAcoplePlaquetaNonneg := by norm_num
        hTrazaGeNegOne := by norm_num
        hTrazaLeOne := by norm_num }
    (secuenciaAcopleReescalado pc0 (fun m => (1 / 2 : ℝ) ^ m) n *
        factorCompEspaciado pc0
          (iterarRefinamiento pc0 transicionMuestra4D (1 / 2 : ℝ)
            (by norm_num) (by norm_num) n) ≤ (1 / 4 : ℝ)) ∧
    (secuenciaAcopleReescalado pc0 (fun m => (1 / 2 : ℝ) ^ m) n *
        factorCompEspaciado pc0
          (iterarRefinamiento pc0 transicionMuestra4D (1 / 2 : ℝ)
            (by norm_num) (by norm_num) n) ≤ (1 / 2 : ℝ)) := by
  dsimp only
  let pc0 : EstadoPlaquetaContinuo :=
    { base := estadoMuestra4D
      espaciadoA := 1 / 4
      acoplePlaqueta := 1 / 2
      trazaNormalizada := 1 / 2
      hEspaciadoPos := by norm_num
      hAcoplePlaquetaNonneg := by norm_num
      hTrazaGeNegOne := by norm_num
      hTrazaLeOne := by norm_num }
  have hval : pc0.acoplePlaqueta * (1 - pc0.trazaNormalizada) = (1 / 4 : ℝ) := by
    norm_num [pc0]
  have hComp : ∀ m : ℕ,
      secuenciaAcopleReescalado pc0 (fun j => (1 / 2 : ℝ) ^ j) m *
        ((1 / 2 : ℝ) ^ m)⁻¹ ≤ (1 / 4 : ℝ) := by
    intro m
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
    have hpow_ne : ((1 / 2 : ℝ) ^ m) ≠ 0 := ne_of_gt hpow_pos
    have hmul : ((1 / 2 : ℝ) ^ m) * ((1 / 2 : ℝ) ^ m)⁻¹ = 1 :=
      mul_inv_cancel₀ hpow_ne
    calc
      secuenciaAcopleReescalado pc0 (fun j => (1 / 2 : ℝ) ^ j) m *
          ((1 / 2 : ℝ) ^ m)⁻¹
        = (pc0.acoplePlaqueta * (1 - pc0.trazaNormalizada)) *
            (((1 / 2 : ℝ) ^ m) * ((1 / 2 : ℝ) ^ m)⁻¹) := by
          simp [secuenciaAcopleReescalado, acoplePlaquetaReescalado, defectoPlaqueta,
            mul_assoc, mul_left_comm]
      _ = (1 / 4 : ℝ) * 1 := by
          rw [hval, hmul]
      _ ≤ (1 / 4 : ℝ) := by
          norm_num
  have hDec : ∀ m : ℕ,
      secuenciaAcopleReescalado pc0 (fun j => (1 / 2 : ℝ) ^ j) m ≤
        (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m := by
    intro m
    calc
      secuenciaAcopleReescalado pc0 (fun j => (1 / 2 : ℝ) ^ j) m
        = (pc0.acoplePlaqueta * (1 - pc0.trazaNormalizada)) * (1 / 2 : ℝ) ^ m := by
          simp [secuenciaAcopleReescalado, acoplePlaquetaReescalado, defectoPlaqueta,
            mul_assoc, mul_left_comm]
      _ ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m := by
          rw [hval]
  have hDec3 : ∀ m : ℕ,
      secuenciaAcopleReescalado pc0 (fun j => (1 / 2 : ℝ) ^ j) m ≤
        (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by
    intro m
    exact le_trans (hDec m) (by gcongr; norm_num)
  have hComp3 : ∀ m : ℕ,
      secuenciaAcopleReescalado pc0 (fun j => (1 / 2 : ℝ) ^ j) m *
        ((1 / 2 : ℝ) ^ m)⁻¹ ≤ (1 / 2 : ℝ) := by
    intro m
    exact le_trans (hComp m) (by norm_num)
  have hDecPow : ∀ m : ℕ,
      secuenciaAcopleReescalado pc0 (fun j => (1 / 2 : ℝ) ^ j) m ≤
        (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (1 * m) := by
    intro m
    simpa using hDec m
  have hDecPow3 : ∀ m : ℕ,
      secuenciaAcopleReescalado pc0 (fun j => (1 / 2 : ℝ) ^ j) m ≤
        (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 * m) := by
    intro m
    simpa using hDec3 m
  exact compensacion_comparativa_su2_su3
    pc0 pc0 pc0
    transicionMuestra4D (1 / 2 : ℝ) (by norm_num) (by norm_num)
    (fun m => (1 / 2 : ℝ) ^ m) (fun m => (1 / 2 : ℝ) ^ m)
    (1 / 4 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)
    1 (by decide)
    hComp hDec hDecPow hComp3 hDec3 hDecPow3 n

theorem iterarRefinamiento_resumen_cotas (pc : EstadoPlaquetaContinuo)
    (p : ParametrosTransicion) (factorRef : ℝ)
    (hFactorPos : 0 < factorRef) (hFactorLtOne : factorRef < 1)
    (factorComp : ℝ) (hCompPos : 0 < factorComp) (n k : ℕ) :
    pc.base.brechaMin ≤
        (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n).base.brecha ∧
      (0 ≤ correladorPaso
          (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n).base k ∧
        correladorPaso
          (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n).base k ≤
          pc.base.amplitud) ∧
      (0 ≤ acoplePlaquetaReescalado
          (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n) factorComp ∧
        acoplePlaquetaReescalado
          (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n) factorComp ≤
          2 * pc.acoplePlaqueta * factorComp) := by
  refine ⟨iterarRefinamiento_preserva_brechaMin pc p factorRef hFactorPos hFactorLtOne n, ?_, ?_⟩
  · have hcorr := correlador_acotado_por_amplitud
      (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n).base k
    rw [iterarRefinamiento_amplitud_eq] at hcorr
    exact hcorr
  · exact iterarRefinamiento_acople_reescalado_acotado pc p factorRef
      hFactorPos hFactorLtOne factorComp hCompPos n

lemma iterarRefinamiento_espaciado_le (pc : EstadoPlaquetaContinuo) (p : ParametrosTransicion)
    (factorRef : ℝ) (hFactorPos : 0 < factorRef) (hFactorLtOne : factorRef < 1) (n : ℕ) :
    (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne n).espaciadoA ≤ pc.espaciadoA := by
  induction n with
  | zero => exact le_rfl
  | succ m ih =>
    have hstep :
        (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne (m + 1)).espaciadoA <
          (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne m).espaciadoA :=
      (refinarPlaqueta_reduce_espaciado
        (iterarRefinamiento pc p factorRef hFactorPos hFactorLtOne m) p
        factorRef hFactorPos hFactorLtOne).2
    linarith

noncomputable def estadoMuestra4D : EstadoYM4DTiempo where
  tiempo := 0
  temperatura := 6 / 5
  temperaturaRef := 6 / 5
  pesoDim := fun _ => 1
  relajacionT := 9 / 20
  acople4D := 0
  brecha := 9 / 20
  brechaMin := 3 / 20
  tasaDecaimiento := 4 / 5
  amplitud := 1
  hTiempoNonneg := le_rfl
  hTempPos := by norm_num
  hTempRefPos := by norm_num
  hPesoNonneg := fun _ => by norm_num
  hBrechaMinPos := by norm_num
  hBrechaCota := by norm_num
  hBrechaTrunc := by norm_num
  hTasaPos := by norm_num
  hTasaLtOne := by norm_num
  hAmplitudNonneg := by norm_num

noncomputable def transicionMuestra4D : ParametrosTransicion where
  dt := 1 / 4
  tempSiguiente := 11 / 10
  pesosSiguiente := fun _ => 1
  relajacionSiguiente := 2 / 5
  acopleSiguiente := 1 / 20
  tasaSiguiente := 3 / 4
  hDtNonneg := by norm_num
  hTempSigPos := by norm_num
  hPesosSigNonneg := fun _ => by norm_num
  hTasaSigPos := by norm_num
  hTasaSigLtOne := by norm_num

noncomputable def plaquetaMuestra4D : EstadoPlaquetaContinuo where
  base := estadoMuestra4D
  espaciadoA := 1 / 4
  acoplePlaqueta := 1 / 2
  trazaNormalizada := 1 / 2
  hEspaciadoPos := by norm_num
  hAcoplePlaquetaNonneg := by norm_num
  hTrazaGeNegOne := by norm_num
  hTrazaLeOne := by norm_num

end PetruskaFenix.YM4D
