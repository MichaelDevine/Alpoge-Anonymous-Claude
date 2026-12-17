import Mathlib
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.M

open MvPolynomial

noncomputable section

def matrixDef_123 {R : Type*} [CommRing R] (a c : R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, 2 * a, 0; -c, 0, a; 0, -2 * c, 0]

section Ring

variable (k : Type*) [CommRing k]

def aux_sym_2822 : Matrix (Fin 3) (Fin 3) (auxDef_8039 k) := matrixDef_123 (aux_sym_2453 k) (aux_sym_2906 k)

def V : Fin 3 → Derivation k (auxDef_8039 k) (auxDef_8039 k) := ![e k, h k, aux_sym_5926 k]

def auxDef_9338 : Fin 3 → Fin 5 := ![2, 3, 4]

def matrixDef_156 : Matrix (Fin 3) (Fin 3) (auxDef_8039 k) := Matrix.of fun m i => V k m (X (auxDef_9338 i))

end Ring

def derivationPowerSeriesCoeffDef (δ : Derivation ℚ (auxDef_8039 ℚ) (auxDef_8039 ℚ)) (u : PowerSeries (auxDef_8039 ℚ)) : PowerSeries (auxDef_8039 ℚ) :=
  PowerSeries.mk fun j => δ (PowerSeries.coeff j u)

def powerSeriesDef_30 (b : auxDef_8039 ℚ) : PowerSeries (auxDef_8039 ℚ) :=
  PowerSeries.mk fun j => ((j.factorial : ℚ)⁻¹) • ((D ℚ)^[j] b)

noncomputable def matrixDef_248 : ℕ → Matrix (Fin 3) (Fin 3) (auxDef_8039 ℚ)
  | 0 => 1
  | j + 1 => (matrixDef_248 j).map (D ℚ) + matrixDef_248 j * aux_sym_2822 ℚ

def AuxNs5395 : Matrix (Fin 3) (Fin 3) (PowerSeries (auxDef_8039 ℚ)) :=
  Matrix.of fun m k => PowerSeries.mk fun j => ((j.factorial : ℚ)⁻¹) • matrixDef_248 j m k

def auxDef_8528 : Prop := ∀ (k : Type) [CommRing k] (b : auxDef_8039 k), D k (e k b) - e k (D k b) = aux_sym_2906 k * h k b

def auxDef_6462 : Prop := ∀ (k : Type) [CommRing k] (b : auxDef_8039 k),
  D k (h k b) - h k (D k b) = -2 * aux_sym_2453 k * e k b + 2 * aux_sym_2906 k * aux_sym_5926 k b

def auxDef_5120 : Prop := ∀ (k : Type) [CommRing k] (b : auxDef_8039 k), D k (aux_sym_5926 k b) - aux_sym_5926 k (D k b) = -(aux_sym_2453 k * h k b)

def detDef_12 : Prop := ∀ (k : Type) [CommRing k], (matrixDef_156 k).det = 24 * AuxNs261 k

def auxDef_802 : Prop := ∀ (k : Type) [CommRing k], D k (aux_sym_6612 k) = -2 * aux_sym_2453 k * (2 * aux_sym_6285 k - 1) * aux_sym_6612 k

def powerSeriesDef_22 : Prop :=
  AuxNs5395.map (PowerSeries.derivative (R := auxDef_8039 ℚ)) =
    AuxNs5395.map (derivationPowerSeriesCoeffDef (D ℚ)) + AuxNs5395 * (aux_sym_2822 ℚ).map (PowerSeries.C (R := auxDef_8039 ℚ))

def powerSeriesDef_6 : Prop := AuxNs5395.map (PowerSeries.derivative (R := auxDef_8039 ℚ)) = (aux_sym_2822 ℚ).map powerSeriesDef_30 * AuxNs5395

def sumDef_103 : Prop := ∀ (k : Fin 3) (b : auxDef_8039 ℚ),
  derivationPowerSeriesCoeffDef (V ℚ k) (powerSeriesDef_30 b) = ∑ m : Fin 3, AuxNs5395 m k * powerSeriesDef_30 (V ℚ m b)

def powerSeriesCoeffDef_8 : Prop :=
  PowerSeries.coeff 0 (AuxNs5395 0 2) = 0 ∧ PowerSeries.coeff 1 (AuxNs5395 0 2) = 0 ∧
    PowerSeries.coeff 2 (AuxNs5395 0 2) = aux_sym_2453 ℚ ^ 2

def aux_sym_1090 : Prop := auxDef_8528 ∧ auxDef_6462 ∧ auxDef_5120 ∧ detDef_12 ∧ auxDef_802 ∧ powerSeriesDef_22 ∧ powerSeriesDef_6 ∧ sumDef_103 ∧ powerSeriesCoeffDef_8

section AuxNs1802

variable {aux_sym_10288 K : Type*} [Field aux_sym_10288] [Field K] [Algebra aux_sym_10288 K]

def aux_sym_10372 (l : K) : Matrix (Fin 3) (Fin 3) K := matrixDef_123 (aux_sym_8266.a l) (1 / 2)

def AuxNs1802 (s : K) (aux_sym_4684 : Derivation aux_sym_10288 K K) (l : K) : Prop :=
  Transcendental aux_sym_10288 s ∧ Module.Finite (IntermediateField.adjoin aux_sym_10288 {s}) K ∧
    aux_sym_4684 l ≠ 0 ∧ l ≠ 0 ∧ l ≠ 1

def aux_sym_1652 (aux_sym_4684 : Derivation aux_sym_10288 K K) (l : K) (n : Fin 3 → K) : Fin 3 → K :=
  fun i => aux_sym_4684 (n i) - aux_sym_4684 l * Matrix.mulVec (aux_sym_10372 l) n i

def aux_sym_3295 (aux_sym_4684 : Derivation aux_sym_10288 K K) (l : K) (n : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => (![n, aux_sym_1652 aux_sym_4684 l n, aux_sym_1652 aux_sym_4684 l (aux_sym_1652 aux_sym_4684 l n)] : Fin 3 → Fin 3 → K) j i

def aux_decl_582 (d : Derivation aux_sym_10288 K K) (y : Fin 5 → K) (n : Fin 3 → K) : Prop :=
  ∀ i : Fin 3, d (y (auxDef_9338 i)) =
    d (y 0) * aeval y (D ℤ (X (auxDef_9338 i))) + ∑ m : Fin 3, n m * aeval y (V ℤ m (X (auxDef_9338 i)))

end AuxNs1802

def AuxNs358 : Prop :=
  ∀ (aux_sym_10288 K : Type) [Field aux_sym_10288] [CharZero aux_sym_10288] [Field K] [Algebra aux_sym_10288 K]
    (s : K) (aux_sym_4684 : Derivation aux_sym_10288 K K) (l l' : K), AuxNs1802 s aux_sym_4684 l → l' ≠ 0 → l' ≠ 1 →
    ∀ Ψ : Matrix (Fin 3) (Fin 3) K,
      Ψ.map aux_sym_4684 = aux_sym_4684 l' • (aux_sym_10372 l' * Ψ) - aux_sym_4684 l • (Ψ * aux_sym_10372 l) → Ψ 0 2 = 0

def aux_sym_7414 : Prop :=
  ∀ (aux_sym_10288 K : Type) [Field aux_sym_10288] [CharZero aux_sym_10288] [Field K] [Algebra aux_sym_10288 K]
    (s : K) (aux_sym_4684 : Derivation aux_sym_10288 K K) (l : K), AuxNs1802 s aux_sym_4684 l →
    ∀ n : Fin 3 → K, n ≠ 0 → (aux_sym_3295 aux_sym_4684 l n).det ≠ 0

end

end aux_sym_8266.M
