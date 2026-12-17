module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField3
public import Proofs.Polynomial.PolyPowerSeriesCoeff4

@[expose] public section

namespace AuxNs3019

open PowerSeries

noncomputable def powerSeriesDef_21 {R : Type} [CommRing R] (j₀ : R) (φ : R⟦X⟧) : R⟦X⟧ :=
  (2 * derivative φ * derivative (derivative (derivative φ)) - 3 * derivative (derivative φ) ^ 2) *
      ((C j₀ + X) ^ 2 * (C j₀ + X - 1728) ^ 2 * ((C j₀ + φ) ^ 2 * (C j₀ + φ - 1728) ^ 2)) +
    derivative φ ^ 4 * ((C j₀ + φ) ^ 2 - 1968 * (C j₀ + φ) + 2654208) *
      ((C j₀ + X) ^ 2 * (C j₀ + X - 1728) ^ 2) -
    derivative φ ^ 2 * ((C j₀ + X) ^ 2 - 1968 * (C j₀ + X) + 2654208) *
      ((C j₀ + φ) ^ 2 * (C j₀ + φ - 1728) ^ 2)

def auxDef_6202 (j₀ : ℤ) (N : ℕ) : ℤ :=
  2 * 1728 ^ 2 * ((N : ℤ) - 1) *
    (1728 ^ 2 * (N : ℤ) * ((N : ℤ) - 2) + if j₀ = 0 then 2654208 else 2239488)

def powerSeriesCoeffDef_7 : Prop :=
  ∀ (R : Type) [CommRing R] (j₀ : ℤ) (φ : R⟦X⟧) (N : ℕ), j₀ = 0 ∨ j₀ = 1728 → 2 ≤ N →
    constantCoeff φ = 0 →
      coeff (N + 1) (powerSeriesDef_21 (j₀ : R) φ) =
        (auxDef_6202 j₀ N : R) * coeff 1 φ ^ 3 * coeff N φ +
          coeff (N + 1) (powerSeriesDef_21 (j₀ : R) (trunc N φ : R⟦X⟧))

def coeffSumDef_12 (Q : Polynomial ℤ) : ℕ := ∑ i ∈ Q.support, (Q.coeff i).natAbs

def polyDef_191 (H : ℕ) (e : ℤ) (P : Polynomial ℚ) : Prop :=
  ∃ Q : Polynomial ℤ, Q.map (Int.castRingHom ℚ) = ((H : ℚ) ^ e) • P ∧
    (coeffSumDef_12 Q : ℚ) ≤ (H : ℚ) ^ (2 * e)

def polyPowerSeriesCoeffDef_2 : Prop :=
  ∀ H : ℕ, 2 ≤ H →
    (∀ (e e' : ℤ) (P : Polynomial ℚ), e ≤ e' → polyDef_191 H e P → polyDef_191 H e' P) ∧
    (∀ e : ℤ, polyDef_191 H e 0) ∧
    polyDef_191 H 0 Polynomial.X ∧
    (∀ c : ℤ, c.natAbs ≤ H → polyDef_191 H 1 (Polynomial.C (c : ℚ))) ∧
    (∀ (e f : ℤ) (P Q : Polynomial ℚ), polyDef_191 H e P → polyDef_191 H f Q →
      polyDef_191 H (e + f) (P * Q)) ∧
    (∀ (e : ℤ) (P Q : Polynomial ℚ), polyDef_191 H e P → polyDef_191 H e Q →
      polyDef_191 H (e + 1) (P + Q)) ∧
    (∀ (e : ℤ) (P : Polynomial ℚ), polyDef_191 H e P → polyDef_191 H e (-P)) ∧
    (∀ (e : ℤ) (c : ℤ) (P : Polynomial ℚ), c.natAbs ≤ H → polyDef_191 H e P →
      polyDef_191 H (e + 1) (Polynomial.C (c : ℚ) * P)) ∧
    (∀ (e : ℤ) (m : ℕ) (L : ℤ) (P : Polynomial ℚ), L ≠ 0 → L ∣ (H : ℤ) ^ m →
      polyDef_191 H e (Polynomial.C (L : ℚ) * P) → polyDef_191 H (e + m) P) ∧
    (∀ (e : ℤ) (P : Polynomial ℚ), polyDef_191 H e (Polynomial.X ^ 3 * P) → polyDef_191 H e P) ∧
    (∀ (A B : (Polynomial ℚ)⟦X⟧) (w w' v : ℕ → ℤ) (M : ℕ), M + 1 ≤ H →
      (∀ i ≤ M, polyDef_191 H (w i) (coeff i A)) → (∀ j ≤ M, polyDef_191 H (w' j) (coeff j B)) →
      (∀ i j, i + j ≤ M → w i + w' j ≤ v (i + j)) →
        ∀ k ≤ M, polyDef_191 H (v k + 1) (coeff k (A * B))) ∧
    (∀ (e E : ℕ) (P : Polynomial ℚ), polyDef_191 H e P → e ≤ E →
      ∃ Q : Polynomial ℤ, Q.map (Int.castRingHom ℚ) = ((H : ℚ) ^ E) • P ∧
        ∀ i, (Q.coeff i).natAbs ≤ H ^ (E + e))

def polyPowerSeriesCoeffDef_7 : Prop :=
  ∀ (H N : ℕ) (j₀ : ℤ) (φ : (Polynomial ℚ)⟦X⟧), j₀ = 0 ∨ j₀ = 1728 → 2 ≤ N → 30240 ≤ H →
    N + 2 ≤ H → constantCoeff φ = 0 → coeff 1 φ = Polynomial.X →
    (∀ k, 2 ≤ k → k < N → polyDef_191 H (100 * ((k : ℤ) - 1) - 50) (coeff k φ)) →
      polyDef_191 H (100 * ((N : ℤ) - 1) - 60)
        (coeff (N + 1) (powerSeriesDef_21 (j₀ : Polynomial ℚ) (trunc N φ : (Polynomial ℚ)⟦X⟧)))

def auxDef_9788 : Prop := polyPowerSeriesCoeffDef_2 → polyPowerSeriesCoeffDef_7

def auxDef_7890 : Prop :=
  powerSeriesCoeffDef_7 → polyPowerSeriesCoeffDef_2 → polyPowerSeriesCoeffDef_7 → polyPowerSeriesCoeffDef_5

end AuxNs3019
