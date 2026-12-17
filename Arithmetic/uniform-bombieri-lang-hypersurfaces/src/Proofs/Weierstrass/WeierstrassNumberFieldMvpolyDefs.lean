import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation3

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.A

open aux_sym_8266.aux_sym_6392
open scoped Polynomial

noncomputable section

structure AuxNs327 {l : ℂ} (Λ : AuxNs420 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1]
    (ι : K1 →+* ℂ) (l1 : K1) (r : Fin 3 → K1) : Prop where
  hl : ι l1 = l
  hg : Λ.aux_sym_3081 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i)))
  hh : Height.logHeight (aux_sym_7047 l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ aux_sym_284 l1 Λ.N
  hd : 1000 * (Module.finrank ℚ K1 : ℝ) * aux_sym_284 l1 Λ.N ≤ ℓ
  aux_sym_464 : 46000 ≤ ℓ

def aux_sym_7793 (ℓ : ℕ) : ℝ := (ℓ : ℝ) ^ 2

def aux_sym_6285 (ℓ : ℕ) : ℝ := (ℓ : ℝ) ^ 7

def aux_sym_74 (ℓ : ℕ) : ℝ := Real.exp (-aux_sym_7793 ℓ)

def aux_decl_401 (ℓ : ℕ) : ℝ := Real.exp (-(3 * aux_sym_7793 ℓ * aux_sym_5232 ℓ))

def aux_sym_1090 (ℓ : ℕ) : ℝ := Real.exp (aux_sym_7793 ℓ * aux_sym_5232 ℓ / 2)

def complexDerivNormDef_16 : Prop :=
  ∀ (φ : ℂ → ℂ) (Y M ε : ℝ) (n : ℕ), Odd n → 1 / (n : ℝ) ≤ Y → 0 ≤ ε →
    DifferentiableOn ℂ φ {t : ℂ | |t.im| ≤ Y} →
    (∀ t : ℂ, |t.im| ≤ Y → φ (t + 1) = φ t) →
    (∀ t : ℂ, |t.im| ≤ Y → ‖φ t‖ ≤ M) →
    (∀ j : ℕ, j < n → ‖φ ((j : ℂ) / (n : ℂ))‖ ≤ ε) →
      ∀ t : ℂ, |t.im| ≤ 1 / (n : ℝ) →
        ‖φ t‖ ≤ 24 * n * ε +
          12 * (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y)

def complexDerivDistDef_5 : Prop :=
  ∀ (φ : ℂ → ℂ) (M ε r : ℝ) (n : ℕ), 0 < n → 0 < r → r ≤ 1 / 2 → 0 ≤ ε →
    DifferentiableOn ℂ φ (Metric.closedBall (0 : ℂ) 1) →
    (∀ s : ℂ, ‖s‖ ≤ 1 → ‖φ s‖ ≤ M) →
    (∀ j : ℕ, j < n →
      ‖φ ((r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (n : ℂ)))‖ ≤ ε) →
      ∀ s : ℂ, ‖s‖ ≤ r → ‖φ s‖ ≤ 5 * n * ε + 4 * M * r ^ n

def auxDef_3250 : Prop :=
  ∀ L : PeriodPair, AuxNs143 L →
    (∀ m n : ℤ, Real.sqrt 3 / 2 * max |(m : ℝ)| |(n : ℝ)| * ‖L.ω₁‖ ≤
      ‖(m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂‖) ∧
    ∀ w ∈ L.lattice, w ≠ 0 → ‖L.ω₁‖ ≤ ‖w‖

def sumDef_31 : Prop :=
  ∀ L : PeriodPair, AuxNs143 L →
    Summable (fun w : L.lattice => ‖(w : ℂ)‖⁻¹ ^ 3) ∧
      ∑' w : L.lattice, ‖(w : ℂ)‖⁻¹ ^ 3 ≤ 21 * ‖L.ω₁‖⁻¹ ^ 3

def weierstrassComplexNormDef_3 : Prop :=
  ∀ L : PeriodPair, AuxNs143 L → ∀ z : ℂ, z ≠ 0 → (∀ w ∈ L.lattice, ‖z‖ ≤ ‖z - w‖) →
    (∀ w ∈ L.lattice, ‖w‖ ≤ 2 * ‖w - z‖) ∧ ‖z / L.ω₁‖ ≤ ‖L.ω₂ / L.ω₁‖ ∧
      ‖PeriodPair.weierstrassP L z - 1 / z ^ 2‖ ≤
        252 * max ‖z / L.ω₁‖ (‖z / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2

def complexNormDef_3 : Prop :=
  ∀ (l : ℂ) (Λ : AuxNs420 l), ‖Λ.L1.ω₁‖⁻¹ ^ 2 ≤ 21 * max 1 ‖l‖ ∧ ‖Λ.L1.ω₁‖ ≤ Λ.N * ‖Λ.L2.ω₁‖

def numberFieldRingHomComplexDef_11 : Prop :=
  ∀ (l : ℂ) (Λ : AuxNs420 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), AuxNs327 Λ ℓ K1 ι l1 r →
      ‖Λ.L1.ω₁‖⁻¹ ≤ Real.exp (ℓ / 100) ∧ ‖Λ.L2.ω₁‖⁻¹ ≤ Real.exp (ℓ / 100)

def numberFieldRingHomComplexDef_5 : Prop :=
  ∀ (l : ℂ) (Λ : AuxNs420 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), AuxNs327 Λ ℓ K1 ι l1 r →
      ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ≤ ℓ ∧ ‖Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ ℓ

def numberFieldRingHomComplexDef_7 : Prop :=
  ∀ (l : ℂ) (Λ : AuxNs420 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), AuxNs327 Λ ℓ K1 ι l1 r →
      ∀ i j : Fin 2, |(Λ.M i j : ℝ)| ≤ 2 * Λ.N * ℓ

section Defs

variable {l : ℂ} (Λ : AuxNs420 l)

def complexDef_151 : Fin 4 → ℂ :=
  ![Λ.L1.ω₂ / Λ.L1.ω₁, Λ.L1.ω₁ / Λ.L1.ω₂, Λ.L2.ω₂ / Λ.L2.ω₁, Λ.L2.ω₁ / Λ.L2.ω₂]

def aux_sym_2312 (ℓ : ℕ) (i : Fin 4) : ℕ := ⌊(aux_sym_6285 ℓ + 2) / |(complexDef_151 Λ i).im|⌋₊

def complexFinsetProdDef_2 (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) : ℂ :=
  ∏ k ∈ Finset.Icc (-(aux_sym_2312 Λ ℓ i : ℤ)) (aux_sym_2312 Λ ℓ i),
    Complex.sin ((Real.pi : ℂ) * (ζ - (k : ℂ) * complexDef_151 Λ i))

open Classical in
def aux_sym_8053 (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) : ℂ :=
  if Λ.complexDef_473 i * ζ ∈ (Λ.aux_sym_7739 i).lattice then deriv (complexFinsetProdDef_2 Λ ℓ i) ζ ^ 2 / Λ.complexDef_473 i ^ 2
  else complexFinsetProdDef_2 Λ ℓ i ζ ^ 2 * Λ.aux_decl_281 i (Λ.complexDef_473 i * ζ)

def aux_sym_36 (ℓ : ℕ) : ℝ := ‖Λ.L2.ω₁‖ / (2 * Λ.N * ℓ)

def ev (ℓ : ℕ) : Fin 4 → ℂ := fun k => (aux_sym_36 Λ ℓ : ℂ) * Λ.aux_sym_2416 k

def aux_sym_9820 (ℓ : ℕ) (i : Fin 4) (t s : ℂ) : ℂ := 1 / 2 + t + s * ev Λ ℓ i / Λ.complexDef_473 i

def mvpolyComplexCoeffDef_17 (ℓ : ℕ) (F : MvPolynomial (Fin 4) ℤ) (t s : ℂ) : ℂ :=
  ∑ m ∈ F.support, ((F.coeff m : ℤ) : ℂ) *
    ∏ i, complexFinsetProdDef_2 Λ ℓ i (aux_sym_9820 Λ ℓ i t s) ^ (2 * (aux_sym_4818 ℓ - m i)) * aux_sym_8053 Λ ℓ i (aux_sym_9820 Λ ℓ i t s) ^ (m i)

def aux_sym_9676 (F : MvPolynomial (Fin 4) ℤ) (a k : ℕ) : ℂ :=
  MvPolynomial.aeval Λ.aux_decl_421 ((⇑(Λ.aux_sym_3308 (Λ.aux_sym_3055 + (a : ℂ) • Λ.aux_sym_2416)))^[k]
    (mvpolyAlgHomComplexDef_14 (MvPolynomial.map (Int.castRingHom ℂ) F)))

end Defs

def numberFieldRingHomComplexDef_10 : Prop :=
  ∀ (l : ℂ) (Λ : AuxNs420 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), AuxNs327 Λ ℓ K1 ι l1 r → ∀ i : Fin 4,
      1 / (2 * (ℓ : ℝ)) ≤ |(complexDef_151 Λ i).im| ∧ (2 * aux_sym_2312 Λ ℓ i + 1 : ℝ) ≤ 5 * ℓ * aux_sym_6285 ℓ

def complexDef_142 : Prop :=
  ∀ (l : ℂ) (Λ : AuxNs420 l) (ℓ : ℕ) (i : Fin 4) (ζ : ℂ),
    complexFinsetProdDef_2 Λ ℓ i (ζ + 1) ^ 2 = complexFinsetProdDef_2 Λ ℓ i ζ ^ 2 ∧ aux_sym_8053 Λ ℓ i (ζ + 1) = aux_sym_8053 Λ ℓ i ζ

def numberFieldRingHomComplexDef_16 : Prop :=
  ∀ (l : ℂ) (Λ : AuxNs420 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), AuxNs327 Λ ℓ K1 ι l1 r → ∀ i : Fin 4,
      DifferentiableOn ℂ (aux_sym_8053 Λ ℓ i) {ζ : ℂ | |ζ.im| ≤ aux_sym_6285 ℓ + 1} ∧
      ∀ ζ : ℂ, |ζ.im| ≤ aux_sym_6285 ℓ + 1 →
        ‖complexFinsetProdDef_2 Λ ℓ i ζ‖ ^ 2 ≤ Real.exp (71 * ℓ * aux_sym_6285 ℓ ^ 2) ∧
          ‖aux_sym_8053 Λ ℓ i ζ‖ ≤ Real.exp (71 * ℓ * aux_sym_6285 ℓ ^ 2)

def numberFieldRingHomComplexDef_12 : Prop :=
  ∀ (l : ℂ) (Λ : AuxNs420 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), AuxNs327 Λ ℓ K1 ι l1 r → ∀ (i : Fin 4) (ζ : ℂ), ‖ζ - 1 / 2‖ ≤ 1 / (4 * (ℓ : ℝ)) →
      (4 * (ℓ : ℝ)) ^ (-(5 * (ℓ : ℝ) * aux_sym_6285 ℓ)) ≤ ‖complexFinsetProdDef_2 Λ ℓ i ζ‖

def mvpolyComplexAevalDef_7 : Prop :=
  ∀ (l : ℂ) (Λ : AuxNs420 l) (ℓ : ℕ) (F : MvPolynomial (Fin 4) ℤ) (t s : ℂ),
    (∀ i, F.degreeOf i < aux_sym_4818 ℓ) →
    (∀ i, Λ.complexDef_473 i * aux_sym_9820 Λ ℓ i t s ∉ (Λ.aux_sym_7739 i).lattice) →
      mvpolyComplexCoeffDef_17 Λ ℓ F t s = (∏ i, complexFinsetProdDef_2 Λ ℓ i (aux_sym_9820 Λ ℓ i t s) ^ (2 * aux_sym_4818 ℓ)) *
        MvPolynomial.aeval (Λ.aux_sym_18 fun i => Λ.complexDef_473 i * aux_sym_9820 Λ ℓ i t s)
          (mvpolyAlgHomComplexDef_14 (MvPolynomial.map (Int.castRingHom ℂ) F))

def numberFieldMvpolyRingHomDef_7 : Prop :=
  ∀ (l : ℂ) (Λ : AuxNs420 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), AuxNs327 Λ ℓ K1 ι l1 r → ∀ F : MvPolynomial (Fin 4) ℤ,
      (∀ i, F.degreeOf i < aux_sym_4818 ℓ) → (∀ m, |F.coeff m| ≤ 2 ^ aux_sym_5232 ℓ) →
        (∀ s : ℂ, ‖s‖ ≤ 1 →
          DifferentiableOn ℂ (fun t => mvpolyComplexCoeffDef_17 Λ ℓ F t s) {t : ℂ | |t.im| ≤ aux_sym_6285 ℓ}) ∧
        (∀ t : ℂ, |t.im| ≤ aux_sym_6285 ℓ →
          DifferentiableOn ℂ (fun s => mvpolyComplexCoeffDef_17 Λ ℓ F t s) (Metric.closedBall (0 : ℂ) 1)) ∧
        (∀ t s : ℂ, mvpolyComplexCoeffDef_17 Λ ℓ F (t + 1) s = mvpolyComplexCoeffDef_17 Λ ℓ F t s) ∧
        ∀ t s : ℂ, |t.im| ≤ aux_sym_6285 ℓ → ‖s‖ ≤ 1 → ‖mvpolyComplexCoeffDef_17 Λ ℓ F t s‖ ≤ aux_sym_1090 ℓ

def auxDef_5815 : Prop :=
  ∀ ℓ : ℕ, 46000 ≤ ℓ → ∃ n1 : ℕ, Odd n1 ∧ 2 * aux_sym_7793 ℓ * aux_sym_5232 ℓ / aux_sym_6285 ℓ ≤ n1 ∧
    (n1 : ℝ) ≤ 3 * aux_sym_7793 ℓ * aux_sym_5232 ℓ / aux_sym_6285 ℓ

def auxDef_8067 : Prop :=
  ∀ ℓ n1 : ℕ, 46000 ≤ ℓ → (n1 : ℝ) ≤ 3 * aux_sym_7793 ℓ * aux_sym_5232 ℓ / aux_sym_6285 ℓ →
    (4 * aux_sym_1090 ℓ / aux_decl_401 ℓ) ^ (4 * aux_sym_5232 ℓ * n1) < (2 : ℝ) ^ (aux_sym_5232 ℓ * aux_sym_4818 ℓ ^ 4)

def aux_sym_705 : Prop :=
  ∀ (l : ℂ) (Λ : AuxNs420 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), AuxNs327 Λ ℓ K1 ι l1 r → ∀ n1 : ℕ, Odd n1 →
      2 * aux_sym_7793 ℓ * aux_sym_5232 ℓ / aux_sym_6285 ℓ ≤ n1 → (n1 : ℝ) ≤ 3 * aux_sym_7793 ℓ * aux_sym_5232 ℓ / aux_sym_6285 ℓ →
        ∃ F : MvPolynomial (Fin 4) ℤ, F ≠ 0 ∧ (∀ i, F.degreeOf i < aux_sym_4818 ℓ) ∧
          (∀ m, |F.coeff m| ≤ 2 ^ aux_sym_5232 ℓ) ∧
          ∀ j : ℕ, j < n1 → ∀ k : ℕ, k < 2 * aux_sym_5232 ℓ →
            ‖mvpolyComplexCoeffDef_17 Λ ℓ F ((j : ℂ) / (n1 : ℂ))
              ((aux_sym_74 ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) /
                ((2 * aux_sym_5232 ℓ : ℕ) : ℂ)))‖ ≤ aux_decl_401 ℓ

def numberFieldMvpolyRingHomDef_11 : Prop :=
  ∀ (l : ℂ) (Λ : AuxNs420 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), AuxNs327 Λ ℓ K1 ι l1 r → ∀ n1 : ℕ, Odd n1 →
      2 * aux_sym_7793 ℓ * aux_sym_5232 ℓ / aux_sym_6285 ℓ ≤ n1 → (n1 : ℝ) ≤ 3 * aux_sym_7793 ℓ * aux_sym_5232 ℓ / aux_sym_6285 ℓ →
        ∀ F : MvPolynomial (Fin 4) ℤ, (∀ i, F.degreeOf i < aux_sym_4818 ℓ) →
          (∀ m, |F.coeff m| ≤ 2 ^ aux_sym_5232 ℓ) →
          (∀ j : ℕ, j < n1 → ∀ k : ℕ, k < 2 * aux_sym_5232 ℓ →
            ‖mvpolyComplexCoeffDef_17 Λ ℓ F ((j : ℂ) / (n1 : ℂ))
              ((aux_sym_74 ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) /
                ((2 * aux_sym_5232 ℓ : ℕ) : ℂ)))‖ ≤ aux_decl_401 ℓ) →
            ∀ t s : ℂ, ‖t‖ ≤ aux_sym_74 ℓ → ‖s‖ ≤ aux_sym_74 ℓ →
              ‖mvpolyComplexCoeffDef_17 Λ ℓ F t s‖ ≤ Real.exp (-(14 / 10 * aux_sym_7793 ℓ * aux_sym_5232 ℓ))

def numberFieldMvpolyRingHomDef_10 : Prop :=
  ∀ (l : ℂ) (Λ : AuxNs420 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), AuxNs327 Λ ℓ K1 ι l1 r → ∀ F : MvPolynomial (Fin 4) ℤ,
      (∀ i, F.degreeOf i < aux_sym_4818 ℓ) →
      (∀ t s : ℂ, ‖t‖ ≤ aux_sym_74 ℓ → ‖s‖ ≤ aux_sym_74 ℓ →
        ‖mvpolyComplexCoeffDef_17 Λ ℓ F t s‖ ≤ Real.exp (-(14 / 10 * aux_sym_7793 ℓ * aux_sym_5232 ℓ))) →
        ∀ a : ℕ, a ≤ aux_sym_5232 ℓ → ∀ k : ℕ, k < aux_sym_5232 ℓ → ‖aux_sym_9676 Λ F a k‖ ≤ Real.exp (-(aux_sym_7793 ℓ * aux_sym_5232 ℓ / 4))

def numberFieldMvpolyRingHomDef_9 : Prop :=
  ∀ (l : ℂ) (Λ : AuxNs420 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), AuxNs327 Λ ℓ K1 ι l1 r → ∀ F : MvPolynomial (Fin 4) ℤ,
      (∀ i, F.degreeOf i < aux_sym_4818 ℓ) → (∀ m, |F.coeff m| ≤ 2 ^ aux_sym_5232 ℓ) →
        ∀ a : ℕ, a ≤ aux_sym_5232 ℓ → ∀ k : ℕ, k < aux_sym_5232 ℓ →
          ‖aux_sym_9676 Λ F a k‖ ≤ Real.exp (-(aux_sym_7793 ℓ * aux_sym_5232 ℓ / 4)) → aux_sym_9676 Λ F a k = 0

def mvpolyComplexAevalDef_14 : Prop :=
  ∀ (l : ℂ) (Λ : AuxNs420 l) (T : ℕ) (P : aux_sym_7951),
    (∀ a : ℕ, a ≤ T → ∀ k : ℕ, k < T →
      MvPolynomial.aeval Λ.aux_decl_421 ((⇑(Λ.aux_sym_3308 (Λ.aux_sym_3055 + (a : ℂ) • Λ.aux_sym_2416)))^[k] P) = 0) →
      ∀ κ : Fin 2 → ℕ, κ 0 + κ 1 < T → MvPolynomial.aeval Λ.aux_decl_421 (Λ.aux_sym_7216 κ P) = 0

theorem aux_lem_12572 (h_step_16828 : auxDef_5815) (h4 : aux_sym_705) (h_step_2337 : numberFieldMvpolyRingHomDef_11) (h_step_35621 : numberFieldMvpolyRingHomDef_10) (h_step_20494 : numberFieldMvpolyRingHomDef_9) (h_step_21370 : mvpolyComplexAevalDef_14) : auxDef_1718 := by
  intro l Λ ℓ K1 _ _ ι l1 r hl hg hh hd aux_sym_464
  have H : AuxNs327 Λ ℓ K1 ι l1 r := ⟨hl, hg, hh, hd, aux_sym_464⟩
  obtain ⟨n1, hodd, hlo, hhi⟩ := h_step_16828 ℓ aux_sym_464
  obtain ⟨F, hF0, aux_sym_8921, h_step_36023, h_step_27836⟩ := h4 l Λ ℓ K1 ι l1 r H n1 hodd hlo hhi
  refine ⟨F, hF0, aux_sym_8921, ?_⟩
  have h_step_41736 := h_step_2337 l Λ ℓ K1 ι l1 r H n1 hodd hlo hhi F aux_sym_8921 h_step_36023 h_step_27836
  have hγ := h_step_35621 l Λ ℓ K1 ι l1 r H F aux_sym_8921 h_step_41736
  exact h_step_21370 l Λ (aux_sym_5232 ℓ) _ fun a ha k hk => h_step_20494 l Λ ℓ K1 ι l1 r H F aux_sym_8921 h_step_36023 a ha k hk (hγ a ha k hk)

end

end aux_sym_8266.aux_sym_6392.A
