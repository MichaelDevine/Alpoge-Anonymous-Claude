import Proofs.PolynomialRings.IntegralPointsWittSubspaceNs8

noncomputable section
namespace Arithmetic2.IntegralPoints
open NumberField Polynomial PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 IsDedekindDomain
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)
open D (wittPrimeDef_4 wittPrimeDef_28 polynomialRingsDef_92 linearRecurrenceDef_156)
open WittSubspaceNs70 (logHeightFinrankDef_2)

def ArtinGaloisStruct12 (a N d : ℕ) : ℝ := 30 * a * N ^ 2 * d

section
variable {F : Type} [Field F] [NumberField F]
def AbelianHeightsNs314 (G : (𝓞 F)[X][X]) (Λ : ℝ) : Prop := ∀ i j, logHeightFinrankDef_2 ((G.coeff i).coeff j) ≤ Λ
abbrev up (G : (𝓞 F)[X][X]) : F[X][X] := G.map (mapRingHom (algebraMap (𝓞 F) F))
end

def ArtinGaloisNs80 : Prop := ∀ (a N l d : ℕ) (F : Type) [Field F] [NumberField F] (G : F[X][X]) (s t : F),
  Module.finrank ℚ F = d → Data2 a N l G → Irreducible (G.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) →
  linearRecurrenceDef_156 G t s = 0 →
  ∃ (ArtinGaloisNs1534 : (𝓞 F)[X][X]) (l' j : ℕ) (s' : F), WittSubspaceNs8 a N ArtinGaloisNs1534 ∧ Data2 a N l' (up ArtinGaloisNs1534) ∧
    Irreducible ((up ArtinGaloisNs1534).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) ∧
    AbelianHeightsNs314 ArtinGaloisNs1534 (ArtinGaloisStruct12 a N d ^ 3 * (1 + polynomialRingsDef_30 G)) ∧ Real.log (l' + 1) ≤ Real.log (l + 1) + ArtinGaloisStruct12 a N d * (1 + polynomialRingsDef_30 G) ∧
    linearRecurrenceDef_156 (up ArtinGaloisNs1534) (t + j) s' = 0 ∧ j ≤ d ∧ ∀ φ : F →+* ℂ, 1 / 2 ≤ ‖φ (t + j)‖

def CoreArithmeticNs2822 : Prop := ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (t : F)
  (Y : ℝ), Module.finrank ℚ F = d → 1 ≤ m → (∀ φ : F →+* ℂ, 1 / 2 ≤ ‖φ t‖) → (∀ v ∉ S, v.valuation F t ≤ 1) →
  1 + Real.log |(discr F : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) ≤ Y →
  ∃ x w u1 core_arithmetic_eq_lem_20322 m0 : 𝓞 F, (x : F) = t * (w : F) ^ m ∧ x ≠ 0 ∧ w ≠ 0 ∧ m0 ≠ 0 ∧ m0 = u1 * x + core_arithmetic_eq_lem_20322 * w ∧
    logHeightFinrankDef_2 x ≤ AbcStatement.ht t + (10 * m * d) ^ 3 * Y ∧ m * logHeightFinrankDef_2 w ≤ AbcStatement.ht t + (10 * m * d) ^ 3 * Y ∧
    logHeightFinrankDef_2 u1 ≤ AbcStatement.ht t + (10 * m * d) ^ 3 * Y ∧ logHeightFinrankDef_2 core_arithmetic_eq_lem_20322 ≤ AbcStatement.ht t + (10 * m * d) ^ 3 * Y ∧
    logHeightFinrankDef_2 m0 ≤ (10 * m * d) ^ 3 * Y ∧ d * (AbcStatement.ht t - 1) ≤ artinGaloisDef (Algebra.norm ℤ x)

def PolynomialRingsNs2082 : Prop := ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (ArtinGaloisNs1534 : (𝓞 F)[X][X]) (s t : F)
  (x w u1 core_arithmetic_eq_lem_20322 m0 : 𝓞 F) (Λ L : ℝ), 1 ≤ a → 2 ≤ N → WittSubspaceNs8 a N ArtinGaloisNs1534 → AbelianHeightsNs314 ArtinGaloisNs1534 Λ → linearRecurrenceDef_156 (up ArtinGaloisNs1534) t s = 0 →
  (x : F) = t * (w : F) ^ (2 * N) → m0 = u1 * x + core_arithmetic_eq_lem_20322 * w → logHeightFinrankDef_2 x ≤ L → 2 * N * logHeightFinrankDef_2 w ≤ L → logHeightFinrankDef_2 m0 ≤ Λ →
  ∃ y : 𝓞 F, logHeightFinrankDef_2 y ≤ a * L + Λ + ArtinGaloisStruct12 a N 1 ∧ ∀ q, (rho a N ArtinGaloisNs1534 m0 q).totalDegree ≤ 2 * a * N ^ 2 ∧
    (∀ μ, logHeightFinrankDef_2 ((rho a N ArtinGaloisNs1534 m0 q).coeff μ) ≤ Λ + ArtinGaloisStruct12 a N 1) ∧
    MvPolynomial.eval ![x, y, w, u1, core_arithmetic_eq_lem_20322] (rho a N ArtinGaloisNs1534 m0 q) = 0

def PolynomialRingsNs338 : Prop := ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (ArtinGaloisNs1534 H : (𝓞 F)[X][X]) (Λ : ℝ),
  1 ≤ a → 2 ≤ N → WittSubspaceNs8 a N ArtinGaloisNs1534 → H.natDegree ≤ N → (∀ i, (H.coeff i).natDegree ≤ a * (N - i)) → AbelianHeightsNs314 ArtinGaloisNs1534 Λ → AbelianHeightsNs314 H Λ →
  (norm_integral_eq_of_measurable_lem ArtinGaloisNs1534 H).natDegree ≤ a * N ^ 2 ∧ ∀ j, logHeightFinrankDef_2 ((norm_integral_eq_of_measurable_lem ArtinGaloisNs1534 H).coeff j) ≤ ArtinGaloisStruct12 a N 1 ^ 4 * (1 + Λ)

def AbelianHeightsNs158 : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (A : (𝓞 F)[X]) (t : F) (L : ℝ), A ≠ 0 →
  A.natDegree ≤ n → (∀ j, logHeightFinrankDef_2 (A.coeff j) ≤ L) → (A.map (algebraMap (𝓞 F) F)).eval t = 0 →
  AbcStatement.ht t ≤ 2 * (n + 1) * (1 + L)

def IsFinrankCoeffNatDegExistsPred2 : Prop := ∀ (n N d : ℕ) (F : Type) [Field F] [NumberField F] (A B : (𝓞 F)[X]) (L : ℝ),
  Module.finrank ℚ F = d → A ≠ 0 → A.natDegree ≤ n → B.natDegree ≤ n → (∀ j, logHeightFinrankDef_2 (A.coeff j) ≤ L) →
  (∀ j, logHeightFinrankDef_2 (B.coeff j) ≤ L) →
  (∀ h : F[X], h ∣ A.map (algebraMap (𝓞 F) F) → h ∣ B.map (algebraMap (𝓞 F) F) → h.natDegree + N < A.natDegree) →
  ∃ E : ℤ, E ≠ 0 ∧ artinGaloisDef E ≤ 50 * d * (n + 1) ^ 2 * (1 + L) ∧ ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), (E : K) ≠ 0 →
    A.map φ ≠ 0 ∧ ∀ h : K[X], h ∣ A.map φ → h ∣ B.map φ → h.natDegree + N < (A.map φ).natDegree

def CoreArithmeticNs2724 : Prop := ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F] (ArtinGaloisNs1534 : (𝓞 F)[X][X]) (Λ : ℝ),
  Module.finrank ℚ F = d → 1 ≤ a → 2 ≤ N → WittSubspaceNs8 a N ArtinGaloisNs1534 → AbelianHeightsNs314 ArtinGaloisNs1534 Λ →
  Irreducible ((up ArtinGaloisNs1534).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) →
  ∃ E : ℤ, E ≠ 0 ∧ artinGaloisDef E ≤ ArtinGaloisStruct12 a N d ^ 10 * (1 + Λ) ∧ ∀ (p : ℕ) [Fact p.Prime] (φ : 𝓞 F →+* AlgClosureLoc6 p),
    ¬ (p : ℤ) ∣ E → N < p → Irreducible (ArtinGaloisNs1534.map (mapRingHom φ))

def ArtinGaloisNs3078 : Prop := ∀ (a N l d : ℕ) (F : Type) [Field F] [NumberField F] (ArtinGaloisNs1534 : (𝓞 F)[X][X]) (m0 : 𝓞 F)
  (z : Fin 5 → 𝓞 F) (Λ L : ℝ), Module.finrank ℚ F = d → WittSubspaceNs8 a N ArtinGaloisNs1534 → Data2 a N l (up ArtinGaloisNs1534) →
  Irreducible ((up ArtinGaloisNs1534).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → AbelianHeightsNs314 ArtinGaloisNs1534 Λ → Real.log (l + 1) ≤ Λ →
  logHeightFinrankDef_2 m0 ≤ Λ → logHeightFinrankDef_2 (z 0) ≤ L → 2 * N * logHeightFinrankDef_2 (z 2) ≤ L → z 0 ≠ 0 → z 2 ≠ 0 → m0 ≠ 0 →
  (norm_integral_eq_of_measurable_lem (up ArtinGaloisNs1534) (derivative (up ArtinGaloisNs1534))).eval ((z 0 : F) / (z 2 : F) ^ (2 * N)) ≠ 0 →
  (∀ q, MvPolynomial.eval z (rho a N ArtinGaloisNs1534 m0 q) = 0) →
  ∃ M : ℤ, M ≠ 0 ∧ artinGaloisDef M ≤ ArtinGaloisStruct12 a N d ^ 12 * (1 + Λ) + ArtinGaloisStruct12 a N d * L ∧
    ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (AlgClosureLoc6 p)), ¬ (p : ℤ) ∣ M → N < p →
      CoreArithmeticNs3170 a N l p (ArtinGaloisNs1534.map (mapRingHom σ)) (σ m0) fun i => σ (z i)

def IsMvpolyPolyEqPred110 : Prop := ∀ (a N : ℕ) (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (G : R[X][X]) (m0 : R)
  (q : Fin 2), rho a N (G.map (mapRingHom φ)) (φ m0) q = MvPolynomial.map φ (rho a N G m0 q)

def WittSubspaceRingNs : Prop := PolynomialRingsNs338 → IsFinrankCoeffNatDegExistsPred2 → CoreArithmeticNs2724 → IsMvpolyPolyEqPred110 → ArtinGaloisNs3078

end Arithmetic2.IntegralPoints
