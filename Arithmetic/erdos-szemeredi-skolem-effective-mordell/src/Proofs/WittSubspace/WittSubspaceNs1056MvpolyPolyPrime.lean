module
public import Proofs.WittSubspace.WittSubspaceNs1056NormLePred22

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

def IsMvpolyPolyPrimeEqPred12 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ), (wittMvpolyPolyDef_52 p Φ).coeff 0 = lo p (mvpolyPolyMvpolyDef_204 p Φ)

def IsMvpolyPolyDerivEqPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ),
  (wittMvpolyPolyDef_52 p Φ).coeff 1 = lo p (pderiv 0 (mvpolyPolyMvpolyDef_204 p Φ)) ^ p * X (IsNormLePred22 0 1) + lo p (pderiv 1 (mvpolyPolyMvpolyDef_204 p Φ)) ^ p * X (IsNormLePred22 1 1) +
    lo p (mvpolyPolyMvpolyDef_56 p Φ)

def IsMvpolyPolyWeightedHomogEqPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ),
  IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) Ψ δ →
  IsCoreArithmeticEqPred10 p a b (mvpolyPolyDerivDef_54 p b Ψ) = C (b : CoreArithmeticNs2718 p) * X (IsNormLePred22 1 0) ^ p * (wittMvpolyPolyDef_52 p Ψ).coeff 1 -
          C (δ : CoreArithmeticNs2718 p) * (wittMvpolyPolyDef_52 p Ψ).coeff 0 ^ p * X (IsNormLePred22 1 1) ∧
  IsCoreArithmeticEqPred10 p a b (mvpolyPolyDerivDef_80 p a Ψ) = C (a : CoreArithmeticNs2718 p) * X (IsNormLePred22 0 0) ^ p * (wittMvpolyPolyDef_52 p Ψ).coeff 1 -
          C (δ : CoreArithmeticNs2718 p) * (wittMvpolyPolyDef_52 p Ψ).coeff 0 ^ p * X (IsNormLePred22 0 1)

def IsPolyPrimeEqPred2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b : ℕ) (x : Fin 2 → ℤ) (f : MatrixLinearNs1918 p),
  artin_galois_mem_of_mvpoly_poly_lem_22 p a b x (Polynomial.C f) = eval (fun i => (x i : CoreArithmeticNs2718 p)) f

def IsPrimeMemPred18 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E : ℕ) (Q : ArtinGaloisNs444 p), IsWeightedHomogCoeffEqZeroPred p a b E Q →
  IsCoreArithmeticEqPred10 p a b Q ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 (CoreArithmeticNs2718 p) (wittMvpolyPolyDef_68 a b) ((E : ℝ) / p)

def IsPrimeSumExistsPred6 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ω : Fin 2 → ℝ) (n : ℕ) (F : CoreArithmeticNs16 (CoreArithmeticNs2718 p) wittPrimeDef_4) (G A : ℕ → CoreArithmeticNs16 (CoreArithmeticNs2718 p) wittPrimeDef_4)
  (w : ℝ) (g : ℕ → ℝ), F ∈ submoduleAbsDef_16 p wittPrimeDef_4 (CoreArithmeticNs2718 p) ω w → (∀ j, G j ∈ submoduleAbsDef_16 p wittPrimeDef_4 (CoreArithmeticNs2718 p) ω (g j)) →
  F = ∑ j ∈ Finset.range (n + 1), G j * A j →
  ∃ A' : ℕ → CoreArithmeticNs16 (CoreArithmeticNs2718 p) wittPrimeDef_4, (∀ j, A' j ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 (CoreArithmeticNs2718 p) ω (w - g j)) ∧ F = ∑ j ∈ Finset.range (n + 1), G j * A' j

def IsMvpolyPolyWeightedHomogExistsPred32 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ),
  mvpolyPolyDerivDef_70 p b (mvpolyPolyDerivDef_54 p b Ψ) = -Polynomial.C (C (b : CoreArithmeticNs2718 p) * X 1 ^ p * mvpolyPolyMvpolyDef_204 p Ψ ^ (p - 1) * pderiv 0 (mvpolyPolyMvpolyDef_204 p Ψ)) ∧
  (IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) Ψ δ → ∀ l m : ZMod p,
    ∃ g : MatrixLinearNs1918 p, mvpolyPolyDerivDef_70 p b (polyZmodMvpolyDef p a b l m Ψ) = Polynomial.C (mvpolyPolyMvpolyDef_204 p Ψ ^ (p - 1) * g))

def PolynomialRingsNs1418 : Prop := ∀ (p : ℕ) [Fact p.Prime] (b : ℕ) (f : ArtinGaloisNs444 p),
  (mvpolyPolyDerivDef_70 p b)^[p] f = Polynomial.C (C (b : CoreArithmeticNs2718 p) * X 1 ^ p) * Polynomial.derivative f

def IsPrimeNatDegLePred : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E : ℕ) (f g : ArtinGaloisNs444 p),
  (IsWeightedHomogCoeffEqZeroPred p a b E f → IsWeightedHomogCoeffEqZeroPred p a b (E - a) (mvpolyPolyDerivDef_70 p b f)) ∧ (mvpolyPolyDerivDef_70 p b f).natDegree ≤ f.natDegree ∧
  mvpolyPolyDerivDef_70 p b (f * g) = mvpolyPolyDerivDef_70 p b f * g + f * mvpolyPolyDerivDef_70 p b g ∧ mvpolyPolyDerivDef_70 p b (f + g) = mvpolyPolyDerivDef_70 p b f + mvpolyPolyDerivDef_70 p b g

def IsPrimeEqPred102 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b : ℕ) (h : MatrixLinearNs1918 p) (om Q : ArtinGaloisNs444 p), IsPolyWeightedHomogMatrixExistsPred p a b h om → IsPolyWeightedHomogPrimeExistsPred p a b h om 0 Q

def IsPrimeEqPred130 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b r : ℕ) (h : MatrixLinearNs1918 p) (om Q : ArtinGaloisNs444 p),
  IsPolyWeightedHomogMatrixExistsPred p a b h om → IsPolyWeightedHomogPrimeExistsPred p a b h om r Q → IsPolyWeightedHomogPrimeExistsPred p a b h om (r - 1) (mvpolyPolyDerivDef_70 p b Q)

def IsPolyPrimeEqPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b r k : ℕ) (h g : MatrixLinearNs1918 p) (om Q : ArtinGaloisNs444 p),
  IsPolyWeightedHomogPrimeExistsPred p a b h om r Q → IsPolyWeightedHomogPrimeExistsPred p a b h om (r + k) (Polynomial.C (h ^ k * g) * Q)

def IsMvpolyPolyPrimeEqZeroPred2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ r : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (l m l' m' : ZMod p) (Q : ArtinGaloisNs444 p),
  Data2 a b δ Φ → ArtinGaloisNs210 p a b Φ → δ + 2 < p →
  IsRelPrime (CoreArithmeticNs2920 p l m Φ) (mvpolyPolyMvpolyDef_204 p Φ) → (a = b ∨ l * m = 0) → IsRelPrime (CoreArithmeticNs2920 p l' m' Φ) (mvpolyPolyMvpolyDef_204 p Φ) → (a = b ∨ l' * m' = 0) →
  IsPolyWeightedHomogPrimeExistsPred p a b (mvpolyPolyMvpolyDef_204 p Φ) (polyZmodMvpolyDef p a b l m Φ) r Q → IsPolyWeightedHomogPrimeExistsPred p a b (mvpolyPolyMvpolyDef_204 p Φ) (polyZmodMvpolyDef p a b l' m' Φ) r Q

def IsMvpolyPolyWeightedHomogEqZeroPred4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (l m : ZMod p),
  IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) Φ δ → IsRelPrime (CoreArithmeticNs2920 p l m Φ) (mvpolyPolyMvpolyDef_204 p Φ) → (a = b ∨ l * m = 0) →
  IsPolyWeightedHomogMatrixExistsPred p a b (mvpolyPolyMvpolyDef_204 p Φ) (polyZmodMvpolyDef p a b l m Φ)

def IsPrimeCoprimeLtPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b : ℕ) (x : Fin 2 → ℤ), 0 < a → 0 < b → Nat.Coprime a b → a * b < p →
  ¬ (p : ℤ) ∣ x 0 * x 1 → IsPolyWeightedHomogMatrixExistsPred p a b (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x)) (mvpolyPolyDerivDef_54 p b (mvpolyPolyDef_976 a b x))

def IsMvpolyPolyPrimeLtPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (x : Fin 2 → ℤ),
  Data2 a b δ Φ → ArtinGaloisNs210 p a b Φ → δ < p → ¬ (p : ℤ) ∣ x 0 * x 1 * eval x Φ → IsRelPrime (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x)) (mvpolyPolyMvpolyDef_204 p Φ)

def IsPrimeCoprimeNeZeroPred6 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E i : ℕ) (x : Fin 2 → ℤ) (Q : ArtinGaloisNs444 p),
  0 < a → 0 < b → Nat.Coprime a b → a * b < p → ¬ (p : ℤ) ∣ x 0 * x 1 → IsWeightedHomogCoeffEqZeroPred p a b E Q → i + 1 < p →
  IsPolyWeightedHomogPrimeExistsPred p a b (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x)) (mvpolyPolyDerivDef_54 p b (mvpolyPolyDef_976 a b x)) i Q →
  ¬ IsPolyWeightedHomogPrimeExistsPred p a b (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x)) (mvpolyPolyDerivDef_54 p b (mvpolyPolyDef_976 a b x)) (i + 1) Q →
  artin_galois_mem_of_mvpoly_poly_lem_22 p a b x ((mvpolyPolyDerivDef_70 p b)^[i] Q) ≠ 0


def IsDetPrimeNatDegNeZeroPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (b T : ℕ) (Q : ArtinGaloisNs444 p), 0 < b → b < p → Q ≠ 0 → Q.natDegree = T → T < p →
  (deriv_dvd_lem p b T Q).det ≠ 0

def IsDetPrimeNatDegLePred : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b T r m : ℕ) (h : MatrixLinearNs1918 p) (om Q : ArtinGaloisNs444 p),
  IsPolyWeightedHomogMatrixExistsPred p a b h om → Q.natDegree ≤ T → IsPolyWeightedHomogPrimeExistsPred p a b h om r Q →
  m + T * (T + 1) / 2 ≤ ∑ j ∈ Finset.range (T + 1), (r - p * j) → h ^ m ∣ (deriv_dvd_lem p b T Q).det

def IsWeightedHomogDetPrimeExistsPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E T : ℕ) (Q : ArtinGaloisNs444 p), IsWeightedHomogCoeffEqZeroPred p a b E Q →
  ∃ w : ℕ, (deriv_dvd_lem p b T Q).det.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) w ∧
    w ≤ ∑ j ∈ Finset.range (T + 1), (E - p * (a + b) * j)

def IsWeightedHomogPrimeSumNeZeroPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b w r : ℕ) (f : MatrixLinearNs1918 p) (h : Fin r → MatrixLinearNs1918 p) (δ m : Fin r → ℕ),
  0 < a → 0 < b → f ≠ 0 → f.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) w →
  (∀ s, (h s).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) (δ s) ∧ h s ^ m s ∣ f) →
  Pairwise (fun s t => IsRelPrime (h s) (h t)) → ∑ s, δ s * m s ≤ w

def IsWeightedHomogPrimeNatDegNeZeroPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E T r : ℕ) (h : Fin r → MatrixLinearNs1918 p) (om : Fin r → ArtinGaloisNs444 p) (δ i : Fin r → ℕ)
  (Q : ArtinGaloisNs444 p), 0 < a → 0 < b → b < p → Q ≠ 0 → Q.natDegree = T → T < p → IsWeightedHomogCoeffEqZeroPred p a b E Q →
  (∀ s, (h s).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) (δ s) ∧ IsPolyWeightedHomogMatrixExistsPred p a b (h s) (om s) ∧ IsPolyWeightedHomogPrimeExistsPred p a b (h s) (om s) (i s) Q) →
  Pairwise (fun s t => IsRelPrime (h s) (h t)) →
  ∑ s, (δ s : ℤ) * (2 * ∑ j ∈ Finset.range (T + 1), ((i s - p * j : ℕ) : ℤ) - T * (T + 1)) ≤
    (T + 1) * (2 * E - p * (a + b) * T)

def IsCoprimeLePred14 : Prop := ∀ a b w : ℕ, 0 < a → 0 < b → Nat.Coprime a b → w + 1 ≤ a * b * (CombinatoricsGraphNs300 a b w + 1)

def IsMvpolyPolyWeightedHomogExistsPred48 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ E T n : ℕ) (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ),
  0 < a → 0 < b → Nat.Coprime a b → a * b ∣ δ → δ < p → IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) Φ δ → mvpolyPolyMvpolyDef_204 p Φ ≠ 0 →
  IsRelPrime (CoreArithmeticNs2920 p l m Φ) (mvpolyPolyMvpolyDef_204 p Φ) → (a = b ∨ l * m = 0) →
  ∑ j ∈ Finset.range (T + 1), p * (n - j) * (δ / (a * b)) < ∑ j ∈ Finset.range (T + 1), (if p * (a + b) * j ≤ E then CombinatoricsGraphNs300 a b (E - p * (a + b) * j) else 0) →
  ∃ Q : ArtinGaloisNs444 p, Q ≠ 0 ∧ IsWeightedHomogCoeffEqZeroPred p a b E Q ∧ Q.natDegree ≤ T ∧ IsPolyWeightedHomogPrimeExistsPred p a b (mvpolyPolyMvpolyDef_204 p Φ) (polyZmodMvpolyDef p a b l m Φ) (p * n) Q

def FinrankLogStruct : Prop := ∀ a b δ ν p : ℕ, 0 < a → a ≤ b → Nat.Coprime a b → a + b < δ → a * b ∣ δ → 1 ≤ ν →
  (δ + ν + 2) ^ 5 < p → ∃ T E : ℕ, 2 * δ * T ≤ (δ + ν + 2) ^ 3 ∧
  ∑ j ∈ Finset.range (T + 1), p * (ν - j) * (δ / (a * b)) < ∑ j ∈ Finset.range (T + 1), (if p * (a + b) * j ≤ E then CombinatoricsGraphNs300 a b (E - p * (a + b) * j) else 0) ∧
  ∀ T' i : ℕ, T' ≤ T →
    (δ : ℤ) * (2 * ∑ j ∈ Finset.range (T' + 1), ((p * ν - p * j : ℕ) : ℤ) - T' * (T' + 1)) +
      (a * b : ℕ) * (2 * ∑ j ∈ Finset.range (T' + 1), ((i - p * j : ℕ) : ℤ) - T' * (T' + 1)) ≤
      (T' + 1) * (2 * E - p * (a + b) * T') →
    i + 1 < p ∧ ((E + i * (δ - a) : ℕ) : ℝ) ≤ p * (Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1)

def IsMvpolyPolySqrtExistsPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ ν : ℕ) (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ) (x : Fin 2 → ℤ),
  Data2 a b δ Φ → ArtinGaloisNs210 p a b Φ → 1 ≤ ν → (δ + ν + 2) ^ 5 < p →
  IsRelPrime (CoreArithmeticNs2920 p l m Φ) (mvpolyPolyMvpolyDef_204 p Φ) → (a = b ∨ l * m = 0) → ¬ (p : ℤ) ∣ x 0 * x 1 * eval x Φ →
  ∃ (Q : ArtinGaloisNs444 p) (E T : ℕ), Q.natDegree ≤ T ∧ 2 * δ * T ≤ (δ + ν + 2) ^ 3 ∧ IsWeightedHomogCoeffEqZeroPred p a b E Q ∧
    (E : ℝ) ≤ p * (Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1) ∧
    IsPolyWeightedHomogPrimeExistsPred p a b (mvpolyPolyMvpolyDef_204 p Φ) (polyZmodMvpolyDef p a b l m Φ) (p * ν) Q ∧ artin_galois_mem_of_mvpoly_poly_lem_22 p a b x Q ≠ 0

def IsPolyWeightedHomogPrimeExistsPred2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E T abs_lt_lem_228 : ℕ) (u v : MatrixLinearNs1918 p) (Q : ArtinGaloisNs444 p), Q.natDegree ≤ T →
  ∃ c : ℕ → MatrixLinearNs1918 p, Polynomial.C (u ^ T) * Q =
      ∑ j ∈ Finset.range (T + 1), Polynomial.C (c j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j ∧
    (IsWeightedHomogCoeffEqZeroPred p a b E Q → u.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) abs_lt_lem_228 →
      v.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) (abs_lt_lem_228 + p * (a + b)) →
      ∀ j, (c j).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) (E + T * abs_lt_lem_228 - j * (abs_lt_lem_228 + p * (a + b))))

def IsPolyPrimeNatDegLePred : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b r T : ℕ) (h u v : MatrixLinearNs1918 p) (c : ℕ → MatrixLinearNs1918 p) (Q : ArtinGaloisNs444 p),
  IsRelPrime u h → IsPolyWeightedHomogPrimeExistsPred p a b h (Polynomial.C u * Polynomial.X + Polynomial.C v) r Q → Q.natDegree ≤ T →
  Polynomial.C (u ^ T) * Q =
    ∑ j ∈ Finset.range (T + 1), Polynomial.C (c j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j →
  ∀ j ≤ T, h ^ (r - p * j) ∣ c j

def SumStruct62 : Prop := ∀ (R : Type) [CommRing R] (A B β γ : R) (ν T : ℕ) (e : ℕ → R), ∃ A' : ℕ → R,
  ∑ j ∈ Finset.range (T + 1), A ^ (ν - j) * e j * (β * B + γ * A) ^ j =
    ∑ j ∈ Finset.range (ν + 1), A ^ (ν - j) * B ^ j * A' j

def IdealMatrixDetStruct : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b wf matrixDef_798 K : ℕ) (f g : MatrixLinearNs1918 p) (i : Fin 2), 0 < a → 0 < b → Nat.Coprime a b →
  f.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) wf → g.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) matrixDef_798 → IsRelPrime f g →
  wf + matrixDef_798 < Arithmetic2.Roth.wt a b i * K + a + b → ∃ A B : MatrixLinearNs1918 p, X i ^ K = A * f + B * g

def IsMvpolyPolyWeightedHomogExistsPred24 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ), Data2 a b δ Φ → ArtinGaloisNs210 p a b Φ →
  δ + 2 < p → ∃ (l₁ m₁ l₂ m₂ : ZMod p) (w₁ w₂ : ℕ), w₁ < δ ∧ w₂ < δ ∧
    IsRelPrime (CoreArithmeticNs2920 p l₁ m₁ Φ) (mvpolyPolyMvpolyDef_204 p Φ) ∧ (a = b ∨ l₁ * m₁ = 0) ∧ (CoreArithmeticNs2920 p l₁ m₁ Φ).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) w₁ ∧
    IsRelPrime (CoreArithmeticNs2920 p l₂ m₂ Φ) (mvpolyPolyMvpolyDef_204 p Φ) ∧ (a = b ∨ l₂ * m₂ = 0) ∧ (CoreArithmeticNs2920 p l₂ m₂ Φ).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) w₂ ∧
    IsRelPrime (CoreArithmeticNs2920 p l₁ m₁ Φ) (CoreArithmeticNs2920 p l₂ m₂ Φ)

def IsMvpolyPolyPrimeExistsPred26 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ ν E T : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (Q : ArtinGaloisNs444 p),
  Data2 a b δ Φ → ArtinGaloisNs210 p a b Φ → 1 ≤ ν → (δ + ν + 2) ^ 5 < p → Q.natDegree ≤ T → 2 * δ * T ≤ (δ + ν + 2) ^ 3 →
  IsWeightedHomogCoeffEqZeroPred p a b E Q →
  (∀ l m : ZMod p, IsRelPrime (CoreArithmeticNs2920 p l m Φ) (mvpolyPolyMvpolyDef_204 p Φ) → (a = b ∨ l * m = 0) →
    IsPolyWeightedHomogPrimeExistsPred p a b (mvpolyPolyMvpolyDef_204 p Φ) (polyZmodMvpolyDef p a b l m Φ) (p * ν) Q) →
  ∀ i : Fin 2, ∃ (K : ℕ) (A : ℕ → CoreArithmeticNs16 (CoreArithmeticNs2718 p) wittPrimeDef_4), K ≤ (δ + ν + 2) ^ 3 ∧
    (∀ j, A j ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 (CoreArithmeticNs2718 p) (wittMvpolyPolyDef_68 a b) ((E : ℝ) / p + wittMvpolyPolyDef_68 a b i * K - δ * ν)) ∧
    IsPolynomialRingsExistsPred102 p wittPrimeDef_4 (CoreArithmeticNs2718 p) (X i) ^ K * IsCoreArithmeticEqPred10 p a b Q = ∑ j ∈ Finset.range (ν + 1),
      (wittMvpolyPolyDef_52 p Φ).coeff 0 ^ (p * (ν - j)) * (wittMvpolyPolyDef_52 p Φ).coeff 1 ^ j * A j

def IsMvpolyPolyLogExistsPred10 : Prop := ∀ (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ), Data2 a b δ Φ →
  ∃ D : ℤ, D ≠ 0 ∧ artinGaloisDef D ≤ 8 * δ * (Real.log (max 1 (PolynomialRingsNs2010 Φ)) + δ) ∧
    ∀ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ D → δ < p → ArtinGaloisNs210 p a b Φ


def IsMvpolyPolyDvdPred : Prop := ∀ (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ), Data2 a b δ Φ → a * b ∣ δ

def IsWeightedHomogPrimeCoprimeExistsPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ m w : ℕ) (h : MatrixLinearNs1918 p), 0 < a → 0 < b → Nat.Coprime a b → a * b ∣ δ →
  h ≠ 0 → h.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) δ →
  ∃ L : MatrixLinearNs1918 p →ₗ[CoreArithmeticNs2718 p] (Fin (m * (δ / (a * b))) → CoreArithmeticNs2718 p),
    ∀ f : MatrixLinearNs1918 p, f.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) w → L f = 0 → h ^ m ∣ f

end Arithmetic2.Roth.WittSubspaceNs1056
