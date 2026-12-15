module
public import Proofs.PolynomialRings.AbelianHeightsAbelianHeightsNs38

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace WittSubspaceNs72

variable {ι : Type} [DecidableEq ι] (V : WittSubspaceNs72 ι)

structure MvpolyPolyStruct100 where
  tower : ι
  convex_measure_eventually_lem_12 : tower ∈ V.dependent
  degree : ℕ
  degree_pos : 0 < degree
  leading : MvPolynomial ι ℤ
  remainder : MvPolynomial ι ℤ
  deg_eq_fld : V.eqn ⟨tower, convex_measure_eventually_lem_12⟩ = leading * X tower ^ degree + remainder
  deg_lt_fld : remainder.degreeOf tower < degree
  prop_fld_638 : ∀ v ∈ (V.eqn ⟨tower, convex_measure_eventually_lem_12⟩).vars, v ∉ V.dependent ∨ v = tower
  prop_fld_84 : ∀ v ∈ leading.vars, v ∉ V.dependent
  denominator : MvPolynomial ι ℤ
  prop_fld_316 : ∀ v ∈ denominator.vars, v ∉ V.dependent
  mvpolyPolyMvpolyDef_170 : ι → MvPolynomial ι ℤ
  prop_fld_1594 : ∀ x ∈ V.dependent, x ≠ tower → ∀ v ∈ (mvpolyPolyMvpolyDef_170 x).vars,
    v ∉ V.dependent ∨ v = tower
  prop_fld_1286 : ∀ x : V.dependent, (x : ι) ≠ tower →
    V.eqn x = denominator * X (x : ι) - mvpolyPolyMvpolyDef_170 x
  discriminant : MvPolynomial ι ℤ
  discr_mem_fld : ∀ v ∈ discriminant.vars, v ∉ V.dependent
  wittSubspaceDef_508 : MvPolynomial ι ℤ
  IsCoprimeAbsNeZeroPred6 : MvPolynomial ι ℤ
  artin_galois_eq_lem_1140 : wittSubspaceDef_508 * V.eqn ⟨tower, convex_measure_eventually_lem_12⟩ +
    IsCoprimeAbsNeZeroPred6 * pderiv tower (V.eqn ⟨tower, convex_measure_eventually_lem_12⟩) = discriminant
  val_fld_3820 : leading ∣ V.Δ
  val_fld_5818 : denominator ∣ V.Δ
  discr_dvd_fld : discriminant ∣ V.Δ

def ArtinGaloisNs92 : Prop := Nonempty V.MvpolyPolyStruct100

end WittSubspaceNs72

def polynomialRingsDef_918 (s : ℕ) : ℕ := (s + 2) ^ 2

def polynomialRingsDef_102 (s : ℕ) : ℕ := 8 * (s + 2) ^ 3

def MvpolyPolyTotDegStruct22 (T C : ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : WittSubspaceNs72 ι) (s : ℕ), V.ArtinGaloisNs92 →
    V.AbelianHeightsNs38 s → ∀ (K : Type) [Field K] (f : MvPolynomial ι K),
      (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
        aeval x V.Δ ≠ 0 → aeval x f = 0) →
      ∃ c : V.dependent → MvPolynomial ι K,
        (∀ i, (c i).totalDegree ≤ C s * (f.totalDegree + 1)) ∧
        map (Int.castRingHom K) V.Δ ^ (T s * (f.totalDegree + 1)) * f =
          ∑ i, c i * map (Int.castRingHom K) (V.eqn i)

def IsComputableExistsPred226 : Prop :=
  ∃ T C : ℕ → ℕ, Computable T ∧ Computable C ∧ MvpolyPolyTotDegStruct22 T C

def polynomialRingsDef_1198 (s : ℕ) : ℕ := 2 * (s + 1) ^ 4

def polynomialRingsDef_476 (s k : ℕ) : ℕ := k * (polynomialRingsDef_1198 s + s + 1)

def polynomialRingsDef_62 (s k : ℕ) : ℕ :=
  k + (polynomialRingsDef_1198 s + s + 1 + polynomialRingsDef_476 s k + k) * k + k * s

def polynomialRingsDef_720 (T : ℕ → ℕ) (s k : ℕ) : ℕ := k + T s * (polynomialRingsDef_476 s k + 1)

def polynomialRingsDef_484 (T C : ℕ → ℕ) (s k : ℕ) : ℕ :=
  k + polynomialRingsDef_62 s k + s + (polynomialRingsDef_476 s k + 1) * (s * T s + C s)

def PrimeStruct84 (T k₁ p₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : WittSubspaceNs72 ι) (s k : ℕ), V.ArtinGaloisNs92 →
    V.AbelianHeightsNs38 s → ∀ (p : ℕ) [Fact p.Prime], p₀ s k < p →
    ∀ A : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2), A ∈ IsSubmoduleAbsLePred p _ _ 1 k →
      (∀ (S : Type) [Field S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p ι S), V.IsWittSubspacePropPred52 x →
        ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x A = 0) →
      ∃ B : V.dependent → Fin 2 → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2),
        (∀ i j, B i j ∈ IsSubmoduleAbsLePred p _ _ 1 (k₁ s k)) ∧
        V.primeDef_178 p ^ T s k * A = ∑ i, ∑ j, B i j * (V.primePrimeDef p i).coeff j

def IsComputableExistsPred168 : Prop :=
  ∃ T k₁ p₀ : ℕ → ℕ → ℕ, Computable₂ T ∧ Computable₂ k₁ ∧ Computable₂ p₀ ∧
    PrimeStruct84 T k₁ p₀

end Arithmetic2.AbelianHeights
