import Proofs.SchemesCurves.AbelianSettingAlgebraic2

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain Height Module Matrix Filter

variable {K : Ground} {g h m : ℕ}

namespace AbelianVariety

variable {A : AbelianVariety K}

abbrev WittSubspaceNs60 (A : AbelianVariety K) : Type := A.CoreArithmeticNs62 (RingHom.id K)

def WittSubspaceNs1084.IsAbelianHeightsExistsPred134 (c : A.WittSubspaceNs1084 m) (P : A.WittSubspaceNs60) (y : Fin m → K) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ y j ≠ 0 ∧ ∀ i, y i = y j * value_2 P.left _ (c.ratio j i)

noncomputable def WittSubspaceNs1084.height_2 [NumberField K] (c : A.WittSubspaceNs1084 m) (P : A.WittSubspaceNs60) : ℝ :=
  sInf {t | ∃ y, c.IsAbelianHeightsExistsPred134 P y ∧ t = logHeight y / finrank ℚ K}

def WittSubspaceNs1084.IsTendstoEqPred22 [NumberField K] (c : A.WittSubspaceNs1084 m) (P : A.WittSubspaceNs60) (q : ℝ) : Prop :=
  Tendsto (fun j : ℕ => (c.height_2 (P ^ j) + c.height_2 (P ^ j)⁻¹) / (2 * j ^ 2)) atTop (nhds q)

def IsDense (S : Set A.WittSubspaceNs60) : Prop :=
  ∀ O : A.X.left.Opens, (O : Set A.X.left).Nonempty → ∃ Q ∈ S, ⊤ ≤ Q.left ⁻¹ᵁ O

def abelianHeightsDef_8 (P : A.WittSubspaceNs60) : Set A.WittSubspaceNs60 := .range fun j : ℤ => P ^ j

def submoduleDef_120 (P : A.WittSubspaceNs60) : Set A.WittSubspaceNs60 := .range fun f : A.toGrp ⟶ A.toGrp => P ≫ f.hom.hom

end AbelianVariety

open AbelianVariety

def IsMatrixExistsPred200 (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Siegel h) (k : ℕ) : Prop := ∃ (N : Matrix (Fin h) (Fin g) ℂ)
  (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = k • 1 ∧ (∀ z ∈ Λ, N *ᵥ z ∈ matrixMatrixDef_12 Ω) ∧ ∀ z ∈ matrixMatrixDef_12 Ω, Q *ᵥ z ∈ Λ

def ArtinGaloisStruct670 (c : ℕ → ℕ → ℕ)
    (p : ∀ {K : Ground} [NumberField K] {A : AbelianVariety K}, A.WittSubspaceNs60 → ℝ → ℕ → Prop) : Prop :=
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K) m (X : A.WittSubspaceNs1084 m) (P : A.WittSubspaceNs60) (q : ℝ),
    X.IsTendstoEqPred22 P q → p P q (c A.primeSpectrumDef_2 (finrank ℚ K))

def IsAbelianHeightsExistsPred112 (c : ℕ → ℕ → ℕ) : Prop := ArtinGaloisStruct670 c fun P q C => (∃ n, 0 < n ∧ n ≤ C ∧ P ^ n = 1) ∨ 1 ≤ C * q

def IsIdealNormIdealLogExistsPred (c : ℕ → ℕ → ℕ) : Prop := ArtinGaloisStruct670 c fun {_ _ A} P q C => A.primeSpectrumDef_2 ≠ 0 → IsDense (submoduleDef_120 P) →
  ∃ S : Finset _, (∀ w ∉ S, A.ArtinGaloisNs3078 w) ∧ 1 + ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ C * q

def IsAbelianHeightsNeZeroPred60 (c : ℕ → ℕ → ℕ) : Prop := ArtinGaloisStruct670 c fun {K _ A} P q C => A.primeSpectrumDef_2 ≠ 0 → IsDense (submoduleDef_120 P) →
  ∀ σ Λ, A.IsDiffOnDiffContExistsPred σ Λ → let H := C * (q + Real.log |(discr K : ℝ)|)
    (∃ Ω : Siegel (8 * A.primeSpectrumDef_2), MatrixLinearNs2824 Λ Ω ∧ IsLogHeightFinrankExistsPred6 Ω C H) ∧ ∀ Ω, CoreArithmeticNs150 Λ Ω 1 → IsLogHeightFinrankExistsPred6 Ω C H

def IsAbelianHeightsExistsPred168 (c : ℕ → ℕ → ℕ) : Prop := ArtinGaloisStruct670 c fun {_ _ A} P q C => A.primeSpectrumDef_2 ≠ 0 →
  IsDense (abelianHeightsDef_8 P) → ∀ σ Λ, A.IsDiffOnDiffContExistsPred σ Λ →
    ∃ h ≤ 8 * A.primeSpectrumDef_2, ∃ (Ω : Siegel h) (k : ℕ), 0 < k ∧ k ≤ C ∧ IsMatrixExistsPred200 Λ Ω k ∧ IsLogHeightFinrankExistsPred6 Ω C (C * q)

def AbelianHeightsNs140 : Prop := (∀ (K : Ground) [NumberField K] (A : AbelianVariety K), (∃ m, Nonempty (A.WittSubspaceNs1084 m)) ∧
  ∀ P : A.WittSubspaceNs60, abelianHeightsDef_8 P ⊆ submoduleDef_120 P ∧ ∀ m (X : A.WittSubspaceNs1084 m), (∃ y, X.IsAbelianHeightsExistsPred134 P y) ∧
    (∀ y, X.IsAbelianHeightsExistsPred134 P y → X.height_2 P = logHeight y / finrank ℚ K) ∧ ∃ q, X.IsTendstoEqPred22 P q) ∧
  CoreArithmeticNs1458 1 fun A => ∃ P : A.WittSubspaceNs60, IsDense (abelianHeightsDef_8 P)

end AbelianSetting
