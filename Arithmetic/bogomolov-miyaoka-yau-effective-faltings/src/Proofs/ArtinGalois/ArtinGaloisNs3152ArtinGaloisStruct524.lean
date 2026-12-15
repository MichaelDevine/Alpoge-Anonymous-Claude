import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticCount

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

set_option linter.unusedVariables false

def ArtinGaloisStruct524 : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0), CoreArithmeticCountNs L b → CoeffStruct8 L b

def IsArtinGaloisEqPred164 : Prop := ArtinGaloisStruct524

def IsArtinGaloisIffPred86 : Prop := IsCoreArithmeticPropPred76 fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F),
  ((∀ c, w (algebraMap Ω F c) = b c) → (ArtinGaloisNs1820 b w z ↔ w z ≤ 1 ∧ ∀ l : L, ¬w (z - IsAbelianHeightsLePred24 Ω l) < 1)) ∧
  (ArtinGaloisNs1820 b w z → w z = 1 ∧ ArtinGaloisNs1820 b w z⁻¹ ∧ (∀ c : Ω, z ≠ algebraMap Ω F c) ∧
    ∀ u e : Ω, b u = 1 → b e ≤ 1 → ArtinGaloisNs1820 b w (algebraMap Ω F u * z + algebraMap Ω F e))

def IsArtinGaloisEqPred462 : Prop := IsArtinGaloisIffPred86

def IsPolyExistsPred10 : Prop := IsCoreArithmeticPropPred76 fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F), ArtinGaloisNs1820 b w z →
  (∀ p, w (aeval z p) = mvpolyPolySuppDef_90 b p) ∧ Transcendental Ω z ∧
  ∀ (J : Type) [Finite J] (r : J → Ω⟮z⟯), ∃ (p : J → Polynomial Ω) (q : Polynomial Ω), mvpolyPolySuppDef_90 b q = 1 ∧
    ∀ j, w (r j) = mvpolyPolySuppDef_90 b (p j) ∧ (r j : F) * aeval z q = aeval z (p j)

def IsArtinGaloisEqPred2062 : Prop := ArtinGaloisStruct524 → IsPolyExistsPred10

def IsArtinGaloisExistsPred106 : Prop := IsCoreArithmeticPropPred76 fun L Ω F _ _ _ _ _ b =>
  ∀ z : F, Transcendental Ω z →
  ∃ w : Valuation Ω⟮z⟯ ℝ≥0, ArtinGaloisNs1820 b w (AdjoinSimple.gen Ω z)

def IsArtinGaloisEqPred824 : Prop := ArtinGaloisStruct524 → IsArtinGaloisExistsPred106

def ArtinGaloisStruct454 : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [Algebra.IsAlgebraic K E]
  (v : Valuation K ℝ≥0), ∃ w : Valuation E ℝ≥0, ∀ a, w (algebraMap K E a) = v a

def IsArtinGaloisEqPred902 : Prop := ArtinGaloisStruct454

def IsArtinGaloisEqPred214 : Prop := IsCoreArithmeticPropPred76 fun L Ω F _ _ _ _ _ b =>
  ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra K F] [IsScalarTower Ω K F] [Algebra.IsAlgebraic K F]
  (w₀ : Valuation K ℝ≥0) (w : Valuation F ℝ≥0), SchemesCurvesNs66 b w₀ → (∀ r, w (algebraMap K F r) = w₀ r) → SchemesCurvesNs66 b w

def IsArtinGaloisEqPred496 : Prop := IsArtinGaloisEqPred214

def IsArtinGaloisIffPred22 : Prop := IsCoreArithmeticPropPred76 fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F), ArtinGaloisNs1820 b w z → SchemesCurvesNs66 b (w.comap (algebraMap Ω⟮z⟯ F)) ∧
  (∀ w', ArtinGaloisNs1820 b w' z ↔ ∀ r : Ω⟮z⟯, w' r = w r) ∧ (Algebra.IsAlgebraic Ω⟮z⟯ F → SchemesCurvesNs66 b w)

def IsArtinGaloisEqPred858 : Prop := ArtinGaloisStruct524 → IsPolyExistsPred10 → IsArtinGaloisEqPred214 → IsArtinGaloisIffPred22

def ConvexMeasureNs14 : Prop := IsCoreArithmeticPropPred76 fun L Ω F _ _ _ _ _ b =>
  ∀ (ι : Type) [Finite ι] (v : ι → Valuation F ℝ≥0), Function.Injective v →
  (∀ i, SchemesCurvesNs66 b (v i)) → ∀ (a : ι → F) (s : ℝ≥0), 0 < s → ∃ f, ∀ i, v i (f - a i) < s

def IsWittSubspaceEqPred1024 : Prop := ArtinGaloisStruct524 → ConvexMeasureNs14

def IsInjIffPred4 : Prop := IsCoreArithmeticPropPred76 fun L Ω F _ _ _ _ _ b =>
  ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra K F] [IsScalarTower Ω K F] [FiniteDimensional K F]
  (w₀ : Valuation K ℝ≥0), SchemesCurvesNs66 b w₀ → ∃ (n : ℕ) (v : Fin (n + 1) → Valuation F ℝ≥0), Function.Injective v ∧
    ∀ w, (∀ r, w (algebraMap K F r) = w₀ r) ↔ ∃ i, v i = w

def IsArtinGaloisEqPred2232 : Prop := ArtinGaloisStruct454 → IsArtinGaloisEqPred214 → ConvexMeasureNs14 → IsInjIffPred4

def IsInjExistsPred24 : Prop := IsCoreArithmeticPropPred76 fun L Ω F _ _ _ _ _ b =>
  ∀ z : F, Transcendental Ω z → FiniteDimensional Ω⟮z⟯ F →
  ∃ (n : ℕ) (v : Fin (n + 1) → Valuation F ℝ≥0), Function.Injective v ∧ IsMatrixIffPred b v z

def IsArtinGaloisEqPred980 : Prop := IsArtinGaloisExistsPred106 → ArtinGaloisStruct454 → IsArtinGaloisIffPred22 → IsInjIffPred4 → IsInjExistsPred24

def CoreArithmeticNs2216 : Prop := IsCoreArithmeticPropPred76 fun L Ω F _ _ _ _ _ b =>
  ∀ [MatrixLinearNs232 Ω F] (ι : Type) [Fintype ι] [Nonempty ι] (v : ι → Valuation F ℝ≥0)
  (z : ι → F), Function.Injective v → (∀ i, ArtinGaloisNs1820 b (v i) (z i)) →
    ∃ (S : MatrixLinearNs2202 L) (V : CoreArithmeticNs3360 F S) (e : S.ι ≃ ι), CoreArithmeticNs1792 b V ∧ ∀ i, V.v i = v (e i) ∧ V.z i = z (e i)

def IsMatrixLinearEqPred518 : Prop := LinearRecurrenceNs64 → ArtinGaloisStruct524 → IsArtinGaloisIffPred86 → IsPolyExistsPred10 → CoreArithmeticNs2216

def IsInjExistsPred30 : Prop := IsCoreArithmeticPropPred76 fun L Ω F _ _ _ _ _ b =>
  ∀ (ι : Type) [Finite ι] (v : ι → Valuation F ℝ≥0), Function.Injective v →
  (∀ i, SchemesCurvesNs66 b (v i)) → ∀ σ : F ≃ₐ[Ω] F, IsOfFinOrder σ → σ ≠ 1 → ∀ i, (∃ j, ∀ a, v j a = v i (σ a)) →
    ∃ a, (∀ j, v j a ≤ 1) ∧ v i (σ a - a) = 1

def IsArtinGaloisEqPred2014 : Prop := ConvexMeasureNs14 → IsInjExistsPred30

def IsGaloisSubmoduleInjIffPred : Prop := IsCoreArithmeticPropPred76 fun L Ω F _ _ _ _ _ b =>
  ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra K F] [IsScalarTower Ω K F] [FiniteDimensional K F] [IsGalois K F]
  (ι : Type) [Fintype ι] [Nonempty ι] (v : ι → Valuation F ℝ≥0) (w₀ : Valuation K ℝ≥0), Function.Injective v →
  (∀ i, SchemesCurvesNs66 b (v i)) → (∀ w, (∀ r, w (algebraMap K F r) = w₀ r) ↔ ∃ i, v i = w) →
    AbelianHeightsNs22 w₀ (coreArithmeticDef_744 v) (⊤ : Submodule K F)

def IsArtinGaloisEqPred1572 : Prop := IsInjExistsPred30 → IsGaloisSubmoduleInjIffPred

def IsSubmoduleIffPred58 : Prop := IsCoreArithmeticPropPred76 fun L Ω F _ _ _ _ _ b =>
  ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra K F] [IsScalarTower Ω K F] [FiniteDimensional K F]
  (ι : Type) [Fintype ι] (v : ι → Valuation F ℝ≥0) (w₀ : Valuation K ℝ≥0), SchemesCurvesNs66 b w₀ →
  (∀ w, (∀ r, w (algebraMap K F r) = w₀ r) ↔ ∃ i, v i = w) → AbelianHeightsNs22 w₀ (coreArithmeticDef_744 v) (⊤ : Submodule K F)

def IsArtinGaloisEqPred342 : Prop := DegStruct10 → ArtinGaloisStruct454 → IsArtinGaloisEqPred214 → IsInjIffPred4 → IsGaloisSubmoduleInjIffPred → IsSubmoduleIffPred58

def IsSubmoduleEqPred14 : Prop := IsCoreArithmeticPropPred76 fun L Ω F _ _ _ _ _ b =>
  ∀ (z : F) (ι : Type) [Fintype ι] (v : ι → Valuation F ℝ≥0) (i : ι),
  FiniteDimensional Ω⟮z⟯ F → IsMatrixIffPred b v z → AbelianHeightsNs22 ((v i).comap (algebraMap Ω⟮z⟯ F)) (coreArithmeticDef_744 v) (⊤ : Submodule Ω⟮z⟯ F)

def IsArtinGaloisEqPred1326 : Prop := IsArtinGaloisIffPred22 → IsSubmoduleIffPred58 → IsSubmoduleEqPred14

def IsSubmoduleEqPred22 : Prop := IsCoreArithmeticPropPred76 fun L Ω F _ _ _ _ _ b =>
  ∀ (z : F) (ι : Type) [Fintype ι] [Nonempty ι] (v : ι → Valuation F ℝ≥0),
  FiniteDimensional Ω⟮z⟯ F → IsMatrixIffPred b v z → ∀ W : Submodule Ω F, Module.Finite Ω W → AbelianHeightsNs22 b (coreArithmeticDef_744 v) W

def IsArtinGaloisEqPred134 : Prop := DegStruct10 → ArtinGaloisStruct524 → IsPolyExistsPred10 → IsSubmoduleEqPred14 → IsSubmoduleEqPred22

def IsCoeffLePred18 : Prop := IsCoreArithmeticPropPred76 fun L Ω F _ _ _ _ _ b =>
  ∀ (z : F) [FiniteDimensional Ω⟮z⟯ F] (ι : Type) [Fintype ι]
  (v : ι → Valuation F ℝ≥0), IsMatrixIffPred b v z → ∀ a, (∀ i, v i a ≤ 1) → ∀ i, v i (Algebra.trace Ω⟮z⟯ F a) ≤ 1 ∧
    ∀ k, v i ((LinearMap.mulLeft Ω⟮z⟯ a).charpoly.coeff k) ≤ 1

def IsArtinGaloisEqPred1096 : Prop := IsPolyExistsPred10 → IsSubmoduleEqPred14 → IsArtinGaloisIffPred22 → IsCoeffLePred18

def IsPolyDerivCoeffExistsPred : Prop := IsCoreArithmeticPropPred76 fun L Ω F _ _ _ _ _ b =>
  ∀ (z : F) (ι : Type) [Fintype ι] (v : ι → Valuation F ℝ≥0),
  FiniteDimensional Ω⟮z⟯ F → IsMatrixIffPred b v z → ∀ a, (∀ i, v i a ≤ 1) → ∃ q : Polynomial Ω⟮z⟯,
    ∀ i, (∀ k, v i (q.coeff k) ≤ 1) ∧ v i (aeval a q) < 1 ∧ v i (aeval a (derivative q)) = 1

def IsArtinGaloisEqPred2120 : Prop := IsPolyExistsPred10 → IsCoeffLePred18 → IsArtinGaloisIffPred22 → IsPolyDerivCoeffExistsPred

def IsArtinGaloisLePred174 : Prop := IsCoreArithmeticPropPred76 fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F) (a : Derivation ℤ F F), ArtinGaloisNs1820 b w z →
  (∀ c, w (a (algebraMap Ω F c)) ≤ b c) → w (a z) ≤ 1 → ∀ r : Ω⟮z⟯, w (a r) ≤ w r

def IsArtinGaloisEqPred218 : Prop := ArtinGaloisStruct524 → IsPolyExistsPred10 → IsArtinGaloisLePred174

def PolynomialRingsNs448 : Prop := IsCoreArithmeticPropPred76 fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F) (a : Derivation ℤ F F), ArtinGaloisNs1820 b w z →
  FiniteDimensional Ω⟮z⟯ F → (∀ c, w (a (algebraMap Ω F c)) ≤ b c) → w (a z) ≤ 1 → ∀ f, w (a f) ≤ w f

def IsMatrixLinearEqPred1216 : Prop := IsPolyExistsPred10 → IsArtinGaloisIffPred22 → ConvexMeasureNs14 → IsInjExistsPred24 → IsSubmoduleEqPred14 → IsPolyDerivCoeffExistsPred → IsArtinGaloisLePred174 → PolynomialRingsNs448

def Bounded2 : Prop := IsCoreArithmeticPropPred76 fun L Ω F _ _ _ _ _ b =>
  ∀ [MatrixLinearNs232 Ω F] (w : Valuation F ℝ≥0) (z : F), ArtinGaloisNs1820 b w z →
  ∀ (r : ℕ) (e : Fin r → F), LinearIndependent Ω e → ∃ C : ℝ≥0, ∀ (a : Fin r → Ω) j, b (a j) ≤ C * w (∑ k, a k • e k)

def IsWittSubspaceEqPred1540 : Prop := LinearRecurrenceNs64 → IsArtinGaloisIffPred86 → PolynomialRingsNs448 → Bounded2

def IsSubmoduleEqPred18 : Prop := IsCoreArithmeticPropPred76 fun L Ω F _ _ _ _ _ b =>
  ∀ [MatrixLinearNs232 Ω F] (w : Valuation F ℝ≥0) (z : F), ArtinGaloisNs1820 b w z →
  ∀ W : Submodule Ω F, Module.Finite Ω W → AbelianHeightsNs22 b w W

def IsArtinGaloisEqPred668 : Prop := LinearRecurrenceNs64 → IsArtinGaloisIffPred86 → IsPolyExistsPred10 → IsArtinGaloisIffPred22 → ConvexMeasureNs14 → IsInjExistsPred24 → IsSubmoduleEqPred22 → Bounded2 →
  IsSubmoduleEqPred18

def ArtinGaloisStruct384 : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t → ∀ b : ArtinGaloisDefsNs6 L t, CoreArithmeticCountNs L b.1

def IsArtinGaloisEqPred706 : Prop := DegStruct10 → ArtinGaloisStruct384

def IsArtinGaloisEqPred1668 : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  V.ArtinGaloisNs206 b

def IsArtinGaloisEqPred86 : Prop := LinearRecurrenceNs64 → ArtinGaloisStruct524 → IsArtinGaloisIffPred86 → IsArtinGaloisIffPred22 → IsArtinGaloisEqPred1668

def IsSubmoduleNeZeroPred6 : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (s : S.ι → F) (W : Submodule Ω F), s ≠ 0 → Module.Finite Ω W →
  AbelianHeightsNs22 b (fun q => Finset.univ.sup fun i => V.v i (q * s i)) W

def IsArtinGaloisEqPred2100 : Prop := DegStruct10 → IsSubmoduleEqPred18 → IsArtinGaloisEqPred1668 → IsSubmoduleNeZeroPred6

def IsPolySumExistsPred2 : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, IsMatrixIffPred b V.v f → ∀ a ∈ V.A Ω f,
  ∃ (n : ℕ) (p : Fin n → Polynomial Ω), (∀ j, mvpolyPolySuppDef_90 b (p j) ≤ 1) ∧ a ^ n + ∑ j, aeval f (p j) * a ^ (j : ℕ) = 0

def IsArtinGaloisEqPred1232 : Prop := LinearRecurrenceNs64 → ArtinGaloisStruct524 → IsArtinGaloisIffPred86 → IsPolyExistsPred10 → IsCoeffLePred18 → IsPolySumExistsPred2

def IsArtinGaloisExistsPred394 : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, IsMatrixIffPred b V.v f → ∀ a ∈ V.A Ω f,
  (∀ β, V.MatrixLinearNs2330 f β → V.MatrixLinearNs2330 a β) ∧ (∀ x : Place Ω F, x.suppSumProdDef 0 f → b (x.val f) ≤ 1 → b (x.val a) ≤ 1) ∧
  ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → w f ≤ 1 →
    w a ≤ 1 ∧ ∀ l : L, w (f - IsAbelianHeightsLePred24 Ω l) < 1 → ∃ l' : L, w (a - IsAbelianHeightsLePred24 Ω l') < 1

def IsArtinGaloisEqPred484 : Prop := LinearRecurrenceNs64 → ArtinGaloisStruct524 → IsArtinGaloisEqPred1668 → IsPolySumExistsPred2 → IsArtinGaloisExistsPred394

def IsPolynomialRingsEqPred600 : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, IsMatrixIffPred b V.v f → V.CoreArithmeticStruct294 b f

def IsPolynomialRingsEqPred1038 : Prop := LinearRecurrenceNs64 → ArtinGaloisStruct524 → IsArtinGaloisIffPred86 → IsArtinGaloisEqPred1668 → IsArtinGaloisExistsPred394 → IsPolynomialRingsEqPred600

def ProdStruct2 : Prop :=
  ∀ (k ι : Type) [Field k] [Fintype ι] (K : ι → Type) [∀ i, Field (K i)] [∀ i, Algebra k (K i)]
  [∀ i, FiniteDimensional k (K i)] (α : ∀ i, K i), Algebra.norm k α = ∏ i, Algebra.norm k (α i)

def IsArtinGaloisEqPred1100 : Prop := ProdStruct2

def PolyMatrixSumStruct : Prop :=
  ∀ (k ι : Type) [Field k] [Fintype ι] (K : ι → Type) [∀ i, Field (K i)] [∀ i, Algebra k (K i)]
  (y α : ∀ i, K i) (d : ℕ) (ε : Fin d → ∀ i, K i) (m : Matrix (Fin d) (Fin d) (Polynomial k)) (q : Polynomial k),
  (∀ i, Transcendental k (y i)) →
  (∀ p : Fin d → Polynomial k, (∀ i, ∑ j, aeval (y i) (p j) * ε j i = 0) → p = 0) →
  (∀ u : ∀ i, K i, ∃ (p : Fin d → Polynomial k) (s : Polynomial k), s ≠ 0 ∧
    ∀ i, aeval (y i) s * u i = ∑ j, aeval (y i) (p j) * ε j i) →
  q ≠ 0 → (∀ j i, aeval (y i) q * α i * ε j i = ∑ l, aeval (y i) (m l j) * ε l i) →
    ∃ P Q : ι → Polynomial k, m.det * ∏ i, Q i = q ^ d * ∏ i, P i ∧
      ∀ i, Q i ≠ 0 ∧ (Algebra.norm k⟮y i⟯ (α i) : K i) * aeval (y i) (Q i) = aeval (y i) (P i)

def IsArtinGaloisEqPred1410 : Prop := ProdStruct2 → PolyMatrixSumStruct

def IsLinIndepSubmoduleLePred : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, IsMatrixIffPred b V.v f → ∃ (d : ℕ) (e : Fin d → F), (∀ i j, V.v i (e j) ≤ 1) ∧
  (∀ p : Fin d → Polynomial Ω, ∑ j, aeval f (p j) * e j = 0 → p = 0) ∧
  (∀ (J : Type) [Finite J] (a : J → F), ∃ (p : J → Fin d → Polynomial Ω) (q : Polynomial Ω), mvpolyPolySuppDef_90 b q = 1 ∧
    ∀ k, aeval f q * a k = ∑ j, aeval f (p k j) * e j ∧ ∀ j, mvpolyPolySuppDef_90 b (p k j) ≤ coreArithmeticDef_744 V.v (a k)) ∧
  (∀ p : Fin d → Polynomial L, (∀ i, ∑ j, aeval (V.red i f) (p j) * V.red i (e j) = 0) → p = 0) ∧
  ∀ u : ∀ i, S.K i, ∃ (p : Fin d → Polynomial L) (s : Polynomial L), s ≠ 0 ∧
    ∀ i, aeval (V.red i f) s * u i = ∑ j, aeval (V.red i f) (p j) * V.red i (e j)

def IsMatrixLinearEqPred804 : Prop := LinearRecurrenceNs64 → ArtinGaloisStruct524 → IsArtinGaloisIffPred86 → IsPolyExistsPred10 → ConvexMeasureNs14 → IsSubmoduleEqPred14 → IsArtinGaloisEqPred1668 → IsLinIndepSubmoduleLePred

def IsPolyProdExistsPred : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f a, IsMatrixIffPred b V.v f → (∀ i, V.v i a ≤ 1) →
  ∃ (p q : Polynomial Ω) (p' q' : Polynomial L) (P Q : S.ι → Polynomial L), IsPrimeExistsPred196 b p p' ∧ IsPrimeExistsPred196 b q q' ∧ q' ≠ 0 ∧
    (Algebra.norm Ω⟮f⟯ a : F) * aeval f q = aeval f p ∧ p' * ∏ i, Q i = q' * ∏ i, P i ∧ ∀ i, Q i ≠ 0 ∧
      (Algebra.norm L⟮V.red i f⟯ (V.red i a) : S.K i) * aeval (V.red i f) (Q i) = aeval (V.red i f) (P i)

def IsArtinGaloisEqPred2150 : Prop := ArtinGaloisStruct524 → IsPolyExistsPred10 → IsArtinGaloisEqPred1668 → PolyMatrixSumStruct → IsLinIndepSubmoduleLePred → IsPolyProdExistsPred

def PolySumStruct2 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (f a : F) (p q : Polynomial k),
  (∀ c : k, f ≠ algebraMap k F c) → a ≠ 0 → q ≠ 0 → (Algebra.norm k⟮f⟯ a : F) * aeval f q = aeval f p → p ≠ 0 ∧
    ∀ c : k, ∑ᶠ (x : Place k F) (_ : x.suppSumProdDef 0 f ∧ x.val f = c), x.nat_deg_exists_lem a = p.rootMultiplicity c - q.rootMultiplicity c

def IsArtinGaloisEqPred568 : Prop := LinearRecurrenceNs64 → PolySumStruct2

def PolySumStruct : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0), CoreArithmeticCountNs L b →
  ∀ (p : Polynomial Ω) (p' : Polynomial L) (l : L), IsPrimeExistsPred196 b p p' → p' ≠ 0 →
    ∑ᶠ (c : Ω) (_ : b (c - algebraMap L Ω l) < 1), (p.rootMultiplicity c : ℤ) = p'.rootMultiplicity l

def IsArtinGaloisEqPred1112 : Prop := ArtinGaloisStruct524 → PolySumStruct

def CoreArithmeticNs1128 : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f a (l : L), IsMatrixIffPred b V.v f → (∀ i, V.v i a = 1) →
  ∑ᶠ (x : Place Ω F) (_ : x.suppSumProdDef 0 f ∧ b (x.val f - algebraMap L Ω l) < 1), x.nat_deg_exists_lem a =
    ∑ᶠ (β : S.CoreArithmeticNs3758) (_ : V.MatrixLinearNs2330 f β ∧ V.ev β f = l), β.2.nat_deg_exists_lem (V.red β.1 a)

def IsArtinGaloisEqPred710 : Prop := LinearRecurrenceNs64 → ArtinGaloisStruct524 → IsArtinGaloisIffPred86 → IsArtinGaloisEqPred1668 → IsPolyProdExistsPred → PolySumStruct2 → PolySumStruct → CoreArithmeticNs1128

def IsSumEqPred12 : Prop := IsCoreArithmeticPropPred66 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, IsMatrixIffPred b V.v f →
  (core_arithmetic_eq_lem_300 Ω f).artinGaloisDef_748 = ∑ i, (core_arithmetic_eq_lem_300 L (V.red i f)).artinGaloisDef_748

def IsArtinGaloisEqPred1686 : Prop := LinearRecurrenceNs64 → IsArtinGaloisIffPred86 → IsArtinGaloisEqPred1668 → CoreArithmeticNs1128 → IsSumEqPred12

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
