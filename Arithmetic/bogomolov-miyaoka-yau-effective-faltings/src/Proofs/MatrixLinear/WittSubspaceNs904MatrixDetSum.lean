import Proofs.MatrixLinear.WittSubspaceNs904DerivDvd

noncomputable section

namespace Arithmetic2.ArtinGaloisNs214.WittSubspaceNs904

open CoreArithmeticNs3662 MatrixLinearNs86 Height ArtinGaloisNs2148 IntermediateField Module
open scoped Classical

set_option linter.unusedVariables false

def MatrixDetSumStruct10 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (D : Derivation k F F) (r : ℕ) (e : Fin r → F),
  (∀ f g : F, deriv_dvd_lem (f • D) (fun l => g * e l) = f ^ r.choose 2 * g ^ r * deriv_dvd_lem D e) ∧
  (∀ a : Matrix (Fin r) (Fin r) k, deriv_dvd_lem D (fun l => ∑ m, a l m • e m) = a.det • deriv_dvd_lem D e) ∧
  ∀ (k' F' : Type) [Field k'] [Field F'] [Algebra k' F'] (D' : Derivation k' F' F') (j : F →+* F'),
    (∀ f, D' (j f) = j (D f)) → deriv_dvd_lem D' (j ∘ e) = j (deriv_dvd_lem D e)

def SubmoduleStruct66 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (D : Derivation k F F) (W : Submodule k F)
  (r r' : ℕ) (e : Fin r → F) (e' : Fin r' → F), IsSubmodulePropPred k e W → IsSubmodulePropPred k e' W →
    r = r' ∧ ∃ c : k, c ≠ 0 ∧ deriv_dvd_lem D e' = c • deriv_dvd_lem D e

def IsInjSumNeZeroPred : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X => ∀ (y : Place k F) (z : F), y.nat_deg_exists_lem z = 1 →
  ∀ (r : ℕ) (e : Fin r → F), (∀ l, e l ≠ 0) → (Function.Injective fun l => y.nat_deg_exists_lem (e l)) →
    deriv_dvd_lem ((z / X.D z) • X.D) e ≠ 0 ∧ y.nat_deg_exists_lem (deriv_dvd_lem ((z / X.D z) • X.D) e) = ∑ l, y.nat_deg_exists_lem (e l)

def IsMatrixLinearNeZeroPred18 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X => 2 ≤ genus k F → ∀ n : ℕ, 2 ≤ n → ∀ (r : ℕ) (e : Fin r → F),
  IsSubmodulePropPred k e (X.R n 0) → r = (2 * n - 1) * (genus k F - 1) ∧ deriv_dvd_lem X.D e ≠ 0 ∧ deriv_dvd_lem X.D e ∈ X.R (wt n r) 0 ∧
    ∀ y : Place k F, y.nat_deg_exists_lem (deriv_dvd_lem X.D e) + wt n r * X.K y ≤ r * genus k F

def IsClosedSchemeExistsPred : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X => 2 ≤ genus k F → ∀ m : ℕ, ∃ n : ℕ, 2 ≤ n ∧
  (mvpolyPolyDef_276 X n).Finite ∧ m ≤ (mvpolyPolyDef_276 X n).ncard

def IsMatrixLinearExistsPred366 : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] [Field k'] [Field F']
  [Algebra k' F'] [MatrixLinearNs232 k' F'] (X : Frame k F) (X' : Frame k' F') (i : k →+* k') (j : F →+* F'),
  MatrixLinearNs2546 i j → ∃ π u, CoreArithmeticNs2200 X X' i j π u

def IsMatrixLinearLePred140 : Prop := IsWittSubspacePropPred34 fun k F _ _ _ _ _ _ _ _ X X' _ π => 2 ≤ genus k F → ∀ n : ℕ, 2 ≤ n →
  mvpolyPolyDef_276 X' n = π '' mvpolyPolyDef_276 X n

def IsMatrixLinearEqPred2034 : Prop := IsWittSubspacePropPred34 fun _ _ _ _ _ _ _ _ _ _ X X' i π => ∀ S, tensorLiouvilleDef_8 X' (π '' S) = i '' tensorLiouvilleDef_8 X S

def IsMatrixLinearEqPred1958 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X => ∀ S : Set (Place k F), S.Finite → (tensorLiouvilleDef_8 X S).Finite

def IsMatrixLinearLePred96 : Prop := IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ t C => ∀ n : ℕ, 2 ≤ n → ∀ (r : ℕ) (e : Fin r → F),
  (∀ l, e l ∈ C.X.R n 0) → ∀ b, C.ν (wt n r) b (deriv_dvd_lem C.X.D e) ≤ convex_measure_eq_lem_7024 Ω (C.ν n b) e

def IsMatrixLinearNeZeroPred48 : Prop := IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ t C => ∀ c ≥ (2 : ℤ), ∀ s ∈ C.X.R c 0, s ≠ 0 →
  ∀ y h, IsMatrixLinearExistsPred68 C y h → PolynomialRingsNs2168 C.X c y s → (2 * genus Ω F - 2) * submoduleDef_186 (C.ν c) s + h ≤ c * C.matrixLinearDef_800

def IsMatrixLinearLePred24 : Prop := IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ t C => ∀ n : ℕ, 2 ≤ n → ∀ y ∈ mvpolyPolyDef_276 C.X n,
  ∀ h, IsMatrixLinearExistsPred68 C y h → h ≤ wt n ((2 * n - 1) * (genus Ω F - 1)) * C.matrixLinearDef_800

def IsCardLePred34 : Prop := IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ t C => ∀ (η : ℝ) (T : Finset (Place Ω F)),
  (∀ y ∈ T, ∀ h, IsMatrixLinearExistsPred68 C y h → h ≤ η) → -(3 * T.card * η) ≤ matrix_linear_le_lem_12 C 3 (matrix_linear_nonempty_lem_12 T)

def IsNcardLePred2 : Prop := IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ t C => ∀ (η : ℝ) (S : Set (Place Ω F)), S.Finite →
  (∀ y ∈ S, ∀ h, IsMatrixLinearExistsPred68 C y h → h ≤ η) → ∀ c ∈ tensorLiouvilleDef_8 C.X S, ht L t id {c} ≤ 6 * (S.ncard + 1) * η

def SumStruct180 : Prop := ∀ (L Ω K : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (i : K → Ω) (A : Finset K), ht L t i A ≤ ∑ a ∈ A, ht L t id {i a}

def IsSubmoduleNcardLtPred : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X => ∀ S : Set (Place k F), 6 * genus k F < S.ncard →
  Submodule.span k (core_arithmetic_eq_lem_5498 X S) = X.R 3 0

def CoreArithmeticNs3794 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X => 2 ≤ genus k F → ∀ S : Set (Place k F),
  200 * genus k F ^ 2 ≤ S.ncard → ∃ (U : Finset F) (E : SchemesCurvesNs8 k F) (Y : Finset (Place k F)),
    adjoin k (U : Set F) = ⊤ ∧ 0 ≤ E ∧ E.deg_ne_lem ≤ (6 * genus k F : ℕ) ∧ 4 * (6 * genus k F) ^ 2 < Y.card ∧
      (∀ y ∈ Y, E y = 0) ∧ ∀ u ∈ U, u ∈ matrixDef_200 k E ∧ ∀ y ∈ Y, y.val u ∈ tensorLiouvilleDef_8 X S

def SumStruct76 : Prop := ∀ (k₀ k F : Type) [Field k₀] [Field k] [Field F] [Algebra k₀ k] [Algebra k F] [Algebra k₀ F]
  [IsScalarTower k₀ k F] [MatrixLinearNs232 k F] (E : SchemesCurvesNs8 k F) (e : ℕ) (Y : Finset (Place k F)) (u v : F), 0 < e → 0 ≤ E →
  E.deg_ne_lem ≤ e → 4 * e ^ 2 < Y.card → u ∈ matrixDef_200 k E → v ∈ matrixDef_200 k E →
  (∀ y ∈ Y, E y = 0 ∧ y.val u ∈ Set.range (algebraMap k₀ k) ∧ y.val v ∈ Set.range (algebraMap k₀ k)) →
    ¬LinearIndependent k₀ fun p : ℕ × ℕ => u ^ p.1 * v ^ p.2

def Sub : Prop := ∀ (k₀ k F : Type) [Field k₀] [Field k] [Field F] [Algebra k₀ k] [Algebra k F] [Algebra k₀ F]
  [IsScalarTower k₀ k F] [MatrixLinearNs232 k F] [IsAlgClosed k₀] (U : Finset F), adjoin k (U : Set F) = ⊤ →
  (∀ u ∈ U, ∀ v ∈ U, ¬LinearIndependent k₀ fun p : ℕ × ℕ => u ^ p.1 * v ^ p.2) → ArtinGaloisNs2940 k₀ k F

def IsMvpolyPolySumExistsPred2 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (d : Derivation ℤ k k),
  ∃ k₀ : Subfield k, IsAlgClosed k₀ ∧ (∀ a, d a = 0 → a ∈ k₀) ∧ (ArtinGaloisNs2940 k₀ k F → ArtinGaloisNs2148.Flat F d)

def ArtinGaloisNs22 : Prop := ∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] (χ : Set Ω), χ.Finite →
  (∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra k Ω'] [Algebra Ω' F'] [IsAlgClosed Ω'] (i e : Ω →ₐ[k] Ω')
    (j j' : F →+* F'), MatrixLinearNs2546 i.toRingHom j → MatrixLinearNs2546 e.toRingHom j' → i '' χ = e '' χ) →
  ∀ c ∈ χ, IsAlgebraic (artinGaloisDef_1342 k Ω F) c

def ArtinGaloisNs80 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X => 2 ≤ genus k F → ∃ n : ℕ, 2 ≤ n ∧ (mvpolyPolyDef_276 X n).Finite ∧
  (tensorLiouvilleDef_8 X (mvpolyPolyDef_276 X n)).Finite ∧ ∀ (k₀ : Type) [Field k₀] [Algebra k₀ k] [IsAlgClosed k₀],
    tensorLiouvilleDef_8 X (mvpolyPolyDef_276 X n) ⊆ Set.range (algebraMap k₀ k) → ArtinGaloisNs2940 k₀ k F

def IsMatrixLinearEqPred1014 : Prop := MatrixDetSumStruct10
def IsMatrixLinearEqPred936 : Prop := MatrixDetSumStruct10 → SubmoduleStruct66
def IsMatrixLinearEqPred1622 : Prop := IsConvexMeasureNePred2 → IsInjSumNeZeroPred
def IsMatrixLinearEqPred1268 : Prop := IsConvexMeasureNePred2 → MatrixDetSumStruct10 → SubmoduleStruct66 → IsInjSumNeZeroPred → IsMatrixLinearNeZeroPred18
def IsMatrixLinearEqPred724 : Prop := IsConvexMeasureNePred2 → SubmoduleStruct66 → IsMatrixLinearNeZeroPred18 → IsClosedSchemeExistsPred
def IsMatrixLinearEqPred1320 : Prop := IsConvexMeasureNePred2 → IsMatrixLinearExistsPred366
def IsMatrixLinearEqPred1562 : Prop := IsConvexMeasureNePred2 → MatrixDetSumStruct10 → SubmoduleStruct66 → IsMatrixLinearNeZeroPred18 → IsMatrixLinearLePred140
def IsMatrixLinearEqPred1158 : Prop := IsConvexMeasureNePred2 → IsMatrixLinearEqPred2034
def IsMatrixLinearEqPred1646 : Prop := IsConvexMeasureNePred2 → IsMatrixLinearEqPred1958
def IsMatrixLinearEqPred470 : Prop := IsConvexMeasureNePred2 → MatrixDetSumStruct10 → IsMatrixLinearLePred96
def IsMatrixLinearEqPred1494 : Prop := IsConvexMeasureNePred2 → IsMatrixLinearNeZeroPred48
def IsMatrixLinearEqPred1346 : Prop := IsConvexMeasureNePred2 → IsMatrixLinearNeZeroPred18 → IsMatrixLinearLePred96 → IsMatrixLinearNeZeroPred48 → IsMatrixLinearLePred24
def IsMatrixLinearEqPred264 : Prop := IsConvexMeasureNePred2 → IsCardLePred34
def IsMatrixLinearEqPred1212 : Prop := IsConvexMeasureNePred2 → IsCardLePred34 → IsNcardLePred2
def IsMatrixLinearEqPred176 : Prop := IsConvexMeasureNePred2 → SumStruct180
def IsMatrixLinearEqPred1978 : Prop := IsConvexMeasureNePred2 → IsSubmoduleNcardLtPred
def IsMatrixLinearEqPred1922 : Prop := IsConvexMeasureNePred2 → IsSubmoduleNcardLtPred → CoreArithmeticNs3794
def IsArtinGaloisEqPred814 : Prop := IsConvexMeasureNePred2 → SumStruct76
def CoreArithmeticNs3982 : Prop := Sub
def ArtinGaloisNs1072 : Prop := IsConvexMeasureNePred2 → IsMvpolyPolySumExistsPred2
def IsMatrixLinearEqPred1324 : Prop := ArtinGaloisNs22
def IsArtinGaloisEqPred904 : Prop := IsClosedSchemeExistsPred → IsMatrixLinearEqPred1958 → CoreArithmeticNs3794 → SumStruct76 → Sub → ArtinGaloisNs80
def IsCoreArithmeticEqPred3038 : Prop := IsConvexMeasureNePred2 → ArtinGaloisNs80 → IsMvpolyPolySumExistsPred2 → IsMatrixLinearExistsPred366 → IsMatrixLinearLePred140 → IsMatrixLinearEqPred2034 → IsMatrixLinearLePred24 → IsNcardLePred2 →
  SumStruct180 → ContainsSpecialLinear
def AbelianHeightsNs386 : Prop := IsConvexMeasureNePred2 → ArtinGaloisNs80 → ArtinGaloisNs22 → IsMatrixLinearExistsPred366 → IsMatrixLinearLePred140 → IsMatrixLinearEqPred2034 → PolynomialRingsNs70

end Arithmetic2.ArtinGaloisNs214.WittSubspaceNs904
