import Proofs.ArtinGalois.PureShimuraBoundsArtinGalois144
import Proofs.CoreArithmetic.MatrixLinearNs2236CoreArithmetic1788
import Proofs.PolynomialRings.PolynomialRingsNs768CoreArithmeticNs3798
import Proofs.ArtinGalois.PolynomialRingsNs1402PolynomialRingsNs402
import Proofs.MatrixLinear.MatrixLinearNs1232ComplexAnalytic42

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1876
open PureShimura PureShimura.PolynomialRingsNs280 Matrix ArtinGaloisNs2270
open MatrixLinearNs2236 (IsCardExistsPred38 IsAbsExistsPred154 coreArithmeticDef_964 coreArithmeticDef_1406)
open PureShimura.Top (SchemesCurvesNs922)
open PureShimura.W (IsPolynomialRingsNeZeroPred)
open Module (finrank)
section
variable (S : WittSubspaceNs1120) (D D' : PolynomialRingsNs280) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (z : IsPolynomialRingsEqPred490 D'.n ℝ)
def IsArtinGaloisExistsPred342 (P P' : matrixLinearDef_768 D.n) (c : ℝ) := IsMvpolyPolyCardExistsPred10 fun h : MatrixLinearNs806.PolynomialRingsNs1402 ∧ 0 < c => h.1 D P P' c h.2
def coreArithmeticDef_1890 := IsMvpolyPolyCardExistsPred10 fun h : MatrixLinearNs806.MatrixLinearNs2380 => h D
def coreArithmeticDef_358 := IsMvpolyPolyCardExistsPred10 fun h : Top.IsArtinGaloisExistsPred522 ∧ SchemesCurvesNs922 D D' α z => h.1 D D' α z h.2
def coreArithmeticDef_2364 := IsMvpolyPolyCardExistsPred10 fun h : E.IsFinrankExistsPred122 S ∧ D.Hom D' α => h.1 D D' α h.2
def coreArithmeticDef_1496 (O : Set (IsPolynomialRingsEqPred490 D.n ℝ)) := IsMvpolyPolyCardExistsPred10 fun h : Top.IsFinrankExistsPred86 S D O => h
variable {D D'}
def coreArithmeticDef_1560 (C : D.LinearRecurrenceNs6) (C' : D'.LinearRecurrenceNs6) := IsMvpolyPolyCardExistsPred10 fun h : Top.IsFinrankExistsPred132 ∧ SchemesCurvesNs922 D D' α z => h.1 D D' C C' α z h.2
end

def IsCoreArithmeticExistsPred210 : Prop := ∀ D R, ContainsSpecialLinear R → ArtinGaloisNs2270.MatrixLinearNs466 D R → ∃ c ≤ A 30 R, coreArithmeticDef_2344 D c
def IsCoreArithmeticLePred84 : Prop := ∀ (D : PolynomialRingsNs280) R z, ContainsSpecialLinear R → D.n ≤ R → IsArtinGaloisEqPred1018 ℝ R z → D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 z) = ⊥ → MatrixLinearNs806.MatrixLinearNs1724 (D.submoduleDef_14 z) (A 9 R)
def IsCoreArithmeticExistsPred32 : Prop := ∀ D D' R, ArtinGaloisNs818 D R → ArtinGaloisNs818 D' R → ArtinGaloisNs818 (MatrixLinearNs1232.coeffDef_22 D D') (A 1 R)
def MeasurableSubmoduleStruct4 : Prop := ∀ (D : PolynomialRingsNs280) b B Γ, IsAbsExistsPred132 D 3 b → CoreArithmeticNs3740.ConvexMeasureCellNs8 D Γ B → ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ t ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, MatrixLinearNs1282 ((D.n * b + 1) ^ B) t ∧ γ * t⁻¹ ∈ Γ
def IsLinearRecurrenceEqPred16 : Prop := ∀ F, PolynomialRingsNs712 F → PureShimuraBounds.IsArtinGaloisExistsPred504 F → coreArithmeticDef_964 (IsCombinatoricsGraphLePred60 F)
def IsCoreArithmeticEqPred2108 : Prop := ∀ F, PolynomialRingsNs712 F → PolynomialRingsNs736.IsCardExistsPred114 F → coreArithmeticDef_1406 (IsCombinatoricsGraphLePred60 F)
def IsCoreArithmeticEqPred790 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) R, ContainsSpecialLinear R → ArtinGaloisNs2270.MatrixLinearNs466 D R → IsCardExistsPred38 D R → IsAbsExistsPred154 D R → MatrixLinearNs514 C (A 99 R)
def IsAbelianHeightsLePred10 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) b, ContainsSpecialLinear b → D.n ≤ b → PolynomialRingsNs410 b (C.ζ 3) → PolynomialRingsNs2324 C b → PolynomialRingsNs1464 C b → MatrixLinearNs514 C b → IsArtinGaloisExistsPred138 C (A 9 b)
def IsCoreArithmeticExistsPred76 : Prop := ∀ D D' α z R, ArtinGaloisNs818 D R → ArtinGaloisNs818 D' R → MatrixLinearNs1734 R α → IsArtinGaloisEqPred1018 ℝ R z → SchemesCurvesNs922 D D' α z → IsCardExistsPred38 (MatrixLinearNs1232.coeffDef_22 D D') R →
  ∃ c ≤ A 99 R, coreArithmeticDef_358 D D' α z c

def FinrankCardAbsStruct : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] R (G : (κ → ℂ) × (κ' → ℂ) → Prop) p q k η, ContainsSpecialLinear R → Fintype.card κ ≤ R →
  Fintype.card κ' ≤ R → IsArtinGaloisEqPred1512 R G → G (p, q) → {q' | G (p, q')}.Countable → CoreArithmeticNs1650 k η p →
    ∃ k', k ≤ k' ∧ finrank ℚ k' ≤ A 3 R * finrank ℚ k ∧ CoreArithmeticNs1650 k' (A 3 R * (η + 1)) q
def FinrankMatrixCardStruct : Prop := ∀ (D D' : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (C' : D'.LinearRecurrenceNs6) α z R, ContainsSpecialLinear R → C.r 3 ≤ R → C'.r 3 ≤ R → PolynomialRingsNs410 R (C'.ζ 3) →
  (∀ y ∈ D.X, submoduleMatrixMatrixDef_2 α *ᵥ y + z ∈ D'.X) → IsArtinGaloisEqPred1512 R (IsPolynomialRingsExistsPred280 D.X (C.θ 3) fun y => C'.θ 3 (submoduleMatrixMatrixDef_2 α *ᵥ y + z)) → coreArithmeticDef_1560 α z C C' (A 20 R)
def IsCoreArithmeticLePred410 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) R, ContainsSpecialLinear R → C.r 3 ≤ R → IsArtinGaloisEqPred1512 R (IsPolynomialRingsExistsPred280 D.X (C.θ 3) (C.θ 3)) → PolynomialRingsNs768.IsMvpolyPolyIffPred28 C (A 20 R)
variable (F : ℕ → ℕ) (S : WittSubspaceNs1120)
def MatrixLinearNs206 : Prop := ∀ D D' α R, ArtinGaloisNs818 D R → ArtinGaloisNs818 D' R → MatrixLinearNs1734 R α → D.Hom D' α → ∃ c ≤ F R, coreArithmeticDef_2364 S D D' α c
def CoreArithmeticNs2082 : Prop := ∀ D R, ArtinGaloisNs818 D R → PolynomialRingsNs768.IsMvpolyPolyIffPred28 (S.C D) (F R)
def IsArtinGaloisEqPred986 : Prop := ∀ D U₀ R, MatrixLinearNs1292.ArtinGaloisNs1640 R D U₀ → ∃ c ≤ F R, coreArithmeticDef_1496 S D (matrixLinearDef_666 U₀) c
def IsCoreArithmeticEqPred310 : Prop := FinrankMatrixCardStruct → ∀ F S, PolynomialRingsNs712 F → ExplicitInequalities F S → MatrixLinearNs206 (IsCombinatoricsGraphLePred60 F) S
def IsCoreArithmeticEqPred1182 : Prop := IsCoreArithmeticLePred410 → ∀ F S, PolynomialRingsNs712 F → ExplicitInequalities F S → CoreArithmeticNs2082 (IsCombinatoricsGraphLePred60 F) S
def IsArtinGaloisEqPred1950 : Prop := IsCoreArithmeticExistsPred32 → IsCoreArithmeticExistsPred76 → FinrankMatrixCardStruct → ∀ F S, PolynomialRingsNs712 F → ExplicitInequalities F S → MatrixLinearNs1292.IsArtinGaloisExistsPred26 F → coreArithmeticDef_964 F → IsArtinGaloisEqPred986 F S → IsPolynomialRingsEqPred (IsCombinatoricsGraphLePred60 F) S
def IsMatrixLinearEqPred524 : Prop := IsCoreArithmeticEqPred790 → ∀ F S, PolynomialRingsNs712 F → coreArithmeticDef_964 F → coreArithmeticDef_1406 F → IsPolynomialRingsEqPred1576 (IsCombinatoricsGraphLePred60 F) S
theorem artin_galois_eq_lem_3910 {F S} (n : ∀ D, ArtinGaloisNs452 (S.C D)) (a : IsPolynomialRingsEqPred F S) (b : ComplexAnalyticNs108 F S) (c : IsPolynomialRingsEqPred1576 F S) : IsPolynomialRingsExistsPred442 F := fun D C _ R s h _ => by
  obtain rfl : C = S.C D := h.choose_spec.trans (n D).choose_spec.symm
  exact ⟨a D R s, b D R s, c D R s⟩

def IsCoreArithmeticExistsPred82 : Prop := ∀ D R, ArtinGaloisNs818 D R → IsPolynomialRingsNeZeroPred D → ∃ c ≤ F R, IsMvpolyPolyCardExistsPred10 (fun h : CoreArithmeticNs3740.IsCardExistsPred108 ∧ IsPolynomialRingsNeZeroPred D => h.1 D h.2 D.n) c
def IsCoreArithmeticExistsPred404 : Prop := ∀ n R, ContainsSpecialLinear R → n ≤ R → ∃ c ≤ F R, IsMvpolyPolyCardExistsPred10 (fun h : CoreArithmeticNs3740.IsMatrixLinearEqZeroPred4 => h n) c
def IsCoreArithmeticEqPred314 : Prop := ∀ F, PolynomialRingsNs712 F → PureShimuraBounds.IsArtinGaloisExistsPred504 F → MatrixLinearNs1292.CoreArithmeticNs3092 F → PolynomialRingsNs1402.CoreArithmeticNs1074 (IsCombinatoricsGraphLePred60 F)
def IsCoreArithmeticEqPred704 : Prop := MeasurableSubmoduleStruct4 → ∀ F, PolynomialRingsNs712 F → PureShimuraBounds.IsArtinGaloisExistsPred504 F → PolynomialRingsNs1402.CoreArithmeticNs1074 F → IsCoreArithmeticExistsPred82 F → IsCoreArithmeticExistsPred404 F → PolynomialRingsNs1402.IsArtinGaloisEqPred2226 (IsCombinatoricsGraphLePred60 F)
end PureShimuraBounds.MatrixLinearNs1876
