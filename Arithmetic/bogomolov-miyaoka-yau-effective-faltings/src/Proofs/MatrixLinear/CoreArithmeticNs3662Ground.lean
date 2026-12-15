import Proofs.ArtinGalois.CoreArithmeticNs3662ArtinGalois748
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticPred44

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662

open Module
open scoped NNReal Classical

structure Ground : Prop where
  polynomial_rings_mem_of_has_deriv_deriv_lem : LinearRecurrenceNs64
  val_fld_1726 : DegStruct10
  matrix_linear_dvd_of_ideal_prime_lem : SubmoduleStruct74

namespace Local2

def MatrixLinearStruct316 : Prop := ∀ (L : Type) [Field L] (S : MatrixLinearNs2202 L),
  (∀ i, S.d i = 2 * genus L (S.K i) - 2 + S.val i) ∧ (∀ i P, S.matrixLinearDef_696 i P = if ⟨i, P⟩ ∈ S.convexMeasureDef_14 then 1 else 0) ∧
  (∀ β, S.gen β ≠ 0 ∧ β.2.nat_deg_exists_lem (S.gen β) = (S.X β.1).K β.2 + S.matrixLinearDef_696 β.1 β.2) ∧
  ∀ n E q, (∀ β ∈ S.convexMeasureDef_14, E β.1 β.2 = 0) → (q ∈ S.CoreArithmeticStepNs2 n E ↔
    (∀ i, q i ∈ (S.X i).R n (n • S.matrixLinearDef_696 i + E i)) ∧ ∀ β ∈ S.convexMeasureDef_14,
      β.2.val (q β.1 * S.gen β ^ n) = (-1) ^ n * (S.matrix_linear_eq_lem_3368 β).2.val (q (S.matrix_linear_eq_lem_3368 β).1 * S.gen (S.matrix_linear_eq_lem_3368 β) ^ n))

def IsMatrixLinearExistsPred274 : Prop := IsCoreArithmeticPropPred44 fun L _ F _ _ _ _ _ _ X b =>
  (∀ w z, ArtinGaloisNs1820 b w z → X.D z ≠ 0 ∧ ∀ f, w (X.D f / X.D z) ≤ w f) ∧
  ∀ (S : MatrixLinearNs2202 L) (V : CoreArithmeticNs3360 F S), CoreArithmeticNs1792 b V → ∀ i, ArtinGaloisNs1820 b (V.v i) (V.z i) ∧ (∀ f, ∃ c, V.v i f = b c) ∧
    ∀ f, V.v i f ≤ 1 → (∀ c, V.red i f ≠ algebraMap L (S.K i) c) → ArtinGaloisNs1820 b (V.v i) f

def IsMatrixLinearLePred144 : Prop := IsCoreArithmeticPropPred48 fun _ _ _ _ _ _ _ _ _ X _ S M =>
  ∀ i f, M.v i f ≤ 1 → M.norm_le_lem_972 X 1 (X.D f) i = (S.X i).D (M.red i f)

def MatrixLinearNs2846 : Prop := IsCoreArithmeticPropPred48 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ (s : S.ι → F) (W : Submodule Ω F), s ≠ 0 →
  Module.Finite Ω W → AbelianHeightsNs22 b (fun q => Finset.univ.sup fun i => M.v i (q * s i)) W

def IsMvpolyPolyLogHeightExistsPred : Prop := IsCoreArithmeticPropPred48 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β,
  (∀ ξ, M.CoreArithmeticNs2922 b β ξ → M.v β.1 (M.par β - algebraMap Ω F ξ) = 1 ∧
    M.red β.1 (M.par β - algebraMap Ω F ξ) = M.red β.1 (M.par β) ∧
    (β ∈ S.convexMeasureDef_14 → M.v (S.matrix_linear_eq_lem_3368 β).1 (M.par β - algebraMap Ω F ξ) = b ξ)) ∧
  (β ∈ S.convexMeasureDef_14 → ∀ x, M.Over x β → x.nat_deg_exists_lem (M.par β) = 0) ∧
  ∀ a, a ≠ 0 → ∃ m : Ω →₀ ℤ, (∀ ξ ∈ m.support, M.CoreArithmeticNs2922 b β ξ) ∧ ∀ x, M.Over x β → x.nat_deg_exists_lem a = m (x.val (M.par β)) ∧
    x.nat_deg_exists_lem (m.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = x.nat_deg_exists_lem a

def ArtinGaloisNs12 : Prop := IsCoreArithmeticPropPred48 fun _ _ _ _ _ _ _ _ _ _ b _ M => ∀ β u, (∀ x, M.Over x β → x.nat_deg_exists_lem u = 0) →
  M.v β.1 u = 1 → β.2.suppSumProdDef 1 (M.red β.1 u - 1) → M.One b β u

def PolyCoeffNatDegStruct : Prop := IsCoreArithmeticPropPred48 fun _ Ω _ _ _ _ _ _ _ _ b S M => ∀ β, ∀ a ∈ M.CoreArithmeticNs16 β,
  ∃ (n : ℕ) (e : Ω) (c c' : ℕ → Ω) (u : _), b e ≤ 1 ∧ (∀ k, b (c k) ≤ 1 ∧ b (c' k) ≤ 1) ∧ M.One b β u ∧
    a = (e • 1 + ∑ k ∈ Finset.range n, (c k • M.par β ^ (k + 1) + c' k • M.par (S.matrix_linear_eq_lem_3368 β) ^ (k + 1))) * u

def Value2 : Prop := IsCoreArithmeticPropPred48 fun L Ω _ _ _ _ _ _ _ _ b _ M => ∀ β, (∃ x, M.Over x β) ∧ ∀ a ∈ M.CoreArithmeticNs16 β,
  β.2.suppSumProdDef 0 (M.red β.1 a) ∧ ∀ x, M.Over x β → b (x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) < 1

def Lift : Prop := IsCoreArithmeticPropPred48 fun L _ _ _ _ _ _ _ _ _ _ S M => ∀ (β : S.CoreArithmeticNs3758) y, β.2.suppSumProdDef 0 y →
  ∃ a ∈ M.CoreArithmeticNs16 β, M.red β.1 a = y ∧ (β ∈ S.convexMeasureDef_14 → M.red (S.matrix_linear_eq_lem_3368 β).1 a = algebraMap L _ (β.2.val y))

def AbelianHeightsNs12 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ _ b _ M => ∀ β c, c ≠ 0 → M.CoreArithmeticNs2922 b β c →
  ∃ P : L → Place Ω F, (∀ l, l ≠ 0 → M.Over (P l) β ∧ (P l).val (M.par β) = algebraMap L Ω l * c) ∧
    ∀ a, a ≠ 0 → ∃ s ≠ 0, ∀ᶠ l in Filter.cofinite, (P l).nat_deg_exists_lem a = 0 ∧ b ((P l).val a) = s

def CoreArithmeticNs3794 : Prop := IsCoreArithmeticPropPred48 fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ β, (∀ x, M.Over x β → x.nat_deg_exists_lem (M.gen X β) = X.K x) ∧
  M.val_le_lem_110 X (-1) β.1 (M.gen X β) = 1 ∧ M.val_le_lem_110 X (-1) (S.matrix_linear_eq_lem_3368 β).1 (M.gen X β) = 1 ∧
    β.2.nat_deg_exists_lem (M.norm_le_lem_972 X (-1) (M.gen X β) β.1 / S.gen β) = 0

def IsMatrixLinearEqPred166 : Prop := LinearRecurrenceNs64 → MatrixLinearStruct316
def IsMatrixLinearEqPred604 : Prop := LinearRecurrenceNs64 → MatrixLinearStruct316 → CoreArithmeticStruct422
def IsMatrixLinearEqPred626 : Prop := IsSumMemPred
def IsMatrixLinearEqPred1484 : Prop := Ground → IsMatrixLinearExistsPred274
def IsMatrixLinearEqPred1600 : Prop := Ground → IsMatrixLinearExistsPred274 → IsMatrixLinearLePred144 ∧ CoreArithmeticStruct4
def IsMatrixLinearEqPred1602 : Prop := Ground → IsMatrixLinearExistsPred274 → MatrixLinearNs2846
def IsMatrixLinearEqPred1240 : Prop := Ground → SchemesCurvesNs6
def PolynomialRingsNs836 : Prop := Ground → SchemesCurvesNs6 → IsMvpolyPolyLogHeightExistsPred
def WittSubspaceNs530 : Prop := Ground → IsMatrixLinearExistsPred274 → SchemesCurvesNs6 → IsMvpolyPolyLogHeightExistsPred → ArtinGaloisNs12
def IsMatrixLinearEqPred1060 : Prop := Ground → IsMatrixLinearExistsPred274 → SchemesCurvesNs6 → IsMvpolyPolyLogHeightExistsPred → ArtinGaloisNs12 → IsSumExistsPred46
def IsMatrixLinearEqPred1456 : Prop := Ground → IsSumMemPred → IsMatrixLinearExistsPred274 → SchemesCurvesNs6 → IsSumExistsPred46 → PolyCoeffNatDegStruct
def IsMatrixLinearEqPred816 : Prop := Ground → SchemesCurvesNs6 → PolyCoeffNatDegStruct → Value2
def ArtinGaloisNs1700 : Prop := Ground → SchemesCurvesNs6 → IsMvpolyPolyLogHeightExistsPred → IsSumExistsPred46 → Lift
def IsWittSubspaceEqPred1406 : Prop := Ground → SchemesCurvesNs6 → PolyCoeffNatDegStruct → Value2 → MatrixLinearNs30
def IsMatrixLinearEqPred1746 : Prop := Ground → SchemesCurvesNs6 → IsMvpolyPolyLogHeightExistsPred → IsSumExistsPred46 → MatrixLinearNs1024
def IsWittSubspaceEqPred564 : Prop := Ground → SchemesCurvesNs6 → IsSumExistsPred46 → AbelianHeightsNs12
def IsMatrixLinearEqPred1018 : Prop := Ground → SchemesCurvesNs6 → IsSumExistsPred46 → Value2 → AbelianHeightsNs12 → IsPrimeSpectrumIdealNormIdealExistsPred32
def IsMatrixLinearEqPred198 : Prop := Ground → SchemesCurvesNs6 → IsMvpolyPolyLogHeightExistsPred → IsSumExistsPred46 → IsCoreArithmeticLePred82
def IsMatrixLinearEqPred1922 : Prop := Ground → CoreArithmeticStruct422 → SchemesCurvesNs6 → IsMvpolyPolyLogHeightExistsPred → IsMatrixLinearLePred144 → CoreArithmeticStruct4 → CoreArithmeticNs3794 ∧ IsCoreArithmeticMemPred18
def IsMatrixLinearEqPred700 : Prop := Ground → CoreArithmeticStruct422 → IsMatrixLinearExistsPred274 → CoreArithmeticNs3794 → IsCoreArithmeticMemPred18 → ConvexMeasureNs62
def IsMatrixLinearEqPred606 : Prop := Ground → CoreArithmeticStruct422 → IsMatrixLinearExistsPred274 → MatrixLinearNs2846 → Value2 → Lift → ConvexMeasureNs62 → IsCoreArithmeticEqPred14
def IsMatrixLinearEqPred368 : Prop := LinearRecurrenceNs64 → CombinatoricsGraphNs704

end Local2

structure CoreArithmeticNs2030 : Prop where
  skel : CoreArithmeticStruct422
  gaussSum : IsSumMemPred
  vertex : CoreArithmeticStruct4
  coord : SchemesCurvesNs6
  factor : IsSumExistsPred46
  split : MatrixLinearNs30
  inside : MatrixLinearNs1024
  middle : IsPrimeSpectrumIdealNormIdealExistsPred32
  val_fld_226 : IsCoreArithmeticLePred82
  degree : ConvexMeasureNs62
  fill : IsCoreArithmeticEqPred14
  move : CombinatoricsGraphNs704
  val_fld_974 : IsCoreArithmeticMemPred18
  val_fld_4610 : Local2.IsMatrixLinearExistsPred274
  val_fld_5176 : Local2.IsMatrixLinearLePred144
  clear : Local2.IsMvpolyPolyLogHeightExistsPred
  unit : Local2.ArtinGaloisNs12
  complex_analytic_eq_lem_98 : Local2.CoreArithmeticNs3794

end Arithmetic2.CoreArithmeticNs3662
