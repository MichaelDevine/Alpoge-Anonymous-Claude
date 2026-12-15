import Proofs.MatrixLinear.CoreArithmeticNs3662Ground

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662

open Module
open scoped NNReal Classical

def MatrixLinearNs2202.CoreArithmeticNs3992 {L : Type} [Field L] (S : MatrixLinearNs2202 L) (ε : L) (E : ∀ i, SchemesCurvesNs8 L (S.K i)) (γ : ∀ β : S.CoreArithmeticNs3758, S.K β.1) :
    Set (∀ i, S.K i) := {q | (∀ i, q i ∈ matrixDef_200 L (E i)) ∧ ∀ β ∈ S.convexMeasureDef_14,
      β.2.val (q β.1 * γ β) = ε * (S.matrix_linear_eq_lem_3368 β).2.val (q (S.matrix_linear_eq_lem_3368 β).1 * γ (S.matrix_linear_eq_lem_3368 β))}

def MatrixLinearNs2202.CoreArithmeticNs1634 {L : Type} [Field L] (S : MatrixLinearNs2202 L) (T : Set S.ι) : Prop := ∀ β ∈ S.convexMeasureDef_14, β.1 ∈ T → (S.matrix_linear_eq_lem_3368 β).1 ∉ T

def ComplexAnalyticNs64.IsPolynomialRingsExistsPred102 {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S)
    (s : S.ι → Ω) (G : S.CoreArithmeticNs3758 → F) (β : S.CoreArithmeticNs3758) : S.K β.1 := M.red β.1 ((s β.1)⁻¹ • G β)

namespace MatrixLinearNs2608

def WittSubspaceNs40 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (E : SchemesCurvesNs8 k F)
  (Z : Finset (Place k F)) (γ : Place k F → F) (c : Place k F → k), (∀ P ∈ Z, γ P ≠ 0 ∧ P.nat_deg_exists_lem (γ P) = E P) →
    2 * (genus k F : ℤ) - 2 + Z.card < E.deg_ne_lem → ∃ q ∈ matrixDef_200 k E, ∀ P ∈ Z, P.val (q * γ P) = c P

def FinrankSubmoduleSumStruct2 : Prop := ∀ (L : Type) [Field L] (S : MatrixLinearNs2202 L) (ε : L) (E : ∀ i, SchemesCurvesNs8 L (S.K i))
  (γ : ∀ β : S.CoreArithmeticNs3758, S.K β.1) (T : Set S.ι), ε * ε = 1 → (∀ β ∈ S.convexMeasureDef_14, γ β ≠ 0 ∧ β.2.nat_deg_exists_lem (γ β) = E β.1 β.2) →
    S.CoreArithmeticNs1634 T → (∀ i ∈ T, 2 * (genus L (S.K i) : ℤ) - 2 < (E i).deg_ne_lem) → (∀ i ∉ T, S.d i < (E i).deg_ne_lem) →
      2 * (finrank L (Submodule.span L (S.CoreArithmeticNs3992 ε E γ)) : ℤ) = ∑ i, (2 * (E i).deg_ne_lem - S.d i)

def ArtinGaloisNs86 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ _ _ S M => ∀ (s : S.ι → F) (W : Submodule Ω F)
  (U : Submodule L (∀ i, S.K i)), s ≠ 0 → Module.Finite Ω W → Module.Finite L U →
  (∀ q ∈ W, (∀ i, M.v i (q * s i) ≤ 1) → (fun i => M.red i (q * s i)) ∈ U) → finrank Ω W ≤ finrank L U ∧
    (finrank L U ≤ finrank Ω W → ∀ y ∈ U, ∃ q ∈ W, ∀ i, M.v i (q * s i) ≤ 1 ∧ M.red i (q * s i) = y i)

def MatrixLinearNs1826 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (s : S.ι → Ω) (G : S.CoreArithmeticNs3758 → F)
  (E : ∀ i, SchemesCurvesNs8 L (S.K i)), (∀ i, s i ≠ 0) →
  (∀ β ∈ S.convexMeasureDef_14, G (S.matrix_linear_eq_lem_3368 β) = G β ∧ M.v β.1 (G β) = b (s β.1) ∧ β.2.nat_deg_exists_lem (M.IsPolynomialRingsExistsPred102 s G β) = E β.1 β.2) →
    ∃ D : SchemesCurvesNs8 Ω F, D.deg_ne_lem = ∑ i, (E i).deg_ne_lem ∧ (∀ β ∈ S.convexMeasureDef_14, ∀ x, M.Over x β → D x = x.nat_deg_exists_lem (G β)) ∧
      (∀ x, M.sp x ∉ S.convexMeasureDef_14 → E (M.sp x).1 (M.sp x).2 = 0 → D x = 0) ∧
      ∀ a ∈ matrixDef_200 Ω D, (∀ i, M.v i (s i • a) ≤ 1) → (fun i => M.red i (s i • a)) ∈ S.CoreArithmeticNs3992 1 E (M.IsPolynomialRingsExistsPred102 s G)

def ConvexMeasureNs : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (s : S.ι → Ω) (G : S.CoreArithmeticNs3758 → F) (T : Set S.ι)
  (Z : Finset S.CoreArithmeticNs3758) (y : ∀ i, S.K i), (∀ i, s i ≠ 0) → (∀ β ∈ S.convexMeasureDef_14, G (S.matrix_linear_eq_lem_3368 β) = G β ∧ M.v β.1 (G β) = b (s β.1)) →
  S.CoreArithmeticNs1634 T → (∀ i ∈ T, 2 * (genus L (S.K i) : ℤ) - 2 < ∑ β ∈ S.convexMeasureDef_14 with β.1 = i, β.2.nat_deg_exists_lem (M.IsPolynomialRingsExistsPred102 s G β)) →
  (∀ β ∈ S.convexMeasureDef_14, β.2.suppSumProdDef 0 (y β.1 * M.IsPolynomialRingsExistsPred102 s G β) ∧
    β.2.val (y β.1 * M.IsPolynomialRingsExistsPred102 s G β) = (S.matrix_linear_eq_lem_3368 β).2.val (y (S.matrix_linear_eq_lem_3368 β).1 * M.IsPolynomialRingsExistsPred102 s G (S.matrix_linear_eq_lem_3368 β))) →
  (∀ β ∉ S.convexMeasureDef_14, β.1 ∈ T ∨ β ∈ Z → β.2.suppSumProdDef 0 (y β.1)) →
    ∃ a : F, (∀ i, M.v i (s i • a) ≤ 1 ∧ M.red i (s i • a) = y i) ∧
      (∀ β ∈ S.convexMeasureDef_14, ∀ x, M.Over x β → x.suppSumProdDef 0 (a * G β)) ∧
      ∀ β ∉ S.convexMeasureDef_14, β.1 ∈ T ∨ β ∈ Z → ∀ x, M.Over x β → x.suppSumProdDef 0 a

def IsMatrixLinearLePred92 : Prop := IsCoreArithmeticPropPred48 fun _ _ _ _ _ _ _ _ _ X b _ M => ∀ n ≥ (0 : ℤ), ∀ q ∈ X.R n 0,
  (∀ w z, ArtinGaloisNs1820 b w z → w (q / X.D z ^ n) ≤ IsAbsExistsPred188 X n b q) ∧ IsAbsExistsPred188 X n b q = Finset.univ.sup fun i => M.val_le_lem_110 X n i q

def IsMatrixLinearNeZeroPred58 : Prop := IsCoreArithmeticPropPred48 fun _ Ω F _ _ _ _ _ _ X _ S M => ∀ (n : ℤ) (E : SchemesCurvesNs8 Ω F),
  (∀ x, E x ≠ 0 → M.sp x ∉ S.convexMeasureDef_14) → ∀ q ∈ X.R n E, (∀ i, M.val_le_lem_110 X n i q ≤ 1) → M.norm_le_lem_972 X n q ∈ S.CoreArithmeticStepNs2 n (M.push E)

def IsMatrixLinearExistsPred580 : Prop := IsCoreArithmeticPropPred48 fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ β (n : ℤ) q,
  M.v β.1 (q * M.gen X β ^ n) = M.val_le_lem_110 X n β.1 q ∧ M.v (S.matrix_linear_eq_lem_3368 β).1 (q * M.gen X β ^ n) = M.val_le_lem_110 X n (S.matrix_linear_eq_lem_3368 β).1 q ∧
  (q ≠ 0 → ∀ x, M.Over x β → x.nat_deg_exists_lem (q * M.gen X β ^ n) = x.nat_deg_exists_lem q + n * X.K x) ∧
  ∃ u, u ≠ 0 ∧ β.2.nat_deg_exists_lem u = 0 ∧ (β ∈ S.convexMeasureDef_14 → β.2.val u = 1) ∧
    (M.val_le_lem_110 X n β.1 q ≤ 1 → M.red β.1 (q * M.gen X β ^ n) = M.norm_le_lem_972 X n q β.1 * S.gen β ^ n * u)

def MatrixLinearStruct186 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [MatrixLinearNs232 Ω F] (X : Frame Ω F)
  (j : CoreArithmeticValuesNs2 Ω F F), j.σ X.x = X.x → (∀ f, X.D (j.σ f) = j.σ (X.D f)) ∧ (∀ n, ∀ q ∈ X.R n 0, j.σ q ∈ X.R n 0) ∧
    ∀ n (b b' : Valuation Ω ℝ≥0), (∀ c, b' c = b (j.τ c)) → ∀ q, IsAbsExistsPred188 X n b' q = IsAbsExistsPred188 X n b (j.σ q)

def PolynomialRingsNs70 : Prop := IsMatrixLinearPropPred70 fun _ Ω F _ _ _ _ _ _ _ C => ∀ W : Submodule Ω F, Module.Finite Ω W →
  (∀ γ, ∀ q ∈ W, C.ρ γ q ∈ W) → ∃ (r : ℕ) (e : Fin r → F), Submodule.span Ω (Set.range e) = W ∧
    LinearIndependent Ω e ∧ (∀ γ i, C.ρ γ (e i) = e i) ∧
    ∀ a : Fin r → Ω, (∀ γ, C.ρ γ (∑ i, a i • e i) = ∑ i, a i • e i) ↔ ∀ i, a i ∈ C.N.1

def MatrixLinearNs758 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [MatrixLinearNs232 Ω F] (X : Frame Ω F) (r : ℕ)
  (e : Fin r → F), LinearIndependent Ω e → (Matrix.of fun i j : Fin r => X.D^[i] (e j)).det ≠ 0

def IsMatrixLinearNeZeroPred24 : Prop := IsMatrixLinearPropPred70 fun L _ F _ _ _ _ _ _ t C => ∀ f : F, f ≠ 0 →
  WittSubspaceNs266 fun b : ArtinGaloisDefsNs6 L t => ∀ w, ArtinGaloisNs1820 b.1 w C.X.x → w f = 1

def IsLinIndepMemPred : Prop := IsMatrixLinearPropPred70 fun _ Ω F _ _ _ _ _ _ _ C => ∀ n ≥ (0 : ℤ), ∀ (r : ℕ) (e : Fin r → F),
  LinearIndependent Ω e → (∀ i, e i ∈ C.X.R n 0) → WittSubspaceNs266 fun b => MatrixLinearNs1310 b.1 (C.ν n b) e

def IsMatrixLinearLePred104 : Prop := IsMatrixLinearPropPred70 fun _ _ _ _ _ _ _ _ _ _ C => ∀ b, ∀ n ≥ (0 : ℤ), AbelianHeightsNs22 b.1 (C.ν n b) (C.X.R n 0) ∧
  ∀ n' ≥ (0 : ℤ), ∀ q ∈ C.X.R n 0, ∀ q' ∈ C.X.R n' 0, q * q' ∈ C.X.R (n + n') 0 ∧
    C.ν (n + n') b (q * q') ≤ C.ν n b q * C.ν n' b q'

def IsSubadditiveTensorNorm : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0) (A : Set V) (r : ℕ)
  (e : Fin r → V), LinearIndependent Ω e → (∀ i, e i ∈ A) →
    (∀ q ∈ A, ∃ a : Fin r → Ω, (∀ i, b (a i) ≤ 1) ∧ q = ∑ i, a i • e i) → MatrixLinearNs1310 b (expDef_2 b A) e

def IsSubmoduleSumExistsPred2 : Prop := IsMatrixLinearPropPred70 fun _ Ω F _ _ _ _ _ _ _ C => ∀ b, ∀ n ≥ (0 : ℤ), ∃ (r : ℕ) (e : Fin r → F),
  Submodule.span Ω (Set.range e) = C.X.R n 0 ∧ (∀ γ i, C.ρ γ (e i) = e i) ∧ (∀ i, C.ν n b (e i) ≤ 1) ∧
    MatrixLinearNs1310 b.1 (C.hat n b) e ∧ ∀ a : Fin r → Ω, (∀ γ, C.ρ γ (∑ i, a i • e i) = ∑ i, a i • e i) → ∀ i, a i ∈ C.N.1

def IsMatrixLinearExistsPred234 : Prop := IsMatrixLinearPropPred70 fun _ Ω _ _ _ _ _ _ _ _ C => ∀ n ≥ (0 : ℤ), ∀ b, ∀ q ∈ C.X.R n 0,
  C.ν n b q ≤ C.hat n b q ∧ ((∀ γ, C.ρ γ q = q) → ∃ c ∈ C.N.1, C.hat n b q = b.1 c) ∧
  (∀ (γ : Ω ≃ₐ[C.N.1] Ω) b', b.ConvexMeasureNs1152 γ b' → C.ν n b' q = C.ν n b (C.ρ γ q) ∧ C.hat n b' q = C.hat n b (C.ρ γ q)) ∧
  ∀ n' ≥ (0 : ℤ), ∀ q' ∈ C.X.R n' 0, C.hat (n + n') b (q * q') ≤ C.hat n b q * C.hat n' b q'

def IsMatrixLinearEqPred378 : Prop := LinearRecurrenceNs64 → WittSubspaceNs40
def IsMatrixLinearEqPred584 : Prop := LinearRecurrenceNs64 → CoreArithmeticStruct422 → WittSubspaceNs40 → FinrankSubmoduleSumStruct2
def IsMatrixLinearEqPred756 : Prop := LinearRecurrenceNs64 → CoreArithmeticStruct422 → FinrankSubmoduleSumStruct2 → FinrankSumStruct12
def IsMatrixLinearEqPred446 : Prop := Ground → CoreArithmeticNs2030 → ArtinGaloisNs86
def IsMatrixLinearEqPred1418 : Prop := Ground → CoreArithmeticNs2030 → MatrixLinearNs1826
def IsArtinGaloisEqPred478 : Prop := Ground → CoreArithmeticNs2030 → FinrankSubmoduleSumStruct2 → ArtinGaloisNs86 → MatrixLinearNs1826 → ConvexMeasureNs
def IsMatrixLinearEqPred922 : Prop := Ground → CoreArithmeticNs2030 → IsMatrixLinearExistsPred580
def IsMatrixLinearEqPred1782 : Prop := Ground → CoreArithmeticNs2030 → IsMatrixLinearExistsPred580 → IsMatrixLinearLePred92
def IsMatrixLinearEqPred1082 : Prop := Ground → CoreArithmeticNs2030 → IsMatrixLinearExistsPred580 → IsMatrixLinearNeZeroPred58
def IsMatrixLinearEqPred1590 : Prop := Ground → CoreArithmeticNs2030 → ArtinGaloisNs86 → IsMatrixLinearLePred92 → IsMatrixLinearNeZeroPred58 → FinrankSumStruct12 → WittSubspaceWeightsNs4 ∧ CoreArithmeticEvalNs
def IsMatrixLinearEqPred222 : Prop := Ground → CoreArithmeticNs2030 → IsMatrixLinearExistsPred580 → IsMatrixLinearLePred92 → CoreArithmeticNs2426
def IsMatrixLinearEqPred88 : Prop := LinearRecurrenceNs64 → MatrixLinearStruct186
def AbelianHeightsNs386 : Prop := DegStruct10 → PolynomialRingsNs70
def IsMatrixLinearEqPred1798 : Prop := LinearRecurrenceNs64 → MatrixLinearNs758
def IsMatrixLinearEqPred346 : Prop := Ground → IsSumMemPred → IsMatrixLinearNeZeroPred24
def IsMatrixLinearEqPred144 : Prop := Ground → CoreArithmeticNs2030 → IsMatrixLinearExistsPred186 → IsMatrixLinearLePred92 → MatrixLinearNs758 → IsMatrixLinearNeZeroPred24 → IsLinIndepMemPred
def IsMatrixLinearEqPred68 : Prop := Ground → CoreArithmeticNs2030 → IsMatrixLinearExistsPred186 → IsMatrixLinearLePred92 → IsMatrixLinearLePred104
def IsArtinGaloisEqPred652 : Prop := IsSubadditiveTensorNorm
def IsMatrixLinearEqPred1902 : Prop := Ground → MatrixLinearStruct186 → PolynomialRingsNs70 → IsMatrixLinearLePred104 → IsSubadditiveTensorNorm → IsSubmoduleSumExistsPred2
def IsMatrixLinearEqPred46 : Prop := Ground → MatrixLinearStruct186 → IsMatrixLinearLePred104 → IsSubmoduleSumExistsPred2 → IsMatrixLinearExistsPred234
def IsMatrixLinearEqPred554 : Prop := Ground → MatrixLinearStruct186 → PolynomialRingsNs70 → IsLinIndepMemPred → IsMatrixLinearLePred104 → IsSubadditiveTensorNorm → IsSubmoduleSumExistsPred2 → IsMatrixLinearExistsPred234 → IsLinIndepSubmoduleExistsPred6

end MatrixLinearNs2608

structure IsContMatrixAbsExistsPred2 : Prop where
  forms : WittSubspaceWeightsNs4
  val_fld_1894 : FinrankSumStruct12
  combinatorics_graph_eq_lem_462 : CoreArithmeticEvalNs
  chains : CoreArithmeticNs2426
  eval : MatrixLinearNs2608.WittSubspaceNs40
  val_fld_4576 : MatrixLinearNs2608.FinrankSubmoduleSumStruct2
  reduce : MatrixLinearNs2608.ArtinGaloisNs86
  twist : MatrixLinearNs2608.ConvexMeasureNs
  val_fld_4822 : MatrixLinearNs2608.IsMatrixLinearExistsPred580
  IsAbsExistsPred188 : MatrixLinearNs2608.IsMatrixLinearLePred92
  val_fld_1538 : MatrixLinearNs2608.MatrixLinearStruct186

end Arithmetic2.CoreArithmeticNs3662
