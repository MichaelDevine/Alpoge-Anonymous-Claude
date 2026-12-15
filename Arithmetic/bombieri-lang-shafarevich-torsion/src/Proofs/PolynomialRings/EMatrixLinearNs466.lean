import Proofs.AbelianHeights.EArtinGaloisNs2300
import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.WittSubspace.ProjectiveVarietiesCoreArithmeticNs144
import Proofs.PolynomialRings.EffectiveFormFinrankLePred56

noncomputable section

open MvPolynomial PolynomialRingsNs1080.MatrixLinearNs1998 SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm

namespace ProjectiveVarieties.E

abbrev MatrixLinearNs466 (Γ : CoreArithmeticNs2664) (Z : Γ.α → Set ℂ) : Prop := AbelianHeightsNs16 Γ fun a => {u : Unit → ℂ | u () ∈ Z a}

abbrev CombinatoricsGraphNs812 (Γ : CoreArithmeticNs2664) {J V : Γ.α → Type} [∀ a, InjTypeclass (J a)] [∀ a, InjTypeclass (V a)] (G : ∀ a, J a → MvPolynomial (V a) ℂ) : Prop :=
  CoreArithmeticNs1462 (Γ.primeDef_258 J) fun z => G z.1 z.2

def IsPolynomialRingsEqPred1216 (Φ : ∀ (Γ : CoreArithmeticNs2664) (J : Γ.α → Type) [∀ a, InjTypeclass (J a)] [∀ a, Fintype (J a)] (N : Γ.α → ℕ)
    (_ : ∀ a, J a → CombinatoricsGraphNs8 (N a) ℂ), Prop) : Prop := IsPolynomialRingsEqPred1400 fun Γ J _ _ => ∀ N G, PolynomialRingsNs1072 Γ N → CombinatoricsGraphNs812 Γ G → Φ Γ J N G

def IsMvpolyPolyCoeffEqZeroPred : Prop := (IsPolynomialRingsEqPred1400 fun Γ V _ _ => (∀ y : ∀ a, V a → ℂ, IsPolynomialRingsEqPred490 Γ y → MatrixLinearNs466 Γ fun a => artinGaloisDef_934 (y a)) ∧
    ∀ Z (q : ∀ a, MvPolynomial (V a) ℂ) b, MatrixLinearNs466 Γ Z → CoreArithmeticNs1462 Γ q → PolynomialRingsNs1072 Γ b → (PolynomialRingsNs1076 Γ fun a => ∀ α, (q a).coeff α ∈ Z a) ∧
      (PolynomialRingsNs1076 Γ fun a => ArtinGaloisNs846 (Z a) (b a) (q a)) ∧ (PolynomialRingsNs1076 Γ fun a => (q a).IsHomogeneous (b a)) ∧ PolynomialRingsNs1076 Γ fun a => q a = 0) ∧
  (IsPolynomialRingsEqPred1216 fun Γ _ _ _ _ H => ∀ Z b f, MatrixLinearNs466 Γ Z → PolynomialRingsNs1072 Γ b → CoreArithmeticNs1462 Γ f → PolynomialRingsNs1076 Γ fun a => IsSumExistsPred2 (Z a) (b a) (H a) (f a)) ∧
  IsPolynomialRingsEqPred1400 fun Γ J _ _ => ∀ (N b : Γ.α → ℕ) (P : ∀ a, (J a → CombinatoricsGraphNs8 (N a) ℂ) → Prop), PolynomialRingsNs1072 Γ N → PolynomialRingsNs1072 Γ b →
    (∀ Δ σ (q : ∀ z, J (σ z) → CombinatoricsGraphNs8 (N (σ z)) ℂ), ArtinGaloisNs82 Γ Δ σ → CombinatoricsGraphNs812 Δ q → PolynomialRingsNs1076 Δ fun z => P (σ z) (q z)) →
      PolynomialRingsNs1076 Γ fun a => ∃ q, (∀ j, (q j).totalDegree ≤ b a) ∧ P a q

def IsMvpolyPolyEqPred120 : Prop := (IsPolynomialRingsEqPred1400 fun Γ V _ _ => (∀ i : ∀ a, V a, PolynomialRingsNs280 Γ i → CoreArithmeticNs1462 Γ fun a => X (i a)) ∧
    (∀ t, WittSubspaceNs282 Γ t → CoreArithmeticNs1462 Γ fun a => (C (t a) : MvPolynomial (V a) ℂ)) ∧ (∀ f g : ∀ a, MvPolynomial (V a) ℂ, CoreArithmeticNs1462 Γ f → CoreArithmeticNs1462 Γ g →
      (CoreArithmeticNs1462 Γ fun a => f a + g a) ∧ (CoreArithmeticNs1462 Γ fun a => f a * g a) ∧ (CoreArithmeticNs1462 Γ fun a => f a - g a) ∧
        (∀ k, PolynomialRingsNs1072 Γ k → CoreArithmeticNs1462 Γ fun a => f a ^ k a) ∧ ∀ x, IsPolynomialRingsEqPred490 Γ x → WittSubspaceNs282 Γ fun a => eval (x a) (f a)) ∧
    (∀ (p : Γ.α → ℕ) (M : ∀ a, Fin (p a) × Fin (p a) → MvPolynomial (V a) ℂ), PolynomialRingsNs1072 Γ p → CombinatoricsGraphNs812 Γ M →
      CoreArithmeticNs1462 Γ fun a => (Matrix.of fun i j => M a (i, j)).det) ∧
    ∀ (J : Γ.α → Type) [∀ a, InjTypeclass (J a)] [∀ a, Fintype (J a)] (G : ∀ a, J a → MvPolynomial (V a) ℂ), SchemesCurvesNs588 Γ J → CombinatoricsGraphNs812 Γ G →
      (CoreArithmeticNs1462 Γ fun a => ∑ j, G a j) ∧ (CoreArithmeticNs1462 Γ fun a => ∏ j, G a j) ∧ (∀ f, CoreArithmeticNs1462 Γ f → CoreArithmeticNs1462 Γ fun a => aeval (G a) (f a)) ∧
      ∀ (J' : Γ.α → Type) [∀ a, InjTypeclass (J' a)] (G' : ∀ a, J' a → MvPolynomial (V a) ℂ), CombinatoricsGraphNs812 Γ G' →
        CombinatoricsGraphNs812 Γ fun a => Sum.elim (G a) (G' a)) ∧
  IsPolynomialRingsEqPred1216 fun Γ _ _ _ _ G => (AbelianHeightsNs16 Γ fun a => {x | ArtinGaloisNs1088 (G a) x}) ∧ ∀ c, PolynomialRingsNs1072 Γ c → CombinatoricsGraphNs812 Γ fun a => artinGaloisDef_1548 (c a) (G a)

def IsMatrixEqPred6 : Prop := ∀ (Γ : CoreArithmeticNs2664) (s N : Γ.α → ℕ), PolynomialRingsNs1072 Γ s → PolynomialRingsNs1072 Γ N →
  (∀ G : ∀ a, Fin (s a + 1) → CombinatoricsGraphNs8 (N a) ℂ, CombinatoricsGraphNs812 Γ G → CoreArithmeticNs1462 Γ fun a => idealMatrixDetDef (G a)) ∧ ∀ F : ∀ a, PolynomialRingsNs1434 (s a) (N a) ℂ, CoreArithmeticNs1462 Γ F →
    (∀ g : ∀ a, Matrix (Fin (N a)) (Fin (N a)) ℂ, (IsPolynomialRingsEqPred490 Γ fun a (u : Fin (N a) × Fin (N a)) => g a u.1 u.2) →
      (CoreArithmeticNs1462 Γ fun a => matrixSumMatrixDef_20 (g a) (F a)) ∧ CoreArithmeticNs1462 Γ fun a => derivSumMatrixDef (g a) (F a)) ∧
    (∀ z, IsPolynomialRingsEqPred490 Γ z → CoreArithmeticNs1462 Γ fun a => artinGaloisDef_450 (F a) (z a)) ∧ PolynomialRingsNs1076 Γ fun a => ∀ Y, derivSumMatrixDef Y (F a) = 0 → Y = 0

def IsPolynomialRingsEqPred442 : Prop := IsPolynomialRingsEqPred1216 fun Γ _ _ _ _ G => ∀ n a b e, PolynomialRingsNs1072 Γ n → PolynomialRingsNs1072 Γ a → PolynomialRingsNs1072 Γ b → PolynomialRingsNs1072 Γ e →
  PolynomialRingsNs1076 Γ fun z => IsMatrixDetDerivExistsPred2 (n z) (a z) (b z) (e z) (G z)

def IsPolynomialRingsEqPred96 : Prop := IsPolynomialRingsEqPred1216 fun Γ _ _ _ _ G => ∀ c d e, PolynomialRingsNs1072 Γ c → PolynomialRingsNs1072 Γ d → PolynomialRingsNs1072 Γ e →
  (PolynomialRingsNs1076 Γ fun z => IsProdExistsPred14 (c z) (d z) (e z) (G z)) ∧ PolynomialRingsNs1076 Γ fun z => IsSumExistsPred10 (d z) (e z) (G z)

def IsPolynomialRingsExistsPred378 : Prop := IsPolynomialRingsEqPred1216 fun Γ _ _ _ _ G => ∀ Z n a b e e', MatrixLinearNs466 Γ Z → PolynomialRingsNs1072 Γ n → PolynomialRingsNs1072 Γ a → PolynomialRingsNs1072 Γ b → PolynomialRingsNs1072 Γ e → PolynomialRingsNs1072 Γ e' →
  PolynomialRingsNs1076 Γ fun z => ∃ γ, IsSumExistsPred76 (Z z) (n z) (a z) (b z) (e z) (e' z) (G z) γ

def IsPolynomialRingsEqPred108 : Prop := IsPolynomialRingsEqPred1400 fun Γ ι _ _ => ∀ (E b p : Γ.α → ℕ) (y : ∀ a, ι a → ℂ) (τ : ∀ a, Fin (p a) → ℂ), PolynomialRingsNs1072 Γ E →
  PolynomialRingsNs1072 Γ b → PolynomialRingsNs1072 Γ p → IsPolynomialRingsEqPred490 Γ y → IsPolynomialRingsEqPred490 Γ τ → PolynomialRingsNs1076 Γ fun a => IsInjSumExistsPred (E a) (b a) (y a) (τ a)

def ComplexAnalyticNs36 (Φ : ∀ (Γ : CoreArithmeticNs2664) (_ : Γ.α → ArtinGaloisNs2300) (_ : Γ.α → ℕ), Prop) : Prop := ∀ (Γ : CoreArithmeticNs2664) (D : Γ.α → ArtinGaloisNs2300) (k : Γ.α → ℕ),
  (PolynomialRingsNs1072 Γ fun z => (D z).s) → (PolynomialRingsNs1072 Γ fun z => (D z).N) → (PolynomialRingsNs1072 Γ fun z => (D z).n) → (PolynomialRingsNs1072 Γ fun z => (D z).d) →
  (PolynomialRingsNs1072 Γ fun z => (D z).a) → (PolynomialRingsNs1072 Γ fun z => (D z).b) → (PolynomialRingsNs1072 Γ fun z => (D z).e) → (PolynomialRingsNs1072 Γ fun z => (D z).T) → PolynomialRingsNs1072 Γ k →
  (CombinatoricsGraphNs812 Γ fun z => (D z).G) → (IsPolynomialRingsEqPred490 Γ fun z => (D z).y) →
  (IsPolynomialRingsEqPred490 Γ fun z (u : Fin (D z).N × Fin (D z).N) => (D z).g u.1 u.2) → Φ Γ D k

def IsPolynomialRingsEqPred178 (P : ArtinGaloisNs2300 → ℕ → ℕ → Prop) : Prop := ComplexAnalyticNs36 fun Γ D k => ∀ E, PolynomialRingsNs1072 Γ E → PolynomialRingsNs1076 Γ fun z => P (D z) (k z) (E z)

def IsPolynomialRingsEqPred1428 : Prop := ComplexAnalyticNs36 fun Γ D k => PolynomialRingsNs1076 Γ fun z => (D z).CoreArithmeticNs1034 (k z)

def IsPolynomialRingsEqPred1704 : Prop := ComplexAnalyticNs36 fun Γ D k => PolynomialRingsNs1076 Γ fun z => IsMatrixCoeffSumExistsPred2 (artinGaloisDef_934 (D z).y) (k z) (D z).e (idealMatrixDetDef (D z).G)

def IsPolynomialRingsEqPred998 : Prop := ComplexAnalyticNs36 fun Γ D k => ∀ (p : Γ.α → ℕ) (τ : ∀ z, Fin (p z) → ℂ), PolynomialRingsNs1072 Γ p → IsPolynomialRingsEqPred490 Γ τ →
  PolynomialRingsNs1076 Γ fun z => ConvexMeasureNs1152 (k z) (idealMatrixDetDef (D z).G) (D z).y (τ z)

def ArtinGaloisNs50 : Prop := ∀ P, IsPolynomialRingsEqPred178 P → CompleteVarieties P → PolynomialRingsNs1106 P

def IsPolynomialRingsLtPred40 : Prop := (∀ a, 0 < a → MatrixLinearNs206 a 0) ∧ IsTensorLiouvilleEventuallyPred6 ∧ ProjectiveVarieties.PolynomialRingsNs368 ∧ ValAbsStruct6

structure PolynomialRingsStruct458 : Prop where
  val_fld_2690 : IsComputableEqPred14
  val_fld_1402 : MvpolyPolyCardStruct76
  sized : Sized2
  transfer : HeightTransfer
  val_fld_3914 : CardStruct32
  val_fld_4022 : ValStruct66
  val_fld_5762 : IsLogExpLePred10
  ncard_eq_lem_16 : IsMvpolyPolyIdealExistsPred150
  val_fld_1084 : IsFinrankLePred30
  val_fld_2988 : IsFinrankNormAbsExistsPred
  val_fld_1444 : IsGaloisFinrankValExistsPred
  val_fld_5580 : IsPrimeSpectrumDiscrFinrankExistsPred
  val_fld_420 : LogHeightFinrankExpStruct

structure PolynomialRingsStruct382 : Prop extends ArtinGaloisNs206 where
  log : IsPolynomialRingsEqPred1598
  core_arithmetic_iff_lem_270 : IsComputableMonoExistsPred4
  more : IsFinrankLePred56
  val_fld_2642 : IsPolynomialRingsEqPred574
  val_fld_3310 : IsPolynomialRingsEqPred82
  val_fld_1306 : IsPolynomialRingsEqPred924
  val_fld_4170 : IsPolynomialRingsEqPred1236

structure PolynomialRingsStruct118 : Prop where
  val_fld_3912 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsIdealExistsPred16
  val_fld_1852 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsArtinGaloisEqZeroPred18
  conductor : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsIdealExistsPred16 → IsArtinGaloisEqZeroPred18 → PolynomialRingsNs22
  level : CoreArithmeticNs14 → PolynomialRingsStruct458 → PolynomialRingsNs22 → CoreArithmeticNs172
  polynomial_rings_iff_of_mvpoly_poly_lem_10 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsArtinGaloisIffPred110
  val_fld_1028 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsSubmoduleIffPred38
  val_fld_4548 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsArtinGaloisIffPred102
  val_fld_6398 : CoreArithmeticNs14 → PolynomialRingsStruct458 → Irred → CoreArithmeticNs172 → IsArtinGaloisIffPred110 → IsSubmoduleIffPred38 → IsArtinGaloisIffPred102 → IsArtinGaloisIffPred82
  val_fld_5150 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsIdealExistsPred16 → IsArtinGaloisLePred66
  val_fld_5618 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsArtinGaloisSubsetPred
  val_fld_4478 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsInjExistsPred18
  val_fld_4344 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsArtinGaloisEventuallyPred8
  val_fld_2000 : PolynomialRingsStruct382 → IsMvpolyPolyCoeffEqZeroPred
  val_fld_536 : PolynomialRingsStruct382 → IsMvpolyPolyEqPred120
  val_fld_5294 : PolynomialRingsStruct382 → IsMvpolyPolyEqPred120 → IsMatrixEqPred6
  val_fld_452 : PolynomialRingsStruct382 → IsMvpolyPolyCoeffEqZeroPred → IsMvpolyPolyEqPred120 → IsPolynomialRingsEqPred442
  val_fld_1594 : PolynomialRingsStruct382 → IsMvpolyPolyCoeffEqZeroPred → IsMvpolyPolyEqPred120 → IsPolynomialRingsEqPred96
  val_fld_1924 : PolynomialRingsStruct382 → IsMvpolyPolyCoeffEqZeroPred → IsMvpolyPolyEqPred120 → IsMatrixEqPred6 → IsPolynomialRingsEqPred442 → IsPolynomialRingsEqPred96 → IsPolynomialRingsEqPred1428
  val_fld_2998 : PolynomialRingsStruct382 → IsMvpolyPolyCoeffEqZeroPred → IsMvpolyPolyEqPred120 → IsMatrixEqPred6 → IsPolynomialRingsEqPred1704
  val_fld_3034 : PolynomialRingsStruct382 → IsMvpolyPolyCoeffEqZeroPred → IsMvpolyPolyEqPred120 → IsPolynomialRingsExistsPred378
  val_fld_4988 : PolynomialRingsStruct382 → IsMvpolyPolyCoeffEqZeroPred → IsMvpolyPolyEqPred120 → IsMatrixEqPred6 → IsPolynomialRingsEqPred998
  val_fld_428 : PolynomialRingsStruct382 → IsPolynomialRingsEqPred108
  search : PolynomialRingsStruct382 → ArtinGaloisNs50
  val_fld_1992 : PolynomialRingsStruct382 → IsMvpolyPolyCoeffEqZeroPred → IsMvpolyPolyEqPred120 → IsMatrixEqPred6 → IsPolynomialRingsEqPred178 IsDetCoeffNeZeroPred
  val_fld_3028 : PolynomialRingsStruct382 → IsMvpolyPolyCoeffEqZeroPred → IsMvpolyPolyEqPred120 → IsPolynomialRingsEqPred1428 → IsPolynomialRingsExistsPred378 → IsPolynomialRingsEqPred178 IsAbelianHeightsEqPred1026
  val_fld_4170 : PolynomialRingsStruct382 → IsPolynomialRingsEqPred1428 → IsPolynomialRingsEqPred1704 → IsPolynomialRingsEqPred998 → IsPolynomialRingsEqPred178 IsAbelianHeightsExistsPred30 ∧ (IsPolynomialRingsEqPred108 → IsPolynomialRingsEqPred178 IsAbelianHeightsExistsPred236)
  val_fld_3220 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsComputableMonoExistsPred
  val_fld_934 : CoreArithmeticNs14 → PolynomialRingsStruct458 → CoreArithmeticNs144 → ValAbsStruct10
  val_fld_2402 : CoreArithmeticNs14 → PolynomialRingsStruct458 → AbelianHeightsStruct52
  val_fld_418 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsSumNeZeroPred32
  val_fld_438 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsLogHeightFinrankSumLePred2
  val_fld_394 : CoreArithmeticNs14 → PolynomialRingsStruct458 → CompleteVarieties IsDetCoeffNeZeroPred
  val_fld_1452 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsArtinGaloisIffPred82 → IsArtinGaloisEventuallyPred8 → CompleteVarieties IsAbelianHeightsEqPred1026
  val_fld_5024 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsArtinGaloisIffPred82 → IsArtinGaloisSubsetPred → IsPolynomialRingsLtPred40 → CompleteVarieties IsAbelianHeightsExistsPred30
  val_fld_2550 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsArtinGaloisIffPred82 → IsArtinGaloisSubsetPred → ValAbsStruct10 → AbelianHeightsStruct52 → IsMatrixLinearExistsPred146 → CompleteVarieties IsAbelianHeightsExistsPred236
  val_fld_1016 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IdealDiscrFinrankStruct
  val_fld_1962 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IdealDiscrFinrankStruct → IsDiscrFinrankMatrixExistsPred6
  measurableDef_6 : CoreArithmeticNs14 → PolynomialRingsStruct458 → CoreArithmeticNs2422
  val_fld_1394 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsArtinGaloisLePred66 → IsDiscrFinrankMatrixExistsPred6 → CoreArithmeticNs2422 → IsDiscrFinrankCoeffExistsPred
  val_fld_4490 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsFinrankLePred10
  val_fld_4144 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsArtinGaloisIffPred82 → IsDiscrFinrankCoeffExistsPred → IsFinrankLePred10 → IsLogHeightDiscrFinrankExistsPred8 → PolynomialRingsNs1106 IsAbelianHeightsExistsPred30 → IsDiscrFinrankAbsEqZeroPred
  val_fld_2650 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsComputableMonoExistsPred → IsArtinGaloisIffPred82 → IsDiscrFinrankCoeffExistsPred → IsFinrankLePred10 → AbelianHeightsStruct52 → IsLogHeightDiscrFinrankExistsPred28 → PolynomialRingsNs1106 IsAbelianHeightsExistsPred236 → IsDiscrFinrankComputableExistsPred10
  val_fld_3510 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsMatrixExistsPred6 → IsDetExistsPred38
  val_fld_6458 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsSubmoduleIffPred12 → IsDetExistsPred38 → IsAbelianHeightsLtPred30
  val_fld_4534 : CoreArithmeticNs14 → PolynomialRingsStruct458 → PolynomialRingsNs1106 IsDetCoeffNeZeroPred → IsFinrankCoeffLePred
  val_fld_4486 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsArtinGaloisIffPred82 → PolynomialRingsNs1106 IsAbelianHeightsEqPred1026 → IsFinrankCoeffExistsPred4
  val_fld_842 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsInjExistsPred18 → IsFinrankCoeffExistsPred4 → IsFinrankCoeffExistsPred6
  val_fld_302 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsInjExistsPred18 → IsFinrankCoeffExistsPred4 → IsFinrankCoeffExistsPred2
  val_fld_282 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsMatrixCoeffExistsPred2
  val_fld_3936 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsFinrankCoeffLePred → IsFinrankCoeffExistsPred6 → IsMatrixCoeffExistsPred2 → IsDiscrFinrankCoeffExistsPred6
  val_fld_72 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsArtinGaloisEqPred1440 → IsIdealExistsPred42 → IsFinrankCoeffExistsPred2 → IsFinrankCoeffExistsPred10
  val_fld_2048 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IdealDiscrFinrankStruct → IsDiscrFinrankAbsExistsPred8
  val_fld_1298 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsComputableMonoExistsPred → IsMatrixCoeffExistsPred2 → IsDiscrFinrankCoeffExistsPred6 → IsFinrankCoeffExistsPred10 → IsDiscrFinrankAbsExistsPred8 → IsDiscrFinrankComputableExistsPred12
  prop_fld_958 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsAbelianHeightsLtPred30 → IsDiscrFinrankAbsEqZeroPred → IsDiscrFinrankCoeffExistsPred6 → IsDiscrFinrankCoeffExistsPred2 fun b _ _ => b = 0
  prop_fld_1398 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsComputableMonoExistsPred → IsAbelianHeightsLtPred30 → IsMatrixCoeffExistsPred2 → IsDiscrFinrankComputableExistsPred10 → IsDiscrFinrankComputableExistsPred12 → IsDiscrFinrankCoeffExistsPred2 fun b r σ => 0 < b ∧ r ≤ σ
  val_fld_776 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsPrimeSpectrumIdealNormIdealExistsPred36
  mono_fld_12 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsPrimeSpectrumIdealNormIdealExistsPred36 → ∀ ok, (∀ b r, Monotone (ok b r)) → IsDiscrFinrankCoeffExistsPred2 ok → IsPrimeSpectrumLogHeightIdealIffPred ok
  val_fld_1326 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsLogHeightIdealFinrankIffPred
  core_arithmetic_eq_lem_2052 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsLogHeightIdealFinrankIffPred → ((IsPrimeSpectrumLogHeightIdealIffPred fun b _ _ => b = 0) → EffectiveCase.Torsion2) ∧ ((IsPrimeSpectrumLogHeightIdealIffPred fun b r σ => 0 < b ∧ r ≤ σ) → EffectiveCase.IsMvpolyPolyIdealLtPred16)

theorem prime_spectrum_ideal_iff_lem_4 (o : CoreArithmeticNs14) (e : PolynomialRingsStruct458) (f : PolynomialRingsStruct382) (q : PolynomialRingsStruct118) (h_eq_hyp_8816 : Irred) (h_step_hyp_2060 : IsMatrixExistsPred6)
    (h_step_hyp_37006 : IsSubmoduleIffPred12) (h_step_hyp_6546 : IsPolynomialRingsLtPred40) (h_step_hyp_4616 : IsLogHeightDiscrFinrankExistsPred8) : EffectiveCase.Torsion2 :=
  have h_step_hyp_13464 := q.val_fld_3912 o e
  have h_eq_hyp_8622 := q.val_fld_1852 o e
  have h_eq_hyp_6154 := q.conductor o e h_step_hyp_13464 h_eq_hyp_8622
  have h_eq_hyp_8428 := q.level o e h_eq_hyp_6154
  have h_eq_hyp_7460 := q.polynomial_rings_iff_of_mvpoly_poly_lem_10 o e
  have h_eq_hyp_7776 := q.val_fld_1028 o e
  have h_eq_hyp_9268 := q.val_fld_4548 o e
  have h_eq_hyp_8368 := q.val_fld_6398 o e h_eq_hyp_8816 h_eq_hyp_8428 h_eq_hyp_7460 h_eq_hyp_7776 h_eq_hyp_9268
  have h_eq_hyp_1206 := q.val_fld_5150 o e h_step_hyp_13464
  have h_eq_hyp_2420 := q.val_fld_5618 o e
  have h_eq_hyp_60 := q.val_fld_4478 o e
  have h_eq_hyp_4710 := q.val_fld_4344 o e
  have h_eq_hyp_560 := q.val_fld_2000 f
  have h_eq_hyp_7778 := q.val_fld_536 f
  have h_eq_hyp_7890 := q.val_fld_5294 f h_eq_hyp_7778
  have h_eq_hyp_6400 := q.val_fld_452 f h_eq_hyp_560 h_eq_hyp_7778
  have h_eq_hyp_2332 := q.val_fld_1594 f h_eq_hyp_560 h_eq_hyp_7778
  have h_eq_hyp_3032 := q.val_fld_1924 f h_eq_hyp_560 h_eq_hyp_7778 h_eq_hyp_7890 h_eq_hyp_6400 h_eq_hyp_2332
  have h_eq_hyp_2164 := q.val_fld_2998 f h_eq_hyp_560 h_eq_hyp_7778 h_eq_hyp_7890
  have h_eq_hyp_3532 := q.val_fld_3034 f h_eq_hyp_560 h_eq_hyp_7778
  have h_eq_hyp_7990 := q.val_fld_4988 f h_eq_hyp_560 h_eq_hyp_7778 h_eq_hyp_7890
  have h_eq_hyp_8160 := q.search f
  have h_eq_hyp_9828 := q.val_fld_1992 f h_eq_hyp_560 h_eq_hyp_7778 h_eq_hyp_7890
  have h_eq_hyp_3052 := q.val_fld_3028 f h_eq_hyp_560 h_eq_hyp_7778 h_eq_hyp_3032 h_eq_hyp_3532
  have h_eq_hyp_6752 := q.val_fld_4170 f h_eq_hyp_3032 h_eq_hyp_2164 h_eq_hyp_7990
  have h_eq_hyp_3836 := q.val_fld_394 o e
  have h_eq_hyp_4804 := q.val_fld_1452 o e h_eq_hyp_8368 h_eq_hyp_4710
  have h_eq_hyp_5760 := h_eq_hyp_8160 _ h_eq_hyp_9828 h_eq_hyp_3836
  have h_eq_hyp_8276 := h_eq_hyp_8160 _ h_eq_hyp_3052 h_eq_hyp_4804
  have h_eq_hyp_2698 := q.val_fld_1016 o e
  have h_eq_hyp_660 := q.val_fld_1962 o e h_eq_hyp_2698
  have h_eq_hyp_3728 := q.measurableDef_6 o e
  have h_eq_hyp_6062 := q.val_fld_1394 o e h_eq_hyp_1206 h_eq_hyp_660 h_eq_hyp_3728
  have h_eq_hyp_2678 := q.val_fld_4490 o e
  have h_eq_hyp_7550 := q.val_fld_3510 o e h_step_hyp_2060
  have h_eq_hyp_4434 := q.val_fld_6458 o e h_step_hyp_37006 h_eq_hyp_7550
  have h_eq_hyp_1592 := q.val_fld_4534 o e h_eq_hyp_5760
  have h_eq_hyp_6566 := q.val_fld_4486 o e h_eq_hyp_8368 h_eq_hyp_8276
  have h_eq_hyp_6876 := q.val_fld_842 o e h_eq_hyp_60 h_eq_hyp_6566
  have h_eq_hyp_3678 := q.val_fld_282 o e
  have h_eq_hyp_2016 := q.val_fld_3936 o e h_eq_hyp_1592 h_eq_hyp_6876 h_eq_hyp_3678
  have h_eq_hyp_6778 := q.val_fld_776 o e
  have h_eq_hyp_3414 := q.mono_fld_12 o e h_eq_hyp_6778
  have h_eq_hyp_6078 := q.val_fld_1326 o e
  have h_eq_hyp_5370 := q.core_arithmetic_eq_lem_2052 o e h_eq_hyp_6078
  have h_eq_hyp_8054 := q.val_fld_5024 o e h_eq_hyp_8368 h_eq_hyp_2420 h_step_hyp_6546
  have h_eq_hyp_8978 := h_eq_hyp_8160 _ h_eq_hyp_6752.1 h_eq_hyp_8054
  have h_eq_hyp_3510 := q.val_fld_4144 o e h_eq_hyp_8368 h_eq_hyp_6062 h_eq_hyp_2678 h_step_hyp_4616 h_eq_hyp_8978
  have h_eq_hyp_5636 := q.prop_fld_958 o e h_eq_hyp_4434 h_eq_hyp_3510 h_eq_hyp_2016
  h_eq_hyp_5370.1 (h_eq_hyp_3414 _ (fun _ _ _ _ _ h => h) h_eq_hyp_5636)

theorem core_arithmetic_eq_lem_19356 (o : CoreArithmeticNs14) (e : PolynomialRingsStruct458) (f : PolynomialRingsStruct382) (q : PolynomialRingsStruct118) (h_eq_hyp_8816 : Irred) (h_step_hyp_2060 : IsMatrixExistsPred6)
    (h_step_hyp_37006 : IsSubmoduleIffPred12) (h_step_hyp_31278 : CoreArithmeticNs144) (h_step_hyp_39340 : IsMatrixLinearExistsPred146) (h_eq_hyp_8420 : IsArtinGaloisEqPred1440) (h_eq_hyp_9732 : IsIdealExistsPred42)
    (h_step_hyp_36562 : IsLogHeightDiscrFinrankExistsPred28) : EffectiveCase.IsMvpolyPolyIdealLtPred16 :=
  have h_step_hyp_13464 := q.val_fld_3912 o e
  have h_eq_hyp_8622 := q.val_fld_1852 o e
  have h_eq_hyp_6154 := q.conductor o e h_step_hyp_13464 h_eq_hyp_8622
  have h_eq_hyp_8428 := q.level o e h_eq_hyp_6154
  have h_eq_hyp_7460 := q.polynomial_rings_iff_of_mvpoly_poly_lem_10 o e
  have h_eq_hyp_7776 := q.val_fld_1028 o e
  have h_eq_hyp_9268 := q.val_fld_4548 o e
  have h_eq_hyp_8368 := q.val_fld_6398 o e h_eq_hyp_8816 h_eq_hyp_8428 h_eq_hyp_7460 h_eq_hyp_7776 h_eq_hyp_9268
  have h_eq_hyp_1206 := q.val_fld_5150 o e h_step_hyp_13464
  have h_eq_hyp_2420 := q.val_fld_5618 o e
  have h_eq_hyp_60 := q.val_fld_4478 o e
  have h_eq_hyp_4710 := q.val_fld_4344 o e
  have h_eq_hyp_560 := q.val_fld_2000 f
  have h_eq_hyp_7778 := q.val_fld_536 f
  have h_eq_hyp_7890 := q.val_fld_5294 f h_eq_hyp_7778
  have h_eq_hyp_6400 := q.val_fld_452 f h_eq_hyp_560 h_eq_hyp_7778
  have h_eq_hyp_2332 := q.val_fld_1594 f h_eq_hyp_560 h_eq_hyp_7778
  have h_eq_hyp_3032 := q.val_fld_1924 f h_eq_hyp_560 h_eq_hyp_7778 h_eq_hyp_7890 h_eq_hyp_6400 h_eq_hyp_2332
  have h_eq_hyp_2164 := q.val_fld_2998 f h_eq_hyp_560 h_eq_hyp_7778 h_eq_hyp_7890
  have h_eq_hyp_3532 := q.val_fld_3034 f h_eq_hyp_560 h_eq_hyp_7778
  have h_eq_hyp_7990 := q.val_fld_4988 f h_eq_hyp_560 h_eq_hyp_7778 h_eq_hyp_7890
  have h_eq_hyp_8160 := q.search f
  have h_eq_hyp_9828 := q.val_fld_1992 f h_eq_hyp_560 h_eq_hyp_7778 h_eq_hyp_7890
  have h_eq_hyp_3052 := q.val_fld_3028 f h_eq_hyp_560 h_eq_hyp_7778 h_eq_hyp_3032 h_eq_hyp_3532
  have h_eq_hyp_6752 := q.val_fld_4170 f h_eq_hyp_3032 h_eq_hyp_2164 h_eq_hyp_7990
  have h_eq_hyp_3836 := q.val_fld_394 o e
  have h_eq_hyp_4804 := q.val_fld_1452 o e h_eq_hyp_8368 h_eq_hyp_4710
  have h_eq_hyp_5760 := h_eq_hyp_8160 _ h_eq_hyp_9828 h_eq_hyp_3836
  have h_eq_hyp_8276 := h_eq_hyp_8160 _ h_eq_hyp_3052 h_eq_hyp_4804
  have h_eq_hyp_2698 := q.val_fld_1016 o e
  have h_eq_hyp_660 := q.val_fld_1962 o e h_eq_hyp_2698
  have h_eq_hyp_3728 := q.measurableDef_6 o e
  have h_eq_hyp_6062 := q.val_fld_1394 o e h_eq_hyp_1206 h_eq_hyp_660 h_eq_hyp_3728
  have h_eq_hyp_2678 := q.val_fld_4490 o e
  have h_eq_hyp_7550 := q.val_fld_3510 o e h_step_hyp_2060
  have h_eq_hyp_4434 := q.val_fld_6458 o e h_step_hyp_37006 h_eq_hyp_7550
  have h_eq_hyp_1592 := q.val_fld_4534 o e h_eq_hyp_5760
  have h_eq_hyp_6566 := q.val_fld_4486 o e h_eq_hyp_8368 h_eq_hyp_8276
  have h_eq_hyp_6876 := q.val_fld_842 o e h_eq_hyp_60 h_eq_hyp_6566
  have h_eq_hyp_3678 := q.val_fld_282 o e
  have h_eq_hyp_2016 := q.val_fld_3936 o e h_eq_hyp_1592 h_eq_hyp_6876 h_eq_hyp_3678
  have h_eq_hyp_6778 := q.val_fld_776 o e
  have h_eq_hyp_3414 := q.mono_fld_12 o e h_eq_hyp_6778
  have h_eq_hyp_6078 := q.val_fld_1326 o e
  have h_eq_hyp_5370 := q.core_arithmetic_eq_lem_2052 o e h_eq_hyp_6078
  have h_eq_hyp_3908 := q.val_fld_428 f
  have h_step_hyp_10370 := q.val_fld_3220 o e
  have h_eq_hyp_234 := q.val_fld_934 o e h_step_hyp_31278
  have h_eq_hyp_8880 := q.val_fld_2402 o e
  have h_eq_hyp_1696 := q.val_fld_2550 o e h_eq_hyp_8368 h_eq_hyp_2420 h_eq_hyp_234 h_eq_hyp_8880 h_step_hyp_39340
  have h_eq_hyp_8348 := h_eq_hyp_8160 _ (h_eq_hyp_6752.2 h_eq_hyp_3908) h_eq_hyp_1696
  have h_eq_hyp_3352 := q.val_fld_2650 o e h_step_hyp_10370 h_eq_hyp_8368 h_eq_hyp_6062 h_eq_hyp_2678 h_eq_hyp_8880 h_step_hyp_36562 h_eq_hyp_8348
  have h_eq_hyp_4940 := q.val_fld_302 o e h_eq_hyp_60 h_eq_hyp_6566
  have h_eq_hyp_5930 := q.val_fld_72 o e h_eq_hyp_8420 h_eq_hyp_9732 h_eq_hyp_4940
  have h_eq_hyp_8114 := q.val_fld_2048 o e h_eq_hyp_2698
  have h_eq_hyp_7510 := q.val_fld_1298 o e h_step_hyp_10370 h_eq_hyp_3678 h_eq_hyp_2016 h_eq_hyp_5930 h_eq_hyp_8114
  have h_eq_hyp_1054 := q.prop_fld_1398 o e h_step_hyp_10370 h_eq_hyp_4434 h_eq_hyp_3678 h_eq_hyp_3352 h_eq_hyp_7510
  h_eq_hyp_5370.2 (h_eq_hyp_3414 _ (fun _ _ _ _ l h => ⟨h.1, h.2.trans l⟩) h_eq_hyp_1054)

end ProjectiveVarieties.E
