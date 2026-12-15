import Proofs.ArtinGalois.ArtinGaloisNs2112CoreArithmeticEq

open Arithmetic2.V.SchemeSetting

namespace Arithmetic2.ArtinGaloisNs2112

def IsArtinGaloisEqPred562 : Prop := PolynomialRingsNs1664 → IdealPrimeStruct72 → ArtinGaloisCoreNs → DivisorialModels

def MatrixLinearNs2838 : Prop := PolynomialRingsNs1664 → IdealPrimeStruct54 → IdealPrimeStruct72 → ValStruct42

def SuppStruct4 : Prop := ArtinGaloisCoreNs → ValAbsStruct

def IsCoreArithmeticEqPred1896 : Prop := PolynomialRingsNs1664 → IdealPrimeStruct72 → WittSubspaceStruct6 → IsCoreArithmeticExistsPred156

def IsArtinGaloisEqPred1588 : Prop := DivisorialModels → ValStruct68

def IsArtinGaloisEqPred682 : Prop := PolynomialRingsStruct294 → PolynomialRingsStruct386 → CoreArithmeticNs2600 → DivisorialModels → ValAbsStruct → MatrixLinearStruct12 → CoreArithmeticNs154 → IsCoreArithmeticExistsPred156 →
    ValStruct68 → PolynomialRingsStruct214

def IsMatrixLinearEqPred1808 : Prop := WittSubspaceNs30 → Generate → SchemesCurvesNs798

def IsCoreArithmeticEqPred972 : Prop := WittSubspaceNs30 → Chain2

def IsArtinGaloisEqPred1154 : Prop := WittSubspaceNs30 → PolynomialRingsStruct54

def IsArtinGaloisEqPred946 : Prop := WittSubspaceNs30 → Chain2 → SumProdStruct14

def IsArtinGaloisEqPred2138 : Prop := WittSubspaceStruct6 → Order

def IsArtinGaloisEqPred200 : Prop := ArtinGaloisCoreNs → PrimeStruct26

def IsArtinGaloisEqPred856 : Prop := ArtinGaloisCoreNs → ValStruct42 → SchemesCurvesNs798 → IsCoeffIffPred → SumProdStruct14 → Order → PrimeStruct26 →
    IdealPrimeStruct70

def IsArtinGaloisEqPred1778 : Prop := PolynomialRingsStruct448 → ArtinGaloisCoreNs → Chain2 → IsMvpolyPolyEqPred96 → PolynomialRingsStruct256

def IsArtinGaloisEqPred524 : Prop := PolynomialRingsStruct448 → PolynomialRingsStruct246 → WittSubspaceStruct322

def IsArtinGaloisEqPred1128 : Prop := PolynomialRingsStruct294 → CoreArithmeticNs2600 → CoreArithmeticNs154 → PolynomialRingsStruct428

def IsArtinGaloisEqPred1676 : Prop := CoreArithmeticNs2600 → PolynomialRingsStruct214 → IdealPrimeStruct70 → PrimeStruct16 → PolynomialRingsStruct256 → WittSubspaceStruct322 → PolynomialRingsStruct442

def IsArtinGaloisEqPred1324 : Prop := WittSubspaceNs30 → PolynomialRingsStruct448 → PolynomialRingsStruct214 → PolynomialRingsStruct54 → IdealPrimeStruct70 → PolynomialRingsStruct256 →
    WittSubspaceStruct322 → PolynomialRingsStruct442 → ArtinGaloisStruct546

def IsArtinGaloisEqPred390 : Prop := PolynomialRingsStruct294 → IsCoreArithmeticLePred478 → PolynomialRingsStruct386 → PolynomialRingsStruct54 → PolynomialRingsStruct256 → WittSubspaceStruct322 →
    PolynomialRingsStruct428 → PolynomialRingsStruct442 → ArtinGaloisStruct546 → ArtinGaloisStruct636

def IsArtinGaloisEqPred1002 : Prop := WittSubspaceNs30 → ArtinGaloisCoreNs → ValStruct70

def IsArtinGaloisEqPred906 : Prop := IsCoreArithmeticLePred478 → IsPolynomialRingsExistsPred88 → ConvexMeasureNs18

def IsArtinGaloisEqPred500 : Prop := SchemesCurvesNs798 → IsIdealIffPred2 → IsPolynomialRingsExistsPred88 → MvpolyPolyStruct226

def IsArtinGaloisEqPred1434 : Prop := PolynomialRingsStruct386 → ConvexMeasureNs18 → MvpolyPolyStruct226 → MvpolyPolyCoeffStruct54 → ArtinGaloisStruct610

def IsArtinGaloisEqPred36 : Prop := ArtinGaloisStruct610 → WittSubspaceNs54 → MvpolyPolyStruct174 → MvpolyPolyAbsStruct8

def WittSubspaceNs280 : Prop := ArtinGaloisStruct546 → PolynomialRingsStruct442 → ArtinGaloisStruct610 → WittSubspaceNs54 → MvpolyPolyStruct174 → FinPlaceLogHeightIdealNormStruct →
    InfPlaceIdealNormIdealStruct14

def IsArtinGaloisEqPred1978 : Prop := ArtinGaloisStruct546 → PolynomialRingsStruct442 → AbsStruct100

structure WittSubspaceNs958 : Prop where
  val_fld_1132 : PolynomialRingsStruct294
  MatrixLinearNs2090 : PolynomialRingsNs1664
  parameters : IsCoreArithmeticLePred478
  generate : Generate
  val_fld_2898 : IdealPrimeStruct72
  val_fld_510 : IdealPrimeStruct54
  val_fld_3652 : PolynomialRingsStruct448
  differentials : WittSubspaceNs30

structure WittSubspaceNs1034 : Prop where
  trdeg : PolynomialRingsStruct386
  centre : CoreArithmeticNs2600
  discrete : ArtinGaloisCoreNs
  core_arithmetic_eq_lem_3246 : IsArtinGaloisEqPred562
  matrix_linear_mem_of_val_lem : MatrixLinearNs2838
  finiteSupport : SuppStruct4
  restriction : MatrixLinearStruct12
  refine : CoreArithmeticNs154
  dependent : WittSubspaceStruct6
  val_fld_2896 : IsCoreArithmeticEqPred1896
  val_fld_3502 : IsArtinGaloisEqPred1588
  matrix_linear_eq_of_submodule_lem_42 : IsArtinGaloisEqPred682
  mvpolyPolyDef_1202 : IsMatrixLinearEqPred1808
  expand : IsCoeffIffPred
  chain : IsCoreArithmeticEqPred972
  polynomial_rings_eq_lem_4130 : IsArtinGaloisEqPred1154
  val_fld_2714 : IsArtinGaloisEqPred946
  order : IsArtinGaloisEqPred2138
  val_fld_1996 : IsArtinGaloisEqPred200
  val_fld_4340 : IsArtinGaloisEqPred856
  val_fld_2418 : PrimeStruct16
  val_fld_6606 : IsMvpolyPolyEqPred96
  val_fld_6322 : IsArtinGaloisEqPred1778
  val_fld_230 : PolynomialRingsStruct246
  baseField : IsArtinGaloisEqPred524
  val_fld_3050 : IsArtinGaloisEqPred1128
  artin_galois_eq_lem_3864 : IsArtinGaloisEqPred1676
  artin_galois_eq_lem_3644 : IsArtinGaloisEqPred1324
  artin_galois_eq_lem_9600 : IsArtinGaloisEqPred390
  artin_galois_eq_lem_8910 : IsArtinGaloisEqPred1002
  val_fld_2562 : IsIdealIffPred2
  wittSubspaceDef_616 : IsPolynomialRingsExistsPred88
  simple : IsArtinGaloisEqPred906
  val_fld_3566 : IsArtinGaloisEqPred500
  definition : MvpolyPolyCoeffStruct54
  val_fld_914 : IsArtinGaloisEqPred1434
  constants : WittSubspaceNs54
  absDef_104 : MvpolyPolyStruct174
  val_fld_2186 : FinPlaceLogHeightIdealNormStruct
  val_fld_204 : MvpolyPolyStruct348
  transfer : HeightTransfer
  val_fld_4092 : IsArtinGaloisEqPred36
  artin_galois_eq_lem_3504 : WittSubspaceNs280
  artin_galois_eq_lem_2300 : IsArtinGaloisEqPred1978

theorem artin_galois_prop_lem_2262 (h : IsCoreArithmeticLePred478) {L K : Type} [Field L] [CharZero L] [Field K] [Algebra L K]
    {X : ArtinGaloisNs80 L K} {n : ℕ} (hn : HasTrdeg L K n) (hX : IsArtinGaloisEqPred2 X) :
    IsIdealPrimeExistsPred22 (PolynomialRingsNs1372.empty X) n :=
  ⟨hn, hX, fun j => j.elim0, fun b q hq => (h L K X n b q hn hX hq).elim fun z hz =>
    ⟨z, fun j => j.elim0, hz, fun j => j.elim0, fun j => j.elim0⟩⟩

theorem abs_eq_lem_1048 {L K F : Type} [Field L] [Field K] [Algebra L K] [Field F] [Algebra F L] (X : ArtinGaloisNs80 L K) :
    {y : Fin (X.M + 1) → F | ArtinGaloisNs2166 (PolynomialRingsNs1372.empty X) ∅ y} =
      {y | IsArtinGaloisPropPred76 X (algebraMap F L ∘ y)} :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, fun j => j.elim0, fun j => j.elim0, fun _ _ j => j.elim0⟩⟩

theorem artin_galois_eq_lem_5962 (F : Type) [Field F] [NumberField F] : (⊤ : IntermediateField ℚ F).FG :=
  IntermediateField.fg_of_noetherian ⊤

theorem core_arithmetic_prop_lem_1368 (i : WittSubspaceNs958) (s : WittSubspaceNs1034) : ArtinGaloisStruct304 ∧ MvpolyPolyAbsStruct26 ∧ FinPlaceAbsStruct2 ∧ MvpolyPolyFinPlaceStruct4 ∧
    InfPlaceIdealNormIdealStruct14 ∧ ArtinGaloisStruct546 ∧ ArtinGaloisStruct636 ∧ AbsStruct100 ∧ ValStruct70 ∧ PolynomialRingsStruct442 := by
  have trdeg : PolynomialRingsStruct386 := s.trdeg
  have centre : CoreArithmeticNs2600 := s.centre
  have discrete : ArtinGaloisCoreNs := s.discrete
  have core_arithmetic_eq_lem_3246 : DivisorialModels := s.core_arithmetic_eq_lem_3246 i.MatrixLinearNs2090 i.val_fld_2898 discrete
  have matrix_linear_mem_of_val_lem : ValStruct42 := s.matrix_linear_mem_of_val_lem i.MatrixLinearNs2090 i.val_fld_510 i.val_fld_2898
  have finiteSupport : ValAbsStruct := s.finiteSupport discrete
  have restriction : MatrixLinearStruct12 := s.restriction
  have refine : CoreArithmeticNs154 := s.refine
  have dependent : WittSubspaceStruct6 := s.dependent
  have val_fld_2896 : IsCoreArithmeticExistsPred156 := s.val_fld_2896 i.MatrixLinearNs2090 i.val_fld_2898 dependent
  have val_fld_3502 : ValStruct68 := s.val_fld_3502 core_arithmetic_eq_lem_3246
  have matrix_linear_eq_of_submodule_lem_42 : PolynomialRingsStruct214 := s.matrix_linear_eq_of_submodule_lem_42 i.val_fld_1132 trdeg centre core_arithmetic_eq_lem_3246 finiteSupport restriction refine val_fld_2896
    val_fld_3502
  have mvpolyPolyDef_1202 : SchemesCurvesNs798 := s.mvpolyPolyDef_1202 i.differentials i.generate
  have expand : IsCoeffIffPred := s.expand
  have chain : Chain2 := s.chain i.differentials
  have polynomial_rings_eq_lem_4130 : PolynomialRingsStruct54 := s.polynomial_rings_eq_lem_4130 i.differentials
  have val_fld_2714 : SumProdStruct14 := s.val_fld_2714 i.differentials chain
  have order : Order := s.order dependent
  have val_fld_1996 : PrimeStruct26 := s.val_fld_1996 discrete
  have val_fld_4340 : IdealPrimeStruct70 := s.val_fld_4340 discrete matrix_linear_mem_of_val_lem mvpolyPolyDef_1202 expand val_fld_2714 order
    val_fld_1996
  have val_fld_2418 : PrimeStruct16 := s.val_fld_2418
  have val_fld_6606 : IsMvpolyPolyEqPred96 := s.val_fld_6606
  have val_fld_6322 : PolynomialRingsStruct256 := s.val_fld_6322 i.val_fld_3652 discrete chain val_fld_6606
  have val_fld_230 : PolynomialRingsStruct246 := s.val_fld_230
  have baseField : WittSubspaceStruct322 := s.baseField i.val_fld_3652 val_fld_230
  have val_fld_3050 : PolynomialRingsStruct428 := s.val_fld_3050 i.val_fld_1132 centre refine
  have artin_galois_eq_lem_3864 : PolynomialRingsStruct442 := s.artin_galois_eq_lem_3864 centre matrix_linear_eq_of_submodule_lem_42 val_fld_4340 val_fld_2418 val_fld_6322 baseField
  have artin_galois_eq_lem_3644 : ArtinGaloisStruct546 := s.artin_galois_eq_lem_3644 i.differentials i.val_fld_3652 matrix_linear_eq_of_submodule_lem_42 polynomial_rings_eq_lem_4130 val_fld_4340
    val_fld_6322 baseField artin_galois_eq_lem_3864
  have artin_galois_eq_lem_9600 : ArtinGaloisStruct636 := s.artin_galois_eq_lem_9600 i.val_fld_1132 i.parameters trdeg polynomial_rings_eq_lem_4130
    val_fld_6322 baseField val_fld_3050 artin_galois_eq_lem_3864 artin_galois_eq_lem_3644
  have artin_galois_eq_lem_8910 : ValStruct70 := s.artin_galois_eq_lem_8910 i.differentials discrete
  have val_fld_2562 : IsIdealIffPred2 := s.val_fld_2562
  have wittSubspaceDef_616 : IsPolynomialRingsExistsPred88 := s.wittSubspaceDef_616
  have simple : ConvexMeasureNs18 := s.simple i.parameters wittSubspaceDef_616
  have val_fld_3566 : MvpolyPolyStruct226 := s.val_fld_3566 mvpolyPolyDef_1202 val_fld_2562 wittSubspaceDef_616
  have definition : MvpolyPolyCoeffStruct54 := s.definition
  have val_fld_914 : ArtinGaloisStruct610 := s.val_fld_914 trdeg simple val_fld_3566 definition
  have constants : WittSubspaceNs54 := s.constants
  have absDef_104 : MvpolyPolyStruct174 := s.absDef_104
  have val_fld_2186 : FinPlaceLogHeightIdealNormStruct := s.val_fld_2186
  have val_fld_204 : MvpolyPolyStruct348 := s.val_fld_204
  have transfer : HeightTransfer := s.transfer
  have val_fld_4092 : MvpolyPolyAbsStruct8 := s.val_fld_4092 val_fld_914 constants absDef_104
  have artin_galois_eq_lem_3504 : InfPlaceIdealNormIdealStruct14 := s.artin_galois_eq_lem_3504 artin_galois_eq_lem_3644 artin_galois_eq_lem_3864 val_fld_914 constants absDef_104 val_fld_2186
  have artin_galois_eq_lem_2300 : AbsStruct100 := s.artin_galois_eq_lem_2300 artin_galois_eq_lem_3644 artin_galois_eq_lem_3864
  have submoduleDef_120 : MvpolyPolyFinPlaceStruct4 := by
    intro L K _ _ _ _ X Δ n E Y hΔ hE
    obtain ⟨-, p, -, hp, -⟩ := id hE
    obtain ⟨-, h₃⟩ := artin_galois_eq_lem_3644 L K X Δ n hΔ
    obtain ⟨m, τ, f, hf⟩ := (h₃ E p ⟨Y⟩ hp).1 hE
    obtain ⟨G, g, hG, h_step_hyp_59642, hfin⟩ :=
      val_fld_4092 L K X Δ p m E Y τ f hΔ.2.1 hp ((artin_galois_eq_lem_3864 L K X Δ n p m _ _ hΔ).1 hf)
    refine ⟨G, g, hG, h_step_hyp_59642, fun F _ _ _ S => ?_, hfin⟩
    obtain ⟨T, -, hT⟩ := val_fld_2186 F S
    exact (hfin F T (artin_galois_eq_lem_5962 F)).subset fun Q ⟨hQ, y, hy, h_step_hyp_55972⟩ => ⟨hQ, y, hT L K X Δ y hy, h_step_hyp_55972⟩
  have dense : FinPlaceAbsStruct2 := by
    intro L K _ _ _ _ X Δ n hΔ
    constructor
    · intro F _ _ _ S hd E _ hE
      obtain ⟨⟨Y⟩, p, hp0, hp, -⟩ := id hE
      obtain ⟨G, g, hG, h_step_hyp_59642, hfin, -⟩ := submoduleDef_120 L K X Δ n E Y hΔ hE
      exact val_fld_204 L K X E Y p g G F _ hp0 hp hG h_step_hyp_59642 (hfin F S) hd
    · intro F _ _ _ T hF hd E _ hE
      obtain ⟨⟨Y⟩, p, hp0, hp, -⟩ := id hE
      obtain ⟨G, g, hG, h_step_hyp_59642, -, hfin⟩ := submoduleDef_120 L K X Δ n E Y hΔ hE
      exact val_fld_204 L K X E Y p g G F _ hp0 hp hG h_step_hyp_59642 (hfin F T hF) hd
  refine ⟨?_, ?_, dense, submoduleDef_120, artin_galois_eq_lem_3504, artin_galois_eq_lem_3644, artin_galois_eq_lem_9600, artin_galois_eq_lem_2300, artin_galois_eq_lem_8910, artin_galois_eq_lem_3864⟩
  · intro L K _ _ _ _ X F _ _ _ hF hd E hc hE
    obtain ⟨X', hX', -⟩ := i.val_fld_1132 L K X
    obtain ⟨n, hn⟩ := trdeg L K ⟨X⟩
    obtain ⟨F', hF', hd'⟩ := transfer L K X X' F hF hd
    rw [← abs_eq_lem_1048] at hd'
    exact (dense L K X' _ n (artin_galois_prop_lem_2262 i.parameters hn hX')).2 F' ∅ hF' hd' E hc (val_fld_3050 L K X' E hE)
  · intro L K _ _ _ _ X E Y hX hE
    obtain ⟨n, hn⟩ := trdeg L K ⟨X⟩
    obtain ⟨G, g, hG, h_step_hyp_59642, -, hfin⟩ :=
      submoduleDef_120 L K X _ n E Y (artin_galois_prop_lem_2262 i.parameters hn hX) (val_fld_3050 L K X E hE)
    exact ⟨G, g, hG, h_step_hyp_59642, fun F _ _ _ hF => abs_eq_lem_1048 (F := F) X ▸ hfin F ∅ hF⟩

end Arithmetic2.ArtinGaloisNs2112
