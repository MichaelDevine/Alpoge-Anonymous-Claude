module
public import Proofs.PolynomialRings.AbelianHeightsTotDegLePart4
public import Proofs.MatrixLinear.AbelianHeightsDerivTotDegPart2
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearLePart3
public import Proofs.MatrixLinear.AbelianHeightsCoeffAbsLePart2
public import Proofs.PolynomialRings.AbelianHeightsWittSubspaceEq
public import Proofs.WittSubspace.AbelianHeightsAbsLe2180
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisMvpoly
public import Proofs.AbelianHeights.AbelianHeights440
public import Proofs.CombinatoricsGraph.AbelianHeightsLocalAbsLe2018
public import Proofs.WittSubspace.AbelianHeightsCardSuppLe
public import Proofs.WittSubspace.AbelianHeightsDiscrFinrankSqrtPart5
public import Proofs.WittSubspace.AbelianHeightsDiscrFinrankSqrt
public import Proofs.WittSubspace.AbelianHeightsIdealMemPadicPart3
public import Proofs.WittSubspace.AbelianHeightsInfPlaceInf
public import Proofs.AbelianHeights.AbsLe1892Part2
public import Proofs.WittSubspace.AbelianHeightsWittSubspaceEqPart6
public import Proofs.CombinatoricsGraph.AbelianHeightsProdMem118Part2
public import Proofs.CombinatoricsGraph.AbelianHeightsRationalLogHeightEq
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisEqPart7
public import Proofs.MatrixLinear.AbelianHeightsSizeMatrixLinear482
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraphNot
public import Proofs.AbelianHeights.AbelianHeightsLog
public import Proofs.ArtinGalois.AbelianHeightsLogHeightFinrankPart2
public import Proofs.AbelianHeights.PrimesLogHeightFinrank
public import Proofs.AbelianHeights.AbelianHeightsAbs
public import Proofs.AbelianHeights.LogHeightLogPart2
public import Proofs.ArtinGalois.AbelianHeightsLogHeightLog
public import Proofs.WittSubspace.AbelianHeightsLogHeightEqPart2
public import Proofs.WittSubspace.AbelianHeightsFinPlaceSumPart3
public import Proofs.AbelianHeights.AbelianHeightsLePart2
public import Proofs.MatrixLinear.AbelianHeightsCoreArithmeticEq
public import Proofs.WittSubspace.AbelianHeightsRelationsSuppEqMvpoly
public import Proofs.PolynomialRings.AbelianHeightsElementsPolynomialRings764
public import Proofs.WittSubspace.AbelianHeightsMainWittSubspaceEq
public import Proofs.WittSubspace.AbelianHeightsRootsCoeffNatDegPart2
public import Proofs.AbelianHeights.MvpolyPolyCoeff
public import Proofs.WittSubspace.AbelianHeightsWittSubspaceDvd
public import Proofs.ArtinGalois.AbelianHeightsClassArtinGaloisMem
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisEqPart9
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart42
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart14
public import Proofs.AbelianHeights.AbelianHeights150
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmetic1778

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

def coreArithmeticDef_132 (G : ℕ → ℕ) (s : ℕ) : ℕ := G (2 * s) + 1

def coreArithmeticDef_1836 (G : ℕ → ℕ) (s : ℕ) : ℕ := G (2 * s) + (G (2 * s) + 1) * s

def coreArithmeticDef_2232 (B G : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  polynomialRingsDef_1022 B (polynomialRingsDef_720 (coreArithmeticDef_132 G))
    (polynomialRingsDef_484 (coreArithmeticDef_132 G) (coreArithmeticDef_1836 G))
    (fun _ _ => 0) coreArithmeticDef_934 (fun _ => 0) coreArithmeticDef_1594

def coreArithmeticDef_2642 (B G G₁ G₂ : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  polynomialRingsDef_164 (polynomialRingsDef_1206 G₁ G₂ (coreArithmeticDef_132 G))
    (coreArithmeticDef_2232 B G)

def coreArithmeticDef_1796 (N _n a a' : ℕ) : ℕ :=
  coreArithmeticDef_2822 coreArithmeticDef_1778
    (WittSubspaceNs254.bound coreArithmeticDef_1348 coreArithmeticDef_1932
      coreArithmeticDef_2052 coreArithmeticDef_428 coreArithmeticDef_1812)
    (coreArithmeticDef_1106 coreArithmeticDef_894 coreArithmeticDef_266)
    (fun N => coreArithmeticDef_2794 (coreArithmeticDef_266 N) N) coreArithmeticDef_2686
    (fun N => coreArithmeticDef_2940 N (coreArithmeticDef_2462 N) (coreArithmeticDef_2264 N)
      (IsAbelianHeightsLePred48 N) (coreArithmeticDef_1812 N))
    (coreArithmeticDef_1972 coreArithmeticDef_266)
    (fun N => coreArithmeticDef_550 (N, coreArithmeticDef_266 N))
    (fun N _ => coreArithmeticDef_2022 coreArithmeticDef_266 N) coreArithmeticDef_206 N a a'

def coreArithmeticDef_1974 (B G G₁ G₂ : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  polynomialRingsDef_942 (coreArithmeticDef_2642 B G G₁ G₂) computableDef_36
    coreArithmeticDef_544 (fun _ _ => 0) (fun n => 2 * (n + 1)) coreArithmeticDef_1796
    coreArithmeticDef_1778

theorem core_arithmetic_eq_lem_17496 :
    IsFinrankEqZeroPred8 (fun n => 2 * (n + 1)) coreArithmeticDef_1796 :=
  abelian_heights_exists_lem_30 _ _ _ _ _ _ _ _ _ _ combinatorics_graph_eq_lem_794
    (abelian_heights_eq_lem_3074 _ _ _ _ _ finrank_le_lem_68
      card_le_lem_600 abelian_heights_eq_lem_1752
      witt_subspace_eq_lem_3148 witt_subspace_eq_lem_2736)
    (artin_galois_eq_lem_7178 _ _ combinatorics_graph_eq_lem_6096
      combinatorics_graph_eq_lem_4888)
    (abelian_heights_eq_lem_1096 _ combinatorics_graph_eq_lem_4888)
    (abs_eq_lem_928 _ _ _ _ _ _ witt_subspace_eq_lem_568
      witt_subspace_eq_lem_426 abelian_heights_eq_lem_2746 witt_subspace_eq_lem_3148
      witt_subspace_eq_lem_2736)
    (abelian_heights_eq_lem_1224 _ _ combinatorics_graph_eq_lem_6096
      combinatorics_graph_eq_lem_4888)
    (artin_galois_le_lem_378 _ combinatorics_graph_eq_lem_4888) witt_subspace_eq_lem_828
    (witt_subspace_eq_lem_712 _ combinatorics_graph_eq_lem_4888) witt_subspace_eq_lem_360
    artin_galois_ne_zero_lem_484

theorem core_arithmetic_prop_lem_866 {B G G₁ G₂ : ℕ → ℕ} (hB : Arithmetic2.IsCardLePred14 B)
    (hS : Arithmetic2.ArtinGaloisNs1256.MvpolyPolyCardStruct G) (h_step_hyp_4168 : Arithmetic2.ArtinGaloisNs1256.IsMvpolyPolyMatrixExistsPred G₂)
    (h_step_hyp_11906 : Arithmetic2.CurveReduction.EffectiveForm.IsArtinGaloisExistsPred468 G₁) :
    MvpolyPolyCoeffStruct48 (coreArithmeticDef_2642 B G G₁ G₂) := by
  have hM := polynomial_rings_eq_lem_1260 ideal_eq_zero_lem_38 G hS
  have matrix_eq_zero_lem_168 := matrix_linear_eq_lem_1694 _ _ hM
  have hL := matrix_linear_eq_lem_1460 B _ _ _ _ _ _ hB matrix_eq_zero_lem_168 matrix_linear_ne_zero_lem_190
  have hT := polynomial_rings_eq_lem_730 G₁ G₂ _ _ h_step_hyp_11906 matrix_linear_lt_lem_50 hM h_step_hyp_4168
  exact witt_subspace_ne_zero_lem_104 _ _ hT hL

theorem core_arithmetic_prop_lem_1784 {B G G₁ G₂ : ℕ → ℕ} (hB : Arithmetic2.IsCardLePred14 B)
    (hS : Arithmetic2.ArtinGaloisNs1256.MvpolyPolyCardStruct G) (h_step_hyp_4168 : Arithmetic2.ArtinGaloisNs1256.IsMvpolyPolyMatrixExistsPred G₂)
    (h_step_hyp_11906 : Arithmetic2.CurveReduction.EffectiveForm.IsArtinGaloisExistsPred468 G₁) :
    IsWittSubspaceLePred94 (coreArithmeticDef_1974 B G G₁ G₂) :=
  artin_galois_eq_lem_8018 _ _ _ _ _ _ _ (core_arithmetic_prop_lem_866 hB hS h_step_hyp_4168 h_step_hyp_11906)
    witt_subspace_iff_lem_82 polynomial_rings_eq_lem_5228 core_arithmetic_eq_lem_10452
    combinatorics_graph_le_lem_2736 witt_subspace_eq_lem_3142
    witt_subspace_eq_lem_580 witt_abs_eq_lem core_arithmetic_eq_lem_17496
    artin_galois_eq_lem_1478 combinatorics_graph_eq_lem_794

theorem core_arithmetic_prop_lem_3252 {B G G₁ G₂ G' M₀ : ℕ → ℕ} (hB : Arithmetic2.IsCardLePred14 B)
    (hS : Arithmetic2.ArtinGaloisNs1256.MvpolyPolyCardStruct G) (h_step_hyp_4168 : Arithmetic2.ArtinGaloisNs1256.IsMvpolyPolyMatrixExistsPred G₂)
    (h_step_hyp_11906 : Arithmetic2.CurveReduction.EffectiveForm.IsArtinGaloisExistsPred468 G₁) (hθ : IsPolynomialRingsExistsPred398 G' M₀) :
    IsAbelianHeightsLePred92 M₀ (polynomialRingsDef_734 G' coreArithmeticDef_232
      (coreArithmeticDef_1974 B G G₁ G₂)) :=
  abelian_heights_eq_lem_1300 _ _ _ _ hθ (core_arithmetic_prop_lem_1784 hB hS h_step_hyp_4168 h_step_hyp_11906)
    artin_galois_eq_lem_6196 artin_galois_eq_lem_2454

theorem core_arithmetic_prop_lem_2956 {B G G₁ G₂ G' M₀ M₂ : ℕ → ℕ} {M₁ : ℕ → ℕ → ℕ}
    {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hB : Arithmetic2.IsCardLePred14 B) (hS : Arithmetic2.ArtinGaloisNs1256.MvpolyPolyCardStruct G)
    (h_step_hyp_4168 : Arithmetic2.ArtinGaloisNs1256.IsMvpolyPolyMatrixExistsPred G₂) (h_step_hyp_11906 : Arithmetic2.CurveReduction.EffectiveForm.IsArtinGaloisExistsPred468 G₁)
    (hθ : IsPolynomialRingsExistsPred398 G' M₀) (h₁ : IsAbelianHeightsLePred86 M₁ C₁) (h₂ : IsWittSubspaceLePred126 M₂)
    (hd : IsMatrixExistsPred28) :
    IsLogHeightDiscrFinrankLePred2 (abelianHeightsDef_784 M₁ M₂ M₀)
      (abelianHeightsDef_794 C₁ (polynomialRingsDef_734 G' coreArithmeticDef_232
        (coreArithmeticDef_1974 B G G₁ G₂))) :=
  core_arithmetic_prop_lem_566 h₁ h₂ (core_arithmetic_prop_lem_3252 hB hS h_step_hyp_4168 h_step_hyp_11906 hθ) hd

theorem core_arithmetic_eq_of_computable_lem_62 {G F : ℕ → ℕ} {C : ℕ → ℕ → ℕ → ℕ} (hG : Computable G)
    (hF : Computable F) (hC : Computable fun x : ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2) :
    Computable fun x : ℕ × ℕ × ℕ × ℕ => polynomialRingsDef_734 G F C x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold polynomialRingsDef_734
  have add := Primrec.nat_add.to_comp
  have mul := Primrec.nat_mul.to_comp
  have hg : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hn : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
  have hM : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hd : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have h_finrank_le_hyp_18 : Computable fun x : ℕ × ℕ × ℕ × ℕ => G (x.1 + x.2.2.1) := hG.comp (add.comp hg hM)
  have hN : Computable fun x : ℕ × ℕ × ℕ × ℕ =>
      G (x.1 + x.2.2.1) + x.1 + x.1 * G (x.1 + x.2.2.1) + 1 :=
    add.comp (add.comp (add.comp h_finrank_le_hyp_18 hg) (mul.comp hg h_finrank_le_hyp_18)) (Computable.const 1)
  have hD : Computable fun x : ℕ × ℕ × ℕ × ℕ => F (G (x.1 + x.2.2.1)) * x.2.2.2 :=
    mul.comp (hF.comp h_finrank_le_hyp_18) hd
  have h_eq_hyp_6460 : Computable fun x : ℕ × ℕ × ℕ × ℕ =>
      C (G (x.1 + x.2.2.1) + x.1 + x.1 * G (x.1 + x.2.2.1) + 1)
        (F (G (x.1 + x.2.2.1)) * x.2.2.2) x.2.1 :=
    hC.comp (Computable.pair hN (Computable.pair hD hn))
  exact mul.comp hd h_eq_hyp_6460

theorem core_arithmetic_prop_of_computable_lem_42 (B : ℕ → ℕ) (hB : Computable B) (hC : Arithmetic2.IsCardLePred14 B)
    {G' M₀ : ℕ → ℕ} (h_computable_hyp_64 : Computable G') (h_computable_hyp_78 : Computable M₀) (hθ : IsPolynomialRingsExistsPred398 G' M₀)
    {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ : ℕ → ℕ} (h_computable_hyp_86 : Computable₂ M₁)
    (h_computable_hyp_20 : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (h_computable_hyp_60 : Computable M₂) (h₁ : IsAbelianHeightsLePred86 M₁ C₁) (h₂ : IsWittSubspaceLePred126 M₂)
    (hd : IsMatrixExistsPred28) : IsComputableExistsPred2 := by
  obtain ⟨C, mvpoly_poly_coeff_le_lem_92, hS⟩ := core_arithmetic_prop_of_computable_lem_6 B hB hC
  obtain ⟨F, cF, hF⟩ := artin_galois_eq_lem_2746
  have h₈ := abelian_heights_eq_lem_1300 G' M₀ F C hθ hS hF artin_galois_eq_lem_2454
  exact abelian_heights_prop_of_computable_lem h_computable_hyp_86 h_computable_hyp_20 h_computable_hyp_60 h_computable_hyp_78 (core_arithmetic_eq_of_computable_lem_62 h_computable_hyp_64 cF mvpoly_poly_coeff_le_lem_92) h₁ h₂ h₈ hd

end Arithmetic2.AbelianHeights
