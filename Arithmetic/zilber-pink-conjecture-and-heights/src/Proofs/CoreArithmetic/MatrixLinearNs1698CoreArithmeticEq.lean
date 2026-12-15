import Proofs.MatrixLinear.ArtinGaloisNs1838MatrixLinearEq
import Proofs.MatrixLinear.CoreArithmeticInjNsMatrixLinearLe
import Proofs.MatrixLinear.MatrixLinearNs1698MatrixLinearEqPart2
import Proofs.ArtinGalois.MatrixLinearNs1698ArtinGaloisEq
import Proofs.CoreArithmetic.MatrixLinearNs1698CoreArithmeticEqPart2
import Proofs.CoreArithmetic.MatrixLinearNs1698CoreArithmeticEqPart5
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1698
open MatrixLinearNs2372 OptimalSubvarieties.MatrixLinearNs1842 OptimalSubvarieties.MatrixLinearNs748
theorem core_arithmetic_eq_lem_15008 (E : Ext) (h0 : CardStruct) (h1 : AbelianHeightsNs24) (matrix_linear_eventually_of_submodule_lem_4 : IsMatrixMemPred2) (nz : MatrixStruct54) : IsAbsExistsPred114 := CoreArithmeticInjNs.matrix_linear_eq_lem_12668 nz E h0 h1 matrix_linear_eventually_of_submodule_lem_4 (card_exists_lem_18 E.fr.val_fld_5668)
theorem core_arithmetic_eq_lem_8694 (E : Ext) (val_fld_3294 : IsMatrixLinearIffPred28) (val_fld_146 : IsMatrixLinearIffPred48) (g2 : IsComplexAnalyticExistsPred44) (h0 : CardStruct) (h1 : AbelianHeightsNs24) (matrix_linear_eventually_of_submodule_lem_4 : IsMatrixMemPred2) (nz : MatrixStruct54) : IsFinrankExistsPred56 :=
  have core_arithmetic_eq_lem_10620 := core_arithmetic_eq_lem_508 E val_fld_146 core_arithmetic_eq_lem_22042 matrix_linear_iff_lem_274
  matrix_linear_eq_lem_7396 E g2 h0 (matrix_linear_eq_lem_2668 E val_fld_146 (matrix_linear_eq_lem_1328 core_arithmetic_eq_lem_6244 E)) (matrix_linear_eq_lem_1878 E finrank_exists_lem_8 (card_exists_lem_18 E.fr.val_fld_5668) (matrix_linear_eq_lem_1442 core_arithmetic_eq_lem_6244 E) (CoreArithmeticInjNs.core_arithmetic_eq_lem_5288 E)) core_arithmetic_eq_lem_10620
    (matrix_linear_eq_lem_9922 val_fld_3294 val_fld_146 E card_le_lem_1138 core_arithmetic_eq_lem_10620) (CoreArithmeticInjNs.matrix_linear_lt_lem_254 E h0 h1 matrix_linear_eventually_of_submodule_lem_4) (AbelianHeightsNs384.matrix_linear_eq_lem_3340 E h0 h1 finrank_exists_lem_8 core_arithmetic_eq_lem_10620 (core_arithmetic_eq_lem_15008 E h0 h1 matrix_linear_eventually_of_submodule_lem_4 nz))
    (matrix_linear_eq_lem_5356 E val_fld_3294 val_fld_146 matrix_linear_iff_lem_274 core_arithmetic_eq_lem_10620)
theorem core_arithmetic_prop_lem_3310 (E : Ext) (h0 : CardStruct) (wt : CoreArithmeticNs3752) (ackermannBound : IsValNeZeroPred12) (val_fld_146 : IsMatrixLinearIffPred48) (rc : IsArtinGaloisLePred60) (matrix_linear_exists_lem_470 : IsArtinGaloisExistsPred204) (d1 : IsArtinGaloisExistsPred54) (d2 : IsFinrankExistsPred56)
    {j : ℕ} (hj : j ≤ 55) (lw : ∀ g M, ArtinGaloisNs298.ConvexMeasureSitesNs 8 g M → Lw g M)
    (polynomial_rings_iff_lem_290 : ∀ g M, ArtinGaloisNs298.ConvexMeasureSitesNs 8 g M → ∀ r R, ArtinGaloisNs298.CombinatoricsGraphNs938 g r M R → MatrixLinearNs952 g r M (CoreArithmeticNs1418.E j R)) : ArtinGaloisNs298.IsWittSubspaceExistsPred94 := by
  intro g M lv r R scheme_eq_lem_284
  have hM : M ≤ R := (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 95 M).trans scheme_eq_lem_284.1
  have hR : CoreArithmeticNs1418.ContainsSpecialLinear R := le_trans (Nat.le_add_left _ g) ((CoreArithmeticNs1418.core_arithmetic_le_lem_4468 8 _).trans ((Nat.self_le_factorial _).trans
    ((Nat.le_of_dvd lv.1 lv.2).trans hM)))
  have hg : g ≤ R := (Nat.le_add_right g r).trans scheme_eq_lem_284.2
  have la : ∀ a ≤ g, ArtinGaloisNs298.ConvexMeasureSitesNs 8 a M := fun a ha =>
    ⟨lv.1, (Nat.factorial_dvd_factorial (CoreArithmeticNs1418.matrix_linear_le_lem_1746 8 (Nat.add_le_add_right ha _))).trans lv.2⟩
  obtain ⟨c, complexAnalyticDef_134, h⟩ := artin_galois_le_lem_2716 E h0 wt ackermannBound val_fld_146 rc matrix_linear_exists_lem_470 d1 d2 (hR.E 55) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ ((Nat.le_add_left r g).trans scheme_eq_lem_284.2))
    (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ hM) g (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ hg) fun a ha => ⟨lw a M (la a ha), fun m n R₀ x y => polynomial_rings_iff_lem_290 a M (la a ha) r R
      ⟨scheme_eq_lem_284.1, (Nat.add_le_add_right ha r).trans scheme_eq_lem_284.2⟩ m n R₀ x ((CoreArithmeticNs1418.core_arithmetic_le_lem_5820 hj R).trans y)⟩
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at complexAnalyticDef_134 h
  have b : CoreArithmeticNs1418.absDef_436 (198 * (g + 1)) (CoreArithmeticNs1418.E (71 + 55) R) ≤ CoreArithmeticNs1418.E 128 R := by
    have := CoreArithmeticNs1418.abs_le_lem_10 (n := 2 * (g + 1)) (hR.E 126) (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 125) hR (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34)))
    rwa [CoreArithmeticNs1418.abs_le_lem_1444, ← mul_assoc] at this
  refine ⟨c, CoreArithmeticNs1418.up (complexAnalyticDef_134.trans b), fun A A2 R' l1 sqrtNormIntegralDef 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  obtain ⟨B, core_arithmetic_le_lem_3520, h⟩ := h A A2
  obtain ⟨r1, r2⟩ := h 𝔲 T T' k y y' hu hT hT'
  refine ⟨r1.imp_left fun w => combinatorics_graph_le_lem_994 w (fun _ x => ⟨x, trivial⟩) le_rfl,
    r2.imp (fun w => combinatorics_graph_le_lem_994 w (fun _ x => ⟨x.1, trivial, x.2⟩) le_rfl) fun w => artin_galois_eq_lem_10584 w (core_arithmetic_le_lem_3520.trans ?_)⟩
  have x1 := b.trans (CoreArithmeticNs1418.matrix_linear_le_lem_1746 128 l1)
  have core_arithmetic_le_lem_5742 := Nat.ceil_le.2 sqrtNormIntegralDef
  have := CoreArithmeticNs1418.matrix_linear_le_lem_1746 31 (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 128) (hR.mono l1) ((CoreArithmeticNs1418.Le.coreArithmeticDef_56 x1).add (CoreArithmeticNs1418.Le.submoduleDef_8 core_arithmetic_le_lem_5742)))
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at this
  exact CoreArithmeticNs1418.up this
end OptimalSubvarieties.MatrixLinearNs1698
