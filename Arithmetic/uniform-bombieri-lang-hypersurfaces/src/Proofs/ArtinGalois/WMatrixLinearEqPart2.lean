import Proofs.PolynomialRings.WArtinGaloisNs2734
import Proofs.MatrixLinear.ArtinGaloisNs1486Le4

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.ArtinGaloisNs1486.W
open MvPolynomial IntermediateField Set Module UniformBounds
open DynamicalSetting (ArtinGaloisStruct462)
theorem matrix_linear_eq_lem_3632 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (sum_iff_lem_44 : UniformBounds.MatrixLinearStruct144) (core_arithmetic_eq_lem_20596 : UniformBounds.IsArtinGaloisEqPred2246) (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8) (matrix_linear_eq_lem_7470 : UniformPoints2.IsPolynomialRingsNePred2) (artin_galois_eq_lem_5272 : UniformPoints2.W.IsPolynomialRingsEqPred48) : UniformPoints2.W.IsArtinGaloisIffPred76 := by
  obtain ⟨c, cc, h⟩ := artin_galois_eq_lem_5272
  refine ⟨c, fun s => UniformPoints2.W.AbelianHeightsNs314.mono (cc s), fun s k _ _ matrixMatrixDef_222 K _ _ ge n hn z D l u n0 f top ⟨P, P0, MatrixLinearNs1610, CoreArithmeticNs2170⟩ ⟨convexMeasureDef_642, u0, det_eq_lem_344, convex_measure_eq_lem_7024⟩ _ => ?_⟩
  have := submoduleDef_248 ArtinGaloisStruct462 k
  have : Countable ArtinGaloisStruct462 := PolynomialRingsNs1772.card_exists_lem_96 ℚ ArtinGaloisStruct462
  have : Countable k := by
    obtain ⟨T, hT⟩ := id matrixMatrixDef_222
    have := PolynomialRingsNs1772.mvpoly_poly_card_iff_lem_2 (F := ArtinGaloisStruct462) T.countable_toSet
    rw [hT] at this
    exact (topEquiv (F := ArtinGaloisStruct462) (E := k)).surjective.countable
  obtain ⟨e⟩ := PolynomialRingsNs1772.IsCoreArithmeticEqPred10 k
  let _ := e.toAlgebra
  obtain ⟨L, _, _, _, _, j, fr⟩ := sum_iff_lem_44.2 k K f.fg ℂ
  have top' := matrix_linear_eq_lem_2878 j fr.1 top
  obtain ⟨D', f', -⟩ := (matrixLinearDef_1116 ℂ L ((congrArg IntermediateField.FG top').mp (fg_adjoin_of_finite (finite_range _))) (Fin n) _ (MatrixLinearNs176.ArtinGaloisStruct2 fr.1 fr.2 f.tb)).1
  have up := fun (a : ℤ) m g => matrix_linear_prop_lem_1660 (m := m) (g := g) (j : K →+* L) (fun c => ⟨_, (j.commutes c).trans (IsScalarTower.algebraMap_apply k ℂ L c)⟩) f (MatrixLinearNs176.val_mem_lem j f.tb f.dual f'.dual) z a
  refine h s L (sum_iff_lem_44.1 k ℂ L K j f.fg ge fr).1 n hn (j ∘ z) D' l (j u) n0 f' top' ⟨map (algebraMap k ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap k ℂ).injective)).2 P0,
    (Finset.sup_mono (support_map_subset _ _)).trans MatrixLinearNs1610, ?_⟩ ⟨convexMeasureDef_642, (map_ne_zero j).2 u0, fun O d => ?_, fun b matrix_linear_eq_lem_4104 => ?_⟩ fun _ m m0 => ?_
  · rw [aeval_map_algebraMap]
    exact (comp_aeval_apply z j P).symm.trans (by rw [CoreArithmeticNs2170, map_zero])
  · exact (up (-1) l u (fun O d => (det_eq_lem_344 O d).mono (zpow_neg_one _).ge) O d).mono (zpow_neg_one _).le
  · rw [core_arithmetic_eq_lem_20596 k ℂ L K j ge fr (Fin n) _ D D' _ f f']
    exact (finrank_submodule_le_lem_2 j _ (matrix_linear_eq_lem_10882 k K f.fg (Fin n) _ D f _).1).trans (convex_measure_eq_lem_7024 b matrix_linear_eq_lem_4104)
  · obtain ⟨g, matrixLinearDef_936, hg⟩ := matrix_linear_eq_lem_7470 k K f.fg (Fin n) _ D f matrixMatrixDef_222 l convexMeasureDef_642 ((Submodule.ne_bot_iff _).2 ⟨u, submodule_iff_lem_30.2 fun O d => (det_eq_lem_344 O d).mono (inv_le_one_of_one_le₀ (artin_galois_le_lem_100 _ _)), u0⟩) m m0
    rw [Fintype.card_fin] at hg
    exact ⟨j g, (map_ne_zero j).2 matrixLinearDef_936, fun O d => (up (n + 1 : ℕ) m g (fun O d => (hg O d).mono
      ((pow_le_pow_left' (artin_galois_le_lem_3564 (range_comp_subset_range _ _)) _).trans (zpow_natCast _ _).ge)) O d).mono (zpow_natCast _ _).le⟩
end UniformPoints2.ArtinGaloisNs1486.W
