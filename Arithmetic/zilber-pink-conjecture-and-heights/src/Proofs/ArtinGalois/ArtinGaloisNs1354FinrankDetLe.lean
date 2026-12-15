import Proofs.ArtinGalois.ArtinGaloisNs1354MatrixLinearEq
import Proofs.ArtinGalois.ArtinGaloisNs3056FinrankExistsPrime

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1292.ArtinGaloisNs1354
open PureShimura PureShimura.L Matrix PolynomialRingsNs274 IntermediateField Module
open PureShimura.Top.U hiding CoreArithmeticNs3798
open PureShimura.W (coreArithmeticDef_224 IsPolynomialRingsNeZeroPred)
variable {F G : Sc} {R n m : ℕ} {D H : PolynomialRingsNs280}

theorem finrank_det_le_of_submodule_matrix_lem (h : ArtinGaloisNs3068 F G) (core_arithmetic_le_lem_6338 : PureShimura.F.MatrixLinearNs992) (val_fld_3346 : PureShimura.F.PolynomialRingsNs1912) (sp : MatrixLinearNs806.IsMvpolyPolyExistsPred266) (li : SumStruct4 F) (matrixLinearDef_1370 : CoreArithmeticNs3092 F) (matrix_linear_iff_lem_120 : IsNcardAbsLePred14 F) (sub : IsMatrixExistsPred66 F) :
    IsMatrixLinearExistsPred206 G := fun D c 𝔱 U R b r => by
  have g := h.1
  have s := (artin_galois_iff_lem_370.1 b.1).1.mono (witt_subspace_le_of_fin_place_ideal_lem_2 g R)
  have u := (matrix_linear_iff_lem_120.1 D c 𝔱 R b).1 U r
  obtain ⟨H, φ, inj, hom, la, z⟩ := Top.MatrixLinearNs2288.artin_galois_eq_lem_9060 core_arithmetic_le_lem_6338 sp r.1.1 ((val_fld_3346 D U c).2 r.1).2.1
  have iq := Top.MatrixLinearNs2288.matrix_linear_eq_zero_of_inj_lem_4 inj
  have e : U = LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin := (Top.MatrixLinearNs2288.matrix_linear_eq_lem_5110 la).trans (Submodule.map_top _)
  have hq := Top.MatrixLinearNs2288.matrix_linear_eq_lem_1280 hom ℚ
  rw [← Top.MatrixLinearNs2288.submodule_matrix_iff_lem_26] at z
  obtain ⟨H', β, β', ψ, mvpoly_poly_eq_lem_1986, -, -, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500, val_fld_2352, h_eq_hyp_6982⟩ := sub D H _ (φ.map Int.cast) c s (artinGaloisDef_56 iq) hq (e ▸ u) (b.2.2.2.mono (witt_subspace_le_of_fin_place_ideal_lem_2 g R)) z
  rw [← e] at h_eq_hyp_6982
  have i : Function.Injective (ψ.map (Int.cast : ℤ → ℚ)).mulVec := fun x y q => by
    rw [val_fld_2352, ← mulVec_mulVec, ← mulVec_mulVec] at q
    simpa [polynomial_rings_eq_lem_3516] using congrArg (β' *ᵥ ·) (LinearMap.ker_eq_bot.1 iq q)
  have w : ψ.map (Int.cast : ℤ → ℝ) = submoduleMatrixMatrixDef_2 (φ.map Int.cast) * submoduleMatrixMatrixDef_2 β := by rw [← matrix_eq_lem_2850, ← val_fld_2352]; exact (Top.MatrixLinearNs2288.submodule_matrix_iff_lem_26 ψ).symm
  have Λ := MatrixLinearNs832.MatrixLinearNs1446.artin_galois_prop_of_inj_lem_40 core_arithmetic_le_lem_6338 val_fld_3346 sp b.2.1 r (φ := ψ) (fun x y q => MatrixLinearNs806.matrix_inj_eq_lem_4 (i ((MatrixLinearNs806.matrix_linear_eq_of_matrix_lem_974 ψ x).symm.trans
      ((congrArg submoduleDef_248 q).trans (MatrixLinearNs806.matrix_linear_eq_of_matrix_lem_974 ψ y))))) (fun x => Matrix.map_injective (Int.castRingHom ℚ).injective_int (by
    have a := fun {n} (L : MatrixMatrixSumStruct n) x => show (ad L ℤ x).map (Int.castRingHom ℚ) = ad L ℚ _ from MatrixLinearNs1124.matrix_sum_eq_lem_132 (c := L.c) _ x
    simp only [Matrix.map_mul, a, matrix_linear_eq_lem_120]
    rw [show ψ.map (Int.castRingHom ℚ) = _ from val_fld_2352, Matrix.mul_assoc, mvpoly_poly_eq_lem_1986.2.2.1, ← Matrix.mul_assoc, hq, mulVec_mulVec, Matrix.mul_assoc]))
    h_eq_hyp_6982 (by rw [w, ← mulVec_mulVec, ← Matrix.mul_assoc, show submoduleMatrixMatrixDef_2 β *ᵥ _ = _ from polynomial_rings_exists_lem_690]; exact (congrArg (· * submoduleMatrixMatrixDef_2 β) z).trans (Matrix.zero_mul _))
  obtain ⟨s1, s2⟩ := artin_galois_iff_lem_370.1 core_arithmetic_le_lem_4402
  refine ⟨H', _, ψ, _, Λ, artin_galois_eq_lem_10188 (h.mvpoly_poly_tot_deg_ne_zero_lem R 2) core_arithmetic_le_lem_4402, WittSubspaceNs628.mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 3) fun x q => ?_, val_fld_2500.mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 2), fun k => polynomial_rings_le_lem_1476 (artin_galois_eq_lem_6822 g (abs_lt_lem_418 g s1.1)
    (b.2.2.2.mono (up g R 0 3) k) (matrix_card_le_lem_38 g s1.1 ((Fintype.card_fin _).trans_le s1.2.1) (val_fld_2500.map (Int.castRingHom ℝ)) s2 k)) (h.mvpoly_poly_tot_deg_ne_zero_lem R 4)⟩
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := (Submodule.span_le (p := Submodule.map (ψ.map (Int.cast : ℤ → ℚ)).mulVecLin (Submodule.span ℚ
    {x ∈ 𝔱.comap (ψ.map (Int.cast : ℤ → ℚ)).mulVecLin | LinearRecurrenceNs128 (F (F (F R))) x}))).2 (fun v a => by
      obtain ⟨y, core_arithmetic_le_lem_1694, rfl⟩ := Λ.tor.ge a.1
      exact ⟨y, Submodule.subset_span ⟨core_arithmetic_le_lem_1694, cont_eq_zero_lem li s1.1 s1.2.1 i (val_fld_2500.map (Int.castRingHom ℚ)) a.2⟩, rfl⟩)
    (((matrixLinearDef_1370 D _ U 𝔱 s).2.2.2 u).1 (b.2.2.1.mono (witt_subspace_le_of_fin_place_ideal_lem_2 g R)) (Λ.tor.le ⟨x, q, rfl⟩))
  exact i y2 ▸ core_arithmetic_le_lem_1694

end PureShimuraBounds.MatrixLinearNs1292.ArtinGaloisNs1354
