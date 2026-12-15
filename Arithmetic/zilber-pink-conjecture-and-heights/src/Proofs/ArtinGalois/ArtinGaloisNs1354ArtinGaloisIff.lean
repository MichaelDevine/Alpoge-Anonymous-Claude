import Proofs.ArtinGalois.ArtinGaloisNs1354MatrixLinearEq
import Proofs.MatrixLinear.ArtinGaloisNs1354CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1292.ArtinGaloisNs1354
open PureShimura PureShimura.L Matrix PolynomialRingsNs274 IntermediateField Module
open PureShimura.Top.U hiding CoreArithmeticNs3798
open PureShimura.W (coreArithmeticDef_224 IsPolynomialRingsNeZeroPred)
variable {F G : Sc} {R n m : ℕ} {D H : PolynomialRingsNs280}

theorem artin_galois_iff_lem_716 (g : PolynomialRingsNs712 F) (li : SumStruct4 F) (matrixLinearDef_1370 : CoreArithmeticNs3092 F) (sub : IsMatrixExistsPred66 F) (d : ArtinGaloisNs818 D R) {ι π} (s : Top.U.CoreArithmeticNs3798 D.L H.L ι π) (e : submoduleMatrixMatrixDef_2 π *ᵥ D.y₀ = H.y₀) :
    ∃ (H' : PolynomialRingsNs280) (ι' : _) (π' : _), Top.U.CoreArithmeticNs3798 D.L H'.L ι' π' ∧ submoduleMatrixMatrixDef_2 π' *ᵥ D.y₀ = H'.y₀ ∧ (ArtinGaloisNs818 H' (F^[6] R) ∧ MatrixLinearNs1734 (F^[6] R) π' ∧ MatrixLinearNs1734 (F^[6] R) ι') ∧
      ∀ x, π' *ᵥ x = 0 ↔ π *ᵥ x = 0 := by
  obtain ⟨d1, d2⟩ := artin_galois_iff_lem_370.1 d
  obtain ⟨H', β, β', ψ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500, val_fld_2352, h_eq_hyp_6982, -⟩ := sub D H _ ι D.y₀ (d1.mono (witt_subspace_le_of_fin_place_ideal_lem_2 g R))
    (artinGaloisDef_56 (LinearMap.ker_eq_bot.2 (Function.LeftInverse.injective s.coreArithmeticDef_34))) s.logHeightFinrankDef_2 ((matrixLinearDef_1370 D R _ ⊥ d1).2.1 (by
      rintro x _ ⟨y, rfl⟩; exact ⟨ad H.L ℚ (π *ᵥ x) *ᵥ y, by simp only [mulVecLin_apply, mulVec_mulVec, s.polynomial_rings_eq_lem_3548]⟩))
    (d2.mono (witt_subspace_le_of_fin_place_ideal_lem_2 g R)) (((s.matrix_det_eq_lem_2 ℝ).polynomial_rings_eq_lem_3548 _).trans (by
      rw [mulVec_sub, show mvpolyPolyMvpolyDef_106 ℝ π *ᵥ coreArithmeticDef_224 ι _ = _ from (s.matrix_det_eq_lem_2 ℝ).coreArithmeticDef_34 _, show mvpolyPolyMvpolyDef_106 ℝ π *ᵥ _ = _ from e, sub_self, sum_eq_zero_lem_176, Matrix.mul_zero]))
  have t : Top.U.CoreArithmeticNs3798 D.L H'.L (ι * β) (β' * π) := ⟨by rw [Matrix.mul_assoc, ← Matrix.mul_assoc π, s.one, Matrix.one_mul, polynomial_rings_exists_lem_690], fun a => by
    rw [← mulVec_mulVec, s.inc, Matrix.mul_assoc ι β, mvpoly_poly_eq_lem_1986.2.2.1, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc β,
      polynomial_rings_eq_lem_3516, Matrix.one_mul], fun a => by rw [Matrix.mul_assoc, s.matrix_linear_iff_of_submodule_lem_24, ← Matrix.mul_assoc, polynomial_rings_eq_lem_4406.2.2.1, mulVec_mulVec, Matrix.mul_assoc]⟩
  have q : CoreArithmeticNs3798 (F (F R)) (ι * β) := h_eq_hyp_6982 ▸ val_fld_2352.map (Int.castRingHom ℚ)
  have u := (artin_galois_iff_lem_370.1 val_fld_2500).1
  refine ⟨H', _, _, t, by rw [matrix_eq_lem_2850, ← mulVec_mulVec, e, ← core_arithmetic_le_lem_4402, coreArithmeticDef_224, mulVec_mulVec]; exact (congrArg (· *ᵥ _) ((matrix_eq_lem_2850 _ _).symm.trans
    ((congrArg submoduleMatrixMatrixDef_2 polynomial_rings_exists_lem_690).trans matrix_eq_lem_870))).trans (one_mulVec _), ⟨artin_galois_eq_lem_10188 (up g R 2 6) val_fld_2500, fun i j => cont_eq_zero_lem li (artin_galois_le_lem_900 g d.1 5) (u.2.1.trans (up g R 2 5))
      (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_14 H'.mem).isUnit)) ((artin_galois_eq_lem_10506 g u).mono (up g R 4 5))
      (x := (β' * π)ᵀ j) (fun k => ?_) i, q.mono (up g R 2 6)⟩, fun x => ⟨fun a => ?_, fun a => by rw [← mulVec_mulVec, a, mulVec_zero]⟩⟩
  · have := coeff_exists_lem_14 g u.1 (((Fintype.card_fin _).trans_le d1.2.1).trans (up g R 0 2)) (M := (ι * β)ᵀ) (fun a b => q b a) (artin_galois_eq_lem_10506 g d1)
    rw [t.coreArithmeticDef_26] at this
    exact polynomial_rings_le_lem_1476 (this k j) (up g R 3 5)
  · rw [← Matrix.one_mul π, ← polynomial_rings_eq_lem_3516, Matrix.mul_assoc, ← mulVec_mulVec, a, mulVec_zero]
theorem artin_galois_eq_lem_3844 (h : ArtinGaloisNs3068 F G) (li : SumStruct4 F) (matrixLinearDef_1370 : CoreArithmeticNs3092 F) (sub : IsMatrixExistsPred66 F) : IsMatrixSumExistsPred8 G := fun _ R d =>
  let ⟨m, l, E, π, ι, a, b⟩ := sum_exists_lem_242 _ fun _ _ _ => artin_galois_iff_lem_716 h.1 li matrixLinearDef_1370 sub d
  ⟨m, l, E, π, ι, fun j => ⟨artin_galois_eq_lem_10188 (h.mvpoly_poly_tot_deg_ne_zero_lem R 6) (a j).1.1, (a j).2.1, CoreArithmeticNs3798.mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 6) (a j).1.2.1, CoreArithmeticNs3798.mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 6) (a j).1.2.2, (a j).2.2⟩, b⟩

end PureShimuraBounds.MatrixLinearNs1292.ArtinGaloisNs1354
