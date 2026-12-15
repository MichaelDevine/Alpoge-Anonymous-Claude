import Proofs.PolynomialRings.CoreArithmeticNs1970PolynomialRingsExists
import Proofs.AbelianHeights.AbelianHeightsNs458AbelianHeightsNe
import Proofs.MatrixLinear.MatrixLinearNs2398MatrixLinearExists
set_option autoImplicit false

attribute [local irreducible] PolynomialRingsNs1172.absDef_436

namespace MatrixLinearNs2554.AbelianHeightsNs458
end MatrixLinearNs2554.AbelianHeightsNs458
namespace CoreArithmeticNs1970.AbelianHeightsNs458
open MatrixLinearNs2554 MatrixLinearNs2554.AbelianHeightsNs458
variable [MatrixLinearNs16]
open MvPolynomial Height Matrix
open PolynomialRingsNs (ArtinGaloisStruct462)
noncomputable section

theorem artin_galois_eq_zero_of_mvpoly_poly_lem_26 {M : ℕ} (I : Ideal (MvPolynomial (Fin (M + 1)) ArtinGaloisStruct462)) (hI : ArtinGaloisNs3042.Hom I)
    (x : Fin (M + 1) → ArtinGaloisStruct462) (t : ArtinGaloisStruct462) (h : I ≤ ArtinGaloisNs3042.polyIdealPrimeDef ArtinGaloisStruct462 x) : I ≤ ArtinGaloisNs3042.polyIdealPrimeDef ArtinGaloisStruct462 (t • x) := by
  intro P hP
  have key : ∀ m, aeval (t • x) (homogeneousComponent m P) = 0 := fun m => by
    rw [PolynomialRingsNs.matrix_linear_eq_lem_5798 (homogeneousComponent_isHomogeneous m P)]
    have := h (hI P hP m)
    simp only [ArtinGaloisNs3042.polyIdealPrimeDef, RingHom.mem_ker] at this
    rw [this, mul_zero]
  simp only [ArtinGaloisNs3042.polyIdealPrimeDef, RingHom.mem_ker]
  rw [← sum_homogeneousComponent P, map_sum]
  exact Finset.sum_eq_zero fun m _ => key m

theorem abelian_heights_eq_lem {M : ℕ} (r : Fin (M + 1) → PolynomialRingsStruct12) (j : Fin (M + 1)) :
    CoreArithmeticNs1970.M.CoreArithmeticNs3500 (ArtinGaloisNs2890.logHeightFinrankDef_2 r) (fun i => r i / r j) := fun i => log_height_le_lem_26 r i j

theorem abelian_heights_eq_lem_6 {ι : Type} {U V : ℝ} {q : ι → PolynomialRingsStruct12} (h : CoreArithmeticNs1970.M.CoreArithmeticNs3500 U q) (hUV : U ≤ V) : CoreArithmeticNs1970.M.CoreArithmeticNs3500 V q := by
  intro i
  exact (h i).trans hUV

theorem IsConvexMeasureExistsPred2 : CoreArithmeticNs1970.M.ArtinGaloisNs26 := by
  intro M κ δ D k G h_step_hyp_7150 h_step_hyp_8276 U polynomial_rings_le_of_mvpoly_poly_lem_152 H hH
  have := h_step_hyp_7150.le
  have := D.two
  obtain ⟨x, hxP, hxH⟩ := h_step_hyp_7150.dense H hH
  obtain ⟨-, e, -, he⟩ := hH
  obtain ⟨c, h_step_hyp_54798⟩ := h_step_hyp_7150.next (l := 1) (D.norm_sum_le_lem (by omega) hxP)
  have hxU := polynomial_rings_le_of_mvpoly_poly_lem_152 x (D.norm_sum_le_lem (by omega) hxP)
  have hyU := polynomial_rings_le_of_mvpoly_poly_lem_152 _ h_step_hyp_54798
  rw [Matrix.one_mulVec] at hxU hyU
  obtain ⟨hx0, hxI, hxq, -⟩ := hxP
  obtain ⟨hy0, -, polynomial_rings_eq_lem_3176, -⟩ := h_step_hyp_54798
  choose q hq using hxq
  choose q' hq' using polynomial_rings_eq_lem_3176
  have ex : x = algebraMap PolynomialRingsStruct12 ArtinGaloisStruct462 ∘ q := funext hq
  have mvpolyPolyMvpolyDef_202 : c • MatrixLinearNs2160.matrix_linear_exists_lem_20 D.F x = algebraMap PolynomialRingsStruct12 ArtinGaloisStruct462 ∘ q' := funext hq'
  rw [ex, PolynomialRingsNs1172.C.MatrixLinearNs2398.matrix_linear_exists_lem_724] at hxU
  rw [mvpolyPolyMvpolyDef_202, PolynomialRingsNs1172.C.MatrixLinearNs2398.matrix_linear_exists_lem_724] at hyU
  obtain ⟨m, hm⟩ : ∃ m, q m ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx0 (funext fun i => (hq i).trans (by simp [h i]))
  obtain ⟨m', hm'⟩ : ∃ m, q' m ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy0 (funext fun i => (hq' i).trans (by simp [h i]))
  have hc0 : c ≠ 0 := by rintro rfl; exact hy0 (zero_smul _ _)
  have hm0 : ((q m : PolynomialRingsStruct12) : ArtinGaloisStruct462) ≠ 0 := abelian_heights_ne_zero_lem_392 hm
  have h_ne_zero_hyp_2012 : ((q' m' : PolynomialRingsStruct12) : ArtinGaloisStruct462) ≠ 0 := abelian_heights_ne_zero_lem_392 hm'
  have matrix_linear_exists_lem_1318 : ((q m : PolynomialRingsStruct12) : ArtinGaloisStruct462)⁻¹ ≠ 0 := inv_ne_zero hm0
  have complexAnalyticDef_58 : (fun i => ((q i / q m : PolynomialRingsStruct12) : ArtinGaloisStruct462)) = ((q m : PolynomialRingsStruct12) : ArtinGaloisStruct462)⁻¹ • x := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, hq i, abelian_heights_ne_zero_lem_374, div_eq_inv_mul]
  refine ⟨fun i => ((q i / q m : PolynomialRingsStruct12) : ArtinGaloisStruct462), ?_, ?_⟩
  · simp only [Set.mem_setOf_eq]
    refine ⟨by rw [complexAnalyticDef_58]; exact artin_galois_eq_zero_of_mvpoly_poly_lem_26 D.I D.hom x _ hxI, fun i => q i / q m, fun i => q' i / q' m',
      c * (((q m : PolynomialRingsStruct12) : ArtinGaloisStruct462)⁻¹ ^ δ)⁻¹ * ((q' m' : PolynomialRingsStruct12) : ArtinGaloisStruct462)⁻¹,
      abelian_heights_eq_lem_6 (abelian_heights_eq_lem q m) hxU, abelian_heights_eq_lem_6 (abelian_heights_eq_lem q' m') hyU,
      mul_ne_zero (mul_ne_zero hc0 (inv_ne_zero (pow_ne_zero _ matrix_linear_exists_lem_1318))) (inv_ne_zero h_ne_zero_hyp_2012), rfl, ?_⟩
    funext j
    dsimp only
    have happ : MatrixLinearNs2160.matrix_linear_exists_lem_20 D.F (((q m : PolynomialRingsStruct12) : ArtinGaloisStruct462)⁻¹ • x) j =
        ((q m : PolynomialRingsStruct12) : ArtinGaloisStruct462)⁻¹ ^ δ * MatrixLinearNs2160.matrix_linear_exists_lem_20 D.F x j := PolynomialRingsNs.matrix_linear_eq_lem_5798 (D.artin_galois_eq_lem_1890 j) _ x
    have h_step_hyp_59288 : c * MatrixLinearNs2160.matrix_linear_exists_lem_20 D.F x j = ((q' j : PolynomialRingsStruct12) : ArtinGaloisStruct462) := hq' j
    have htd : ((q m : PolynomialRingsStruct12) : ArtinGaloisStruct462)⁻¹ ^ δ ≠ 0 := pow_ne_zero _ matrix_linear_exists_lem_1318
    rw [complexAnalyticDef_58, Pi.smul_apply, smul_eq_mul, happ, abelian_heights_ne_zero_lem_374, div_eq_mul_inv, ← h_step_hyp_59288]
    rw [show c * (((q m : PolynomialRingsStruct12) : ArtinGaloisStruct462)⁻¹ ^ δ)⁻¹ * ((q' m' : PolynomialRingsStruct12) : ArtinGaloisStruct462)⁻¹ *
        (((q m : PolynomialRingsStruct12) : ArtinGaloisStruct462)⁻¹ ^ δ * MatrixLinearNs2160.matrix_linear_exists_lem_20 D.F x j) = c * MatrixLinearNs2160.matrix_linear_exists_lem_20 D.F x j * ((q' m' : PolynomialRingsStruct12) : ArtinGaloisStruct462)⁻¹ *
        ((((q m : PolynomialRingsStruct12) : ArtinGaloisStruct462)⁻¹ ^ δ) * (((q m : PolynomialRingsStruct12) : ArtinGaloisStruct462)⁻¹ ^ δ)⁻¹) by ring,
      mul_inv_cancel₀ htd, mul_one]
  · rw [complexAnalyticDef_58, ArtinGaloisNs2890.matrix_linear_eq_lem_136 he]
    exact mul_ne_zero (pow_ne_zero _ matrix_linear_exists_lem_1318) hxH

end
end CoreArithmeticNs1970.AbelianHeightsNs458

