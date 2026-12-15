import Proofs.ArtinGalois.ConeIdeal2
import Proofs.CoreArithmetic.PolynomialRingsNs966WittSubspaceWitt
import Proofs.CoreArithmetic.CurvesCoreArithmetic2590
import Proofs.CoreArithmetic.MatrixLinearNs110Sum50
import Proofs.AbelianHeights.EffectiveFormLogHeightFinrank
import Proofs.AbelianHeights.FieldWittSubspaceMvpoly
import Proofs.ArtinGalois.FieldRelationMvpolyPolySupp
import Proofs.ArtinGalois.TensorLiouvilleTellNsArtinGaloisEq
import Proofs.ArtinGalois.HeightTransferValArtinGalois3028
import Proofs.CoreArithmetic.CompleteVarietiesCoreArithmeticEqPart2
import Proofs.CoreArithmetic.CompleteVarietiesPolynomialRingsMem
import Proofs.AbelianHeights.CompleteVarietiesAbelianHeights630
import Proofs.MatrixLinear.CoreArithmeticNs2554MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs2284ArtinGalois278
import Proofs.MatrixLinear.DivisorialModelsAbelianHeightsEq
import Proofs.PolynomialRings.DivisorialModelsWittSubspaceEq
import Proofs.WittSubspace.DivisorialModelsWittSubspaceEq
import Proofs.CoreArithmetic.DivisorialModelsWittSubspace740
import Proofs.MatrixLinear.DivisorialModelsValueArtinGaloisEq

namespace Arithmetic2.MilnorWood.Cone
open Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.CompleteVarieties Arithmetic2.DivisorialModels PolynomialRingsNs966

theorem core_arithmetic_prop_lem_132 {G₀ G : ℕ → ℕ} (t : PolynomialRingsNs54 G) (le : ∀ b, G₀ b ≤ G b) (frames : IsMvpolyPolyInfPlaceLePred G₀ G₀) :
    CoreArithmeticStruct76 (jump (jump (jump (jump G)))) := by
  have h₀ := t.good
  have h₁ := h₀.jump
  have h₂ := h₁.jump
  have h₃ := h₂.jump
  have pl := core_arithmetic_eq_lem_14218
  have fr : CoreArithmeticNs3494 G^[99 ^ 0] fun H => IsMvpolyPolyInfPlaceLePred H H := fun H h g σ ν _ _ _ _ ρ hc hρ F _ _ hF x v hx =>
    (frames g σ ν ρ hc hρ F hF x v hx).imp (PolynomialRingsNs264.AbelianHeightsNs390.abelian_heights_prop_lem_178 ((le g).trans (h g)))
      fun b a a' ha ha' => (b a a' ha ha').trans (add_le_add le_rfl (Nat.cast_le.2 ((le g).trans (h g))))
  have coeff_sum_mem_lem_80 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => finrank_lt_lem_22 _ _ h
  have IsCoreArithmeticEqPred2272 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => Field.coeff_eq_lem_964 _ _ h (t.witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 0)
  have galois_mem_lem := h₀.core_arithmetic_eq_lem_22326 0 fun _ h =>
    polynomial_rings_eq_lem_5284 t.val_fld_5574 _ _ h (t.witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 0) (t.core_arithmetic_prop_lem_1400.at h₀ 0) (t.schemes_curves_eq_lem_248.at h₀ 0)
  have matrixLinearDef_284 := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => Field.abelian_heights_mem_lem_28 _ _ h (t.witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 1) (coeff_sum_mem_lem_80.at h₀ 1)
  have witt_subspace_prop_lem_328 := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => HeightTransfer.artin_galois_eq_lem_5012 _ _ h (t.witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 1) (IsCoreArithmeticEqPred2272.at h₀ 1)
  have artin_galois_prop_of_ideal_lem_22 := h₀.core_arithmetic_eq_lem_22326 2 fun _ h => TensorLiouvilleTellNs.artin_galois_eq_lem_9948 _ _ h (t.witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 2) (matrixLinearDef_284.at h₀ 2) (fr.at h₀ 2)
  have pt := h₀.core_arithmetic_eq_lem_22326 2 fun _ h => core_arithmetic_eq_lem_19086 pl _ _ h (t.witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 2) (witt_subspace_prop_lem_328.at h₀ 2)
  have fs := h₀.core_arithmetic_eq_lem_22326 3 fun _ h => (abelian_heights_eq_lem_3118 pl _ _ h (t.witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 3) (t.combinatorics_graph_eq_lem_5172.at h₀ 3)).1 (artin_galois_prop_of_ideal_lem_22.at h₀ 3)
  have sh := h₀.core_arithmetic_eq_lem_22326 3 fun _ h => polynomial_rings_eq_lem_5792 _ _ h (t.witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 3) (t.combinatorics_graph_eq_lem_5172.at h₀ 3) (pt.at h₀ 3)
  have convexMeasureDef_652 := h₀.core_arithmetic_eq_lem_22326 (P := fun H => IsCombinatoricsGraphExistsPred2 H (· = 1)) 4 fun _ h =>
    witt_subspace_eq_lem_974 _ _ h (t.witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 4) (sh.at h₀ 4) (galois_mem_lem.at h₀ 4)
  have l₁ := t.witt_subspace_eq_of_mvpoly_poly_lem_350.next h₀
  have c₁ := t.combinatorics_graph_eq_lem_5172.next h₀
  have polynomial_rings_prop_lem_664 := h₁.core_arithmetic_eq_lem_22326 0 fun _ h => CoreArithmeticNs2554.matrix_linear_eq_lem_1660 t.dual t.ext t.val_fld_6606 _ _ h (l₁.at h₁ 0)
    (c₁.at h₁ 0) (t.core_arithmetic_prop_lem_1492.at h₁ 0) (t.model.at h₁ 0)
  have pa := h₁.core_arithmetic_eq_lem_22326 1 fun _ h => CoreArithmeticNs2554.matrix_linear_eq_lem_2386 pl _ _ h (l₁.at h₁ 1) (c₁.at h₁ 1)
    ((pt.next h₀).at h₁ 1) (polynomial_rings_prop_lem_664.at h₁ 1)
  have matrixLinearDef_666 := h₁.core_arithmetic_eq_lem_1572 (P := fun H => IsCombinatoricsGraphExistsPred2 H fun _ => True) fun _ h => witt_subspace_eq_lem_1180 pl _ _ h ((convexMeasureDef_652.next h₀).at h₁ 0)
  have mvpoly_poly_tot_deg_exists_lem_18 := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => matrix_linear_eq_lem_5568 pl _ _ h ((l₁.next h₁).at h₂ 0) ((pa.next h₁).at h₂ 0)
    (matrixLinearDef_666.at h₂ 0)
  exact ⟨artin_galois_eq_lem_8280 pl, MatrixLinearNs110.artin_galois_eq_lem_5076,
    MatrixLinearNs110.PolynomialRingsNs438 MatrixLinearNs110.sumDef_50 MatrixLinearNs110.artin_galois_eq_lem_5076, Curves.core_arithmetic_prop_lem_2590.val_fld_744,
    ((pa.next h₁).next h₂).next h₃, (mvpoly_poly_tot_deg_exists_lem_18.next h₂).next h₃, (((fs.next h₀).next h₁).next h₂).next h₃⟩

theorem core_arithmetic_prop_lem_2514 (e : PolynomialRingsNs966.WittSubspaceNs1034) (p : Cone.WittSubspaceNs1034) {G₀ G : ℕ → ℕ} (h₀ : CoreArithmeticNs3170 G) (h_le_hyp_12506 : ∀ b, G₀ b ≤ G b)
    (frames : IsMvpolyPolyInfPlaceLePred G₀ G₀) : CoreArithmeticNs3494 (jump^[10] G) IsArtinGaloisEqPred2244 := by
  have t := witt_subspace_prop_of_witt_mvpoly_lem_78 (h₀.abs_le_lem_2052 3) fun _ h => core_arithmetic_eq_lem_17696 _ _ ⟨h₀, h⟩
  have le := fun b => ((h_le_hyp_12506 b).trans (h₀.core_arithmetic_le_lem_2706 0 3 b)).trans ((h₀.abs_le_lem_2052 3).core_arithmetic_le_lem_3312 b)
  have sum_iff_lem_44 : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[10] G = f (f (f (f (f (f (f (f^[3] G))))))) := fun _ => rfl
  rw [sum_iff_lem_44]
  generalize jump (jump^[3] G) = H at t le
  have h₄ := t.good
  exact core_arithmetic_prop_lem_88 t p h₄.jump.jump.jump.jump (fun b => (((h₄.core_arithmetic_le_lem_3312 b).trans (h₄.jump.core_arithmetic_le_lem_3312 b)).trans
    (h₄.jump.jump.core_arithmetic_le_lem_3312 b)).trans (h₄.jump.jump.jump.core_arithmetic_le_lem_3312 b)) (core_arithmetic_prop_lem_132 t le frames) (core_arithmetic_prop_lem_238 t e p)

end Arithmetic2.MilnorWood.Cone
