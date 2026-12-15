import Proofs.WittSubspace.MatrixLinearNs2646WittSubspace586
import Proofs.CombinatoricsGraph.RelativeFormCombinatoricsGraphEq
import Proofs.AbelianHeights.HeightsCoeffProdLe
import Proofs.CombinatoricsGraph.HeightsInjNatDeg
import Proofs.WittSubspace.HeightsInfPlaceSum
import Proofs.WittSubspace.HeightsFinPlaceEq
import Proofs.WittSubspace.HeightsWittSubspaceLt
import Proofs.AbelianHeights.HeightsLogHeightFinrank

noncomputable section
namespace Arithmetic2.Variants.PointBounds.MatrixLinearNs2646
open NumberField Module Polynomial Height
open AbcStatement (ht)

namespace LinearRecurrenceNs100

theorem linear_recurrence_eq_lem_410 {F₀ F : Type} [Field F₀] [NumberField F₀] [Field F] [NumberField F] (f : F₀ →+* F)
    (x : F₀) : ht (f x) = ht x := by
  let := f.toAlgebra
  have hmul : finrank ℚ F₀ * finrank F₀ F = finrank ℚ F := Module.finrank_mul_finrank ℚ F₀ F
  have h := Arithmetic2.AbelianHeightsRootsNs.Frame.Heights.AbelianHeightsNs108.log_height_finrank_eq_lem_76
    (Arithmetic2.AbelianHeightsRootsNs.Frame.Heights.witt_subspace_ne_zero_lem_244 Arithmetic2.AbelianHeightsRootsNs.Frame.Heights.inf_place_eq_lem_20
      Arithmetic2.AbelianHeightsRootsNs.Frame.Heights.fin_place_eq_lem_46) F₀ F x
  have h0 : (0 : ℝ) < finrank F₀ F := by exact_mod_cast Module.finrank_pos
  have h1 : (0 : ℝ) < finrank ℚ F₀ := by exact_mod_cast Module.finrank_pos
  unfold ht
  change logHeight₁ (algebraMap F₀ F x) / _ = _
  rw [h, ← hmul]
  push_cast
  field_simp

theorem linear_recurrence_eq_lem_864 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    (x : F) {r : L} (hr : aeval r (minpoly ℚ x) = 0) : ht r = ht x := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hmem : r ∈ (minpoly ℚ x).aroots L := mem_aroots.mpr ⟨minpoly.ne_zero hx, hr⟩
  set φ := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hx).symm ⟨r, hmem⟩
  have hφ : φ (IntermediateField.AdjoinSimple.gen ℚ x) = r :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hx ⟨r, hmem⟩
  have h1 := linear_recurrence_eq_lem_410 φ.toRingHom (IntermediateField.AdjoinSimple.gen ℚ x)
  have h2 := linear_recurrence_eq_lem_410 (IntermediateField.adjoin ℚ ({x} : Set F)).val.toRingHom
    (IntermediateField.AdjoinSimple.gen ℚ x)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφ] at h1
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IntermediateField.coe_val,
    IntermediateField.AdjoinSimple.coe_gen] at h2
  rw [h1, h2]

end LinearRecurrenceNs100

open LinearRecurrenceNs100 in
theorem linear_recurrence_eq_lem_170 : LinearRecurrenceNs100 := by
  intro F E _ _ _ _ _ _ x k
  classical
  set d := finrank F E with hd
  set p := minpoly F x with hp
  have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  obtain ⟨M, _, _, _, e, -, mvpoly_poly_coeff_eq_lem_106⟩ := Arithmetic2.AbelianHeightsRootsNs.Frame.Heights.combinatorics_graph_eq_lem_1414 F p (minpoly.monic hx)
    (Algebra.IsSeparable.isSeparable F x)
  have : Algebra.IsAlgebraic F M := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let ι : M →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  have hcomp : ι.toRingHom.comp (algebraMap F M) = algebraMap F (AlgebraicClosure F) := ι.comp_algebraMap
  let σ : Fin d ≃ (E →ₐ[F] AlgebraicClosure F) := (Fintype.equivFinOfCardEq (AlgHom.card F E _)).symm
  have mvpoly_poly_tot_deg_le_lem_206 := Arithmetic2.RelativeForm.CombinatoricsGraphNs50.prod_eq_lem_150 σ x hd.symm
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ i, ∃ j, σ i x = ι (e j) := by
    intro i
    have h0 : aeval (σ i x) p = 0 := by rw [aeval_algHom_apply, minpoly.aeval, map_zero]
    have h1 : p.map (algebraMap F (AlgebraicClosure F)) = (∏ j, (X - C (e j))).map ι.toRingHom := by
      rw [← mvpoly_poly_coeff_eq_lem_106, Polynomial.map_map, hcomp]
    rw [aeval_def, eval₂_eq_eval_map, h1, Polynomial.map_prod, eval_prod] at h0
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp h0
    exact ⟨j, by simpa [sub_eq_zero] using hj⟩
  choose c hc using witt_subspace_prop_of_mvpoly_poly_lem_138
  have hcM : (LinearMap.charpoly (Algebra.lmul F E x)).map (algebraMap F M) = ∏ i, (X - C (e (c i))) := by
    apply Polynomial.map_injective ι.toRingHom ι.toRingHom.injective
    rw [Polynomial.map_map, hcomp, mvpoly_poly_tot_deg_le_lem_206, Polynomial.map_prod]
    simp [hc]
  have h_step_hyp_62094 : ∀ j, ht (e j) = ht x := by
    intro j
    apply linear_recurrence_eq_lem_864
    obtain ⟨q, hq⟩ := minpoly.dvd_map_of_isScalarTower ℚ F x
    have h0 : aeval (e j) p = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, mvpoly_poly_coeff_eq_lem_106, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    rw [← aeval_map_algebraMap F, hq, ← hp, map_mul, h0, zero_mul]
  have hM : (0 : ℝ) < finrank ℚ M := by exact_mod_cast Module.finrank_pos
  have diff_on_diff_exists_lem_8 : ∀ y : M, logHeight₁ y = finrank ℚ M * ht y := fun y => by
    unfold ht; field_simp
  have hbound := Arithmetic2.AbelianHeightsRootsNs.Frame.Heights.coeffHeight M (fun i => e (c i)) k
  rw [← hcM, coeff_map, diff_on_diff_exists_lem_8, linear_recurrence_eq_lem_410 (algebraMap F M)] at hbound
  simp only [diff_on_diff_exists_lem_8, h_step_hyp_62094, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hbound
  have h_eq_hyp_7622 : ht ((LinearMap.charpoly (Algebra.lmul F E x)).coeff k) ≤ d * (ht x + Real.log 2) := by
    have hmul : (finrank ℚ M : ℝ) * ht ((LinearMap.charpoly (Algebra.lmul F E x)).coeff k) ≤
        finrank ℚ M * (d * (ht x + Real.log 2)) := hbound.trans_eq (by ring)
    exact le_of_mul_le_mul_left hmul hM
  have hx0 : 0 ≤ ht x := div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
    linarith
  calc ht ((LinearMap.charpoly (Algebra.lmul F E x)).coeff k) ≤ d * (ht x + Real.log 2) := h_eq_hyp_7622
    _ ≤ d * (ht x + 1) := by gcongr

end Arithmetic2.Variants.PointBounds.MatrixLinearNs2646
