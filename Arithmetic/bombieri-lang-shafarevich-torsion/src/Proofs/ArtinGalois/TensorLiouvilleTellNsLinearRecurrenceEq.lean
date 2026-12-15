module
public import Proofs.WittSubspace.TensorLiouvilleTellNsFinrankCoeffStruct
public import Proofs.AbelianHeights.HeightsCoeffProdLe
public import Proofs.CombinatoricsGraph.HeightsInjNatDeg
public import Proofs.WittSubspace.HeightsInfPlaceSum
public import Proofs.WittSubspace.HeightsFinPlaceEq
public import Proofs.WittSubspace.HeightsWittSubspaceLt
public import Proofs.AbelianHeights.HeightsLogHeightFinrank

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.TensorLiouvilleTellNs
open AbcStatement NumberField Height Polynomial Module

private theorem linear_recurrence_eq_lem_410 {F₀ F : Type} [Field F₀] [NumberField F₀] [Field F] [NumberField F] (f : F₀ →+* F)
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

private theorem linear_recurrence_eq_lem_864 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    (x : F) {r : L} (hr : aeval r (minpoly ℚ x) = 0) : ht r = ht x := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hmem : r ∈ (minpoly ℚ x).aroots L := mem_aroots.mpr ⟨minpoly.ne_zero hx, hr⟩
  set φ := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hx).symm ⟨r, hmem⟩
  have hφ : φ (IntermediateField.AdjoinSimple.gen ℚ x) = r :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hx ⟨r, hmem⟩
  have h1 := linear_recurrence_eq_lem_410 φ.toRingHom (IntermediateField.AdjoinSimple.gen ℚ x)
  have h2 := linear_recurrence_eq_lem_410 (IntermediateField.adjoin ℚ ({x} : Set F)).val.toRingHom (IntermediateField.AdjoinSimple.gen ℚ x)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφ] at h1
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IntermediateField.coe_val,
    IntermediateField.AdjoinSimple.coe_gen] at h2
  rw [h1, h2]

theorem artin_galois_eq_lem_6312 : FinrankCoeffStruct := by
  intro F _ _ x k
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  set p := minpoly ℚ x with hp
  obtain ⟨L, _, _, hA, e, -, mvpoly_poly_coeff_eq_lem_106⟩ :=
    Arithmetic2.AbelianHeightsRootsNs.Frame.Heights.combinatorics_graph_eq_lem_1414 ℚ p (minpoly.monic hx) (Algebra.IsSeparable.isSeparable ℚ x)
  obtain rfl : hA = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ j, ht (e j) = ht x := fun j => by
    refine linear_recurrence_eq_lem_864 x ?_
    rw [aeval_def, eval₂_eq_eval_map, ← hp, mvpoly_poly_coeff_eq_lem_106, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hcoeff : algebraMap ℚ L (p.coeff k) = (∏ j, (X - C (e j))).coeff k := by
    rw [← mvpoly_poly_coeff_eq_lem_106, coeff_map]
  have hL : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hL' : (finrank ℚ L : ℝ) ≠ 0 := hL.ne'
  have diff_on_diff_exists_lem_8 : ∀ y : L, logHeight₁ y = finrank ℚ L * ht y := fun y => by
    unfold ht; field_simp
  have hbound := Arithmetic2.AbelianHeightsRootsNs.Frame.Heights.coeffHeight L e k
  rw [← hcoeff, diff_on_diff_exists_lem_8] at hbound
  simp only [diff_on_diff_exists_lem_8, witt_subspace_prop_of_mvpoly_poly_lem_138, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hbound
  have h_eq_hyp_7622 : ht (p.coeff k) ≤ p.natDegree * (ht x + Real.log 2) := by
    rw [← linear_recurrence_eq_lem_410 (algebraMap ℚ L)]
    have hmul : (finrank ℚ L : ℝ) * ht (algebraMap ℚ L (p.coeff k)) ≤
        finrank ℚ L * (p.natDegree * (ht x + Real.log 2)) :=
      hbound.trans_eq (by ring)
    exact le_of_mul_le_mul_left hmul hL
  have hd : (p.natDegree : ℝ) ≤ finrank ℚ F := by exact_mod_cast minpoly.natDegree_le x
  have hx0 : 0 ≤ ht x := div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
    linarith
  calc ht (p.coeff k) ≤ p.natDegree * (ht x + Real.log 2) := h_eq_hyp_7622
    _ ≤ finrank ℚ F * (ht x + 1) := by
      gcongr

end Arithmetic2.V.MatrixLinearNs768.TensorLiouvilleTellNs
