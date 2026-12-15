import Proofs.MatrixLinear.PointBoundsFinrankStruct68
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.PointBounds

open Module IntermediateField
open scoped Classical

theorem artin_galois_eq_lem_1856 : IsMatrixLinearEqPred1166 := by
  intro matrix_linear_eq_lem_7804 k F E _ _ _ _ _ _ _ j t ht
  have hC := matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem
  letI : Algebra F E := (j : F →+* E).toAlgebra
  have : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq (fun c => (j.commutes c).symm)
  have cardDef_78 : FiniteDimensional F E := by
    let L : IntermediateField k E := j.fieldRange
    have hL : L ≠ ⊥ := by
      intro hbot
      obtain ⟨x1, hx1, -⟩ := MatrixLinearNs232.prime_spectrum_abs_mem_lem (k := k) (F := F)
      have hm : j x1 ∈ L := ⟨x1, rfl⟩
      rw [hbot] at hm
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hm
      have h1 : j x1 = j (algebraMap k F c) := by rw [j.commutes, hc]
      have h2 : x1 = algebraMap k F c := (RingHom.injective (j : F →+* E)) h1
      exact hx1 (h2 ▸ isAlgebraic_algebraMap c)
    obtain ⟨-, hfin⟩ := hC.val_fld_4124 k E L hL
    let e : F ≃ₐ[k] L := AlgEquiv.ofInjectiveField j
    letI : Algebra F L := ((e : F ≃+* L) : F →+* L).toAlgebra
    have : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq (fun f => rfl)
    have : Module.Finite F L := Module.Finite.of_surjective (Algebra.linearMap F L) e.surjective
    exact Module.Finite.trans L E
  have hM := hC.val_eq_lem_308
  have hA := hC.artinGaloisDef_482
  have hK0 := hC.val_fld_270
  have IsConvexMeasureExistsPred82 := hC.val_fld_6160
  have hV := hC.val_fld_4816
  have matrix_linear_exists_lem_1318 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have h_step_hyp_56736 : ∀ c : k, t ≠ algebraMap k E c := fun c h => ht (h ▸ isAlgebraic_algebraMap c)
  have := hC.val_fld_5518 k F
  obtain ⟨P0, hP0⟩ := Infinite.exists_notMem_finset
    (((IsConvexMeasureExistsPred82 k E t matrix_linear_exists_lem_1318).toFinset).image (fun Q : Place k E => Q.IsPolynomialRingsLePred F))
  have hreg : ∀ Q : Place k E, Q.IsPolynomialRingsLePred F = P0 → Q.suppSumProdDef 0 t := by
    intro Q hQ
    have h1 : Q.nat_deg_exists_lem t = 0 := by
      by_contra h2
      exact hP0 (Finset.mem_image.2 ⟨Q, (Set.Finite.mem_toFinset _).2 h2, hQ⟩)
    exact Or.inr h1.symm.le
  obtain ⟨S0, hS0, hsum⟩ := hC.val_fld_6272 k F E P0
  have coeff_ne_zero_of_val_lem : ∑ Q ∈ S0, Q.matrix_linear_ne_zero_lem_412 F ≠ 0 := by rw [hsum]; exact Module.finrank_pos.ne'
  obtain ⟨CoreArithmeticNs3418, h_ne_zero_hyp_604⟩ := Finset.nonempty_of_sum_ne_zero coeff_ne_zero_of_val_lem
  have h_step_hyp_58186 : CoreArithmeticNs3418.IsPolynomialRingsLePred F = P0 := (hS0 CoreArithmeticNs3418).2 h_ne_zero_hyp_604
  set c := CoreArithmeticNs3418.val t with h_step_hyp_53444
  set t' := t - algebraMap k E c with h_step_hyp_34364
  have h_ne_zero_hyp_1562 : t' ≠ 0 := fun h => h_step_hyp_56736 c (sub_eq_zero.1 h)
  have h_step_hyp_62828 : ∀ c' : k, t' ≠ algebraMap k E c' := by
    intro c' h
    apply h_step_hyp_56736 (c' + c)
    rw [map_add, ← h, sub_add_cancel]
  have h_step_hyp_12894 : ∀ Q : Place k E, Q.IsPolynomialRingsLePred F = P0 → Q.suppSumProdDef 0 t' :=
    fun Q hQ => Q.matrix_linear_eq_lem_4472 hM hA (hreg Q hQ) (Q.artin_galois_eq_lem_1500 hK0 c)
  have h_step_hyp_1232 : CoreArithmeticNs3418.suppSumProdDef 1 t' := CoreArithmeticNs3418.matrix_linear_prop_lem_254 hV (hreg CoreArithmeticNs3418 h_step_hyp_58186)
  set x := Algebra.norm F t' with h_step_hyp_6264
  have hx0 : x ≠ 0 := Algebra.norm_ne_zero_iff.2 h_ne_zero_hyp_1562
  choose S hS h_step_hyp_30152 using fun P : Place k F => hC.val_fld_1322 k F E P t' h_ne_zero_hyp_1562
  have hpos : 1 ≤ P0.nat_deg_exists_lem x := by
    rw [h_step_hyp_30152 P0]
    have hnn : ∀ Q ∈ S P0, 0 ≤ Q.nat_deg_exists_lem t' :=
      fun Q hQ => (Q.matrix_linear_iff_lem_570 h_ne_zero_hyp_1562).1 (h_step_hyp_12894 Q ((hS P0 Q).2 hQ))
    have h_mem_hyp_1028 : CoreArithmeticNs3418 ∈ S P0 := (hS P0 CoreArithmeticNs3418).1 h_step_hyp_58186
    calc (1 : ℤ) ≤ CoreArithmeticNs3418.nat_deg_exists_lem t' := (CoreArithmeticNs3418.matrix_linear_iff_lem_570 h_ne_zero_hyp_1562).1 h_step_hyp_1232
      _ ≤ ∑ Q ∈ S P0, Q.nat_deg_exists_lem t' := Finset.single_le_sum hnn h_mem_hyp_1028
  have h_step_hyp_1992 : ∀ c' : k, x ≠ algebraMap k F c' := by
    intro c' h
    by_cases hc' : c' = 0
    · exact hx0 (by rw [h, hc', map_zero])
    · have h1 := hK0 k F P0 c' hc'
      rw [← h] at h1
      omega
  obtain ⟨D, hD⟩ := hC.val_fld_2444 k F x h_step_hyp_1992
  refine ⟨⟨x, D, hD⟩, ?_⟩
  show finrank k⟮x⟯ F ≤ finrank k⟮t⟯ E
  obtain ⟨-, hpx⟩ := hC.artinGaloisDef_748 k F x h_step_hyp_1992
  obtain ⟨-, matrix_linear_exists_lem_288⟩ := hC.artinGaloisDef_748 k E t' h_step_hyp_62828
  have hadj : (k⟮t'⟯ : IntermediateField k E) = k⟮t⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]
      exact sub_mem (mem_adjoin_simple_self k t) (IntermediateField.algebraMap_mem _ c)
    · rw [adjoin_simple_le_iff]
      have h1 := add_mem (mem_adjoin_simple_self k t') (IntermediateField.algebraMap_mem k⟮t'⟯ c)
      rwa [h_step_hyp_34364, sub_add_cancel] at h1
  have key : (core_arithmetic_eq_lem_300 k x).artinGaloisDef_748 ≤ (core_arithmetic_eq_lem_300 k t').artinGaloisDef_748 := by
    simp only [SchemesCurvesNs8.artinGaloisDef_748, Finsupp.sum]
    have core_arithmetic_prop_lem_2390 : ∑ P ∈ (core_arithmetic_eq_lem_300 k x).support, max 0 (-(core_arithmetic_eq_lem_300 k x P)) ≤
        ∑ P ∈ (core_arithmetic_eq_lem_300 k x).support, ∑ Q ∈ S P, max 0 (-Q.nat_deg_exists_lem t') := by
      apply Finset.sum_le_sum
      intro P _
      rw [supp_eq_lem IsConvexMeasureExistsPred82 hx0 P, h_step_hyp_30152 P]
      apply max_le
      · exact Finset.sum_nonneg (fun Q _ => le_max_left _ _)
      · rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum (fun Q _ => le_max_right _ _)
    have hdisj : ((core_arithmetic_eq_lem_300 k x).support : Set (Place k F)).PairwiseDisjoint S := by
      intro P _ P' _ coeff_ne_zero_of_val_lem
      rw [Function.onFun, Finset.disjoint_left]
      intro Q hQ hQ'
      exact coeff_ne_zero_of_val_lem (((hS P Q).2 hQ).symm.trans ((hS P' Q).2 hQ'))
    rw [← Finset.sum_biUnion hdisj] at core_arithmetic_prop_lem_2390
    refine core_arithmetic_prop_lem_2390.trans ?_
    have h_eq_hyp_1016 := Finset.sum_filter_of_ne (s := (core_arithmetic_eq_lem_300 k x).support.biUnion S)
      (f := fun Q => max 0 (-Q.nat_deg_exists_lem t')) (p := fun Q => Q ∈ (core_arithmetic_eq_lem_300 k t').support) (by
        intro Q _ hQ
        rw [Finsupp.mem_support_iff, supp_eq_lem IsConvexMeasureExistsPred82 h_ne_zero_hyp_1562 Q]
        intro h0
        rw [h0] at hQ
        simp at hQ)
    rw [← h_eq_hyp_1016]
    calc _ ≤ ∑ Q ∈ (core_arithmetic_eq_lem_300 k t').support, max 0 (-Q.nat_deg_exists_lem t') :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun Q hQ => (Finset.mem_filter.1 hQ).2)
            (fun Q _ _ => le_max_left _ _)
      _ = ∑ Q ∈ (core_arithmetic_eq_lem_300 k t').support, max 0 (-(core_arithmetic_eq_lem_300 k t' Q)) :=
          Finset.sum_congr rfl (fun Q _ => by rw [supp_eq_lem IsConvexMeasureExistsPred82 h_ne_zero_hyp_1562 Q])
  rw [← hadj]
  have h := key
  rw [hpx, matrix_linear_exists_lem_288] at h
  exact_mod_cast h

end Arithmetic2.CoreArithmeticNs3662.PointBounds
