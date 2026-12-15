import Proofs.MatrixLinear.CoreArithmeticNs3662Ground
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticNePart4
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662.Local2

open Module
open scoped NNReal Classical

theorem matrix_linear_eq_lem_98 : IsMatrixLinearEqPred700 := by
  intro G hS hG h_step_hyp_26470 hO L Ω F _ _ _ _ _ _ t hB X b S M hM
  have cl := G.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hV := hM.toCoreArithmeticNs1792
  obtain ⟨h1, h2⟩ := hG L Ω F t hB X b
  have hz : ∀ i, X.D (M.z i) ^ (-1 : ℤ) ≠ 0 := fun i => zpow_ne_zero _ (h1 _ _ (h2 S _ hV i).1).1
  choose c _ hc using fun i => hV.core_arithmetic_lt_of_matrix_lem (h2 S _ hV i).2.1 (hz i)
  have h0 : ∀ i, M.red i (c i • X.D (M.z i) ^ (-1 : ℤ)) ≠ 0 := fun i => (hV.core_arithmetic_iff_lem_1046 (hc i).le).1 (hc i)
  let E : ∀ i, SchemesCurvesNs8 L (S.K i) := fun i => core_arithmetic_eq_lem_300 L (M.red i (c i • X.D (M.z i) ^ (-1 : ℤ))) + ((S.X i).K + S.matrixLinearDef_696 i)
  have key : ∀ β : S.CoreArithmeticNs3758, M.v β.1 (c β.1 • M.gen X β) = 1 ∧ β.2.nat_deg_exists_lem (M.red β.1 (c β.1 • M.gen X β)) = E β.1 β.2 := by
    intro β
    obtain ⟨-, g1, -, g2⟩ := h_step_hyp_26470 L Ω F t hB X b S M hM β
    obtain ⟨coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := (hS L S).2.2.1 β
    have e : c β.1 • M.gen X β = c β.1 • X.D (M.z β.1) ^ (-1 : ℤ) * (M.gen X β / X.D (M.z β.1) ^ (-1 : ℤ)) := by
      rw [smul_mul_assoc, mul_div_cancel₀ _ (hz _)]
    have artin_galois_eq_lem_1364 : M.norm_le_lem_972 X (-1) (M.gen X β) β.1 ≠ 0 := (hV.core_arithmetic_iff_lem_1046 g1.le).1 g1
    rw [β.2.sum_prod_ne_zero_lem_10 cl.val_eq_lem_308 artin_galois_eq_lem_1364 coreArithmeticDef_2204, sub_eq_zero] at g2
    refine ⟨by rw [e, map_mul, hc, one_mul]; exact g1, ?_⟩
    rw [e, hV.zmod_le_lem_74 _ _ _ (hc _).le g1.le, Finsupp.add_apply, Finsupp.add_apply, supp_eq_lem cl.val_fld_6160 (h0 _),
      ← artin_galois_eq_lem_10278, ← g2]
    exact cl.val_eq_lem_308 _ _ _ _ _ (h0 _) artin_galois_eq_lem_1364
  let φ : S.CoreArithmeticNs3758 → ℤ := fun β => M.convex_measure_eq_lem_120 β X.K - E β.1 β.2
  have up : ∀ β, ∑ᶠ (x) (_ : M.Over x β), x.nat_deg_exists_lem (M.gen X β) =
      M.convex_measure_eq_lem_120 β X.K + if β ∈ S.convexMeasureDef_14 then M.convex_measure_eq_lem_120 (S.matrix_linear_eq_lem_3368 β) X.K else 0 := fun β => by
    rw [← M.sum_mem_lem_2022]
    exact finsum_congr fun x => finsum_congr fun hx => (h_step_hyp_26470 L Ω F t hB X b S M hM β).1 x hx
  have smooth : ∀ β ∉ S.convexMeasureDef_14, φ β = 0 := fun β hβ => by
    have := hM.slope β _ _ (c β.1) (key β).1 (by rw [S.core_arithmetic_iff_lem_156.1 hβ]; exact (key β).1)
    rw [up, if_neg hβ, if_neg hβ, (key β).2] at this
    simp only [φ]
    omega
  have node : ∀ β ∈ S.convexMeasureDef_14, φ β + φ (S.matrix_linear_eq_lem_3368 β) = 0 := fun β hβ => by
    have e : -c (S.matrix_linear_eq_lem_3368 β).1 • M.gen X β = c (S.matrix_linear_eq_lem_3368 β).1 • M.gen X (S.matrix_linear_eq_lem_3368 β) := by
      rw [(hO L Ω F t hB X b S M hM β hβ).1, neg_smul, smul_neg]
    have := hM.slope β _ _ (-c (S.matrix_linear_eq_lem_3368 β).1) (key β).1 (e ▸ (key _).1)
    rw [up, if_pos hβ, if_pos hβ, (key β).2, e, (key _).2] at this
    simp only [φ]
    omega
  let T : Finset S.CoreArithmeticNs3758 := S.convexMeasureDef_14 ∪ (X.K.support.image M.sp ∪ Finset.univ.sigma fun i => (E i).support)
  have s1 := M.sum_mem_of_supp_lem X.K T fun x hx =>
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
  have s2 := S.sum_mem_lem_520 E T fun i P h => Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finsupp.mem_support_iff.2 h⟩))
  have witt_subspace_eq_lem_2272 : ∑ β ∈ S.convexMeasureDef_14, φ β = ∑ β ∈ T, φ β := Finset.sum_subset Finset.subset_union_left fun β _ h => smooth β h
  have witt_subspace_eq_lem_3180 := Finset.sum_eq_zero node
  rw [Finset.sum_add_distrib, S.sum_mem_lem_366, witt_subspace_eq_lem_2272, Finset.sum_sub_distrib, ← s1, ← s2, cl.val_fld_2456] at witt_subspace_eq_lem_3180
  have witt_subspace_le_lem_560 : ∑ i, (E i).deg_ne_lem = ∑ i, S.d i := Finset.sum_congr rfl fun i _ => by
    rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, cl.val_fld_6542 _ _ _ (h0 i), zero_add]
    rfl
  change ∑ i, S.d i = 2 * genus Ω F - 2
  omega

end Arithmetic2.CoreArithmeticNs3662.Local2
