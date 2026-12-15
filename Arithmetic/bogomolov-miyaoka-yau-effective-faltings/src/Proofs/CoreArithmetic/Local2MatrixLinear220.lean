import Proofs.MatrixLinear.CoreArithmeticNs3662Ground
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticNePart4
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Local2

open Module
open scoped NNReal Classical

theorem matrixLinearDef_220 : IsMatrixLinearEqPred1240 := by
  intro G L Ω F _ _ _ _ _ _ t hB X b S M hM
  have hC := G.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hR := G.val_fld_1726.mean L Ω t hB
  have hV := hM.toCoreArithmeticNs1792
  have nz : ∀ {i a}, M.v i a = 1 → a ≠ 0 := fun h e => by simp [e] at h
  have v1 : ∀ β, M.v β.1 (M.par β) = 1 := fun β => (hV.core_arithmetic_iff_lem_1046 (hM.par β).1.2.1).mpr fun h => by
    have := (hM.par β).2.1
    rw [h, Place.artin_galois_eq_zero_lem_4] at this
    exact zero_ne_one this
  have v2 : ∀ β c, M.par β * M.par (S.matrix_linear_eq_lem_3368 β) = algebraMap Ω F c → M.v (S.matrix_linear_eq_lem_3368 β).1 (M.par β) = b.1 c := by
    intro β c h
    rw [← hV.ext (S.matrix_linear_eq_lem_3368 β).1, ← h, map_mul, v1, mul_one]
  have reg : ∀ β ξ x, M.Over x β → x.suppSumProdDef 0 (M.par β - algebraMap Ω F ξ) := fun β ξ x hx =>
    x.matrix_linear_eq_lem_4472 hC.val_eq_lem_308 hC.artinGaloisDef_482 ((hM.par β).1.1 x hx) (x.artin_galois_eq_lem_1500 hC.val_fld_270 _)
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ (γ : S.CoreArithmeticNs3758) (a : F) (ξ : Ω), ξ ≠ 0 → M.v γ.1 (ξ⁻¹ • a) ≤ 1 → γ.2.suppSumProdDef 1 (M.red γ.1 (ξ⁻¹ • a)) →
      M.v γ.1 ((-ξ⁻¹) • (a - algebraMap Ω F ξ)) = 1 ∧
        γ.2.nat_deg_exists_lem (M.red γ.1 ((-ξ⁻¹) • (a - algebraMap Ω F ξ))) = 0 := by
    intro γ a ξ h0 h1 h2
    have e : (-ξ⁻¹) • (a - algebraMap Ω F ξ) = 1 - ξ⁻¹ • a := by
      rw [neg_smul, smul_sub, neg_sub, Algebra.smul_def ξ⁻¹ (algebraMap Ω F ξ), ← map_mul, inv_mul_cancel₀ h0, map_one]
    have h3 : γ.2.suppSumProdDef 1 (M.red γ.1 (1 - ξ⁻¹ • a) - 1) := by
      rw [hV.core_arithmetic_eq_lem_7778 (map_one _).le h1, hV.ideal_iff_lem_106, sub_sub_cancel_left]
      exact γ.2.matrix_linear_eq_lem_9004 hC.val_eq_lem_308 h2
    rw [e]
    exact ⟨(hV.core_arithmetic_iff_lem_1046 (hV.core_arithmetic_le_lem_5036 (map_one _).le h1)).mpr (γ.2.abs_ne_zero_lem_268 hC h3),
      γ.2.combinatorics_graph_eq_zero_lem_632 hC h3⟩
  have card_le_of_mvpoly_poly_lem_20 : ∀ β ξ (c : Ω), (β ∈ S.convexMeasureDef_14 → M.v (S.matrix_linear_eq_lem_3368 β).1 (M.par β) < b.1 ξ) →
      M.v β.1 (c • (M.par β - algebraMap Ω F ξ)) = 1 →
      M.card_le_of_mvpoly_poly_lem_20 β (M.par β - algebraMap Ω F ξ) = β.2.nat_deg_exists_lem (M.red β.1 (c • (M.par β - algebraMap Ω F ξ))) := by
    intro β ξ c h hc
    by_cases hβ : β ∈ S.convexMeasureDef_14
    · have hp : 0 < b.1 ξ := zero_le.trans_lt (h hβ)
      have h1 : M.v (S.matrix_linear_eq_lem_3368 β).1 (ξ⁻¹ • M.par β) < 1 := by
        rw [hV.core_arithmetic_le_lem_834, map_inv₀, inv_mul_lt_one₀ hp]
        exact h hβ
      obtain ⟨h2, h3⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 (S.matrix_linear_eq_lem_3368 β) (M.par β) ξ ((map_ne_zero _).mp hp.ne') h1.le
        (.inl ((hV.core_arithmetic_eq_zero_lem_196 _ _ h1.le).mpr h1))
      have := hM.slope β _ c _ hc h2
      rwa [h3, ite_self, add_zero] at this
    · have := hM.slope β _ c c hc (by rwa [S.core_arithmetic_iff_lem_156.mp hβ])
      rwa [if_neg hβ, add_zero] at this
  have small : ∀ β x, M.Over x β → b.1 (x.val (M.par β)) < 1 := by
    intro β x hx
    by_contra h
    rw [not_lt] at h
    have hp := zero_lt_one.trans_le h
    have h0 : b.1 (x.val (M.par β))⁻¹ ≤ 1 := by rwa [map_inv₀, inv_le_one₀ hp]
    obtain ⟨l, hl⟩ := hR.residue b _ h0
    obtain ⟨h2, h3⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 β (M.par β) _ ((map_ne_zero _).mp hp.ne') (by rwa [hV.core_arithmetic_le_lem_834, v1, mul_one]) (by
      rw [Algebra.smul_def, hV.zmod_le_lem_74 _ _ _ ((hV.ext _ _).le.trans h0) (v1 β).le,
        hV.core_arithmetic_eq_lem_18132 (b.artin_galois_exists_lem_4 l) hl]
      exact zero_add (1 : ℤ) ▸ β.2.matrix_linear_le_lem_176 hC.val_eq_lem_308 (β.2.artin_galois_eq_lem_1500 hC.val_fld_270 l) (.inr (hM.par β).2.1.ge))
    have h4 := card_le_of_mvpoly_poly_lem_20 β _ _ (fun hβ => by
      obtain ⟨c, -, hc, hxy⟩ := (hM.par β).2.2 hβ
      exact (v2 β c hxy).trans_lt (hc.trans_le h)) h2
    have a0 := right_ne_zero_of_smul (nz h2)
    have h5 := M.core_arithmetic_le_lem_4054 hC a0 (reg β _) hx
    have core_arithmetic_eq_lem_23628 := (x.core_arithmetic_eq_lem_11278 hC ((hM.par β).1.1 x hx)).resolve_left a0
    omega
  intro β
  have one : ∀ ξ, M.CoreArithmeticNs2922 b.1 β ξ → M.par β - algebraMap Ω F ξ ≠ 0 ∧ M.card_le_of_mvpoly_poly_lem_20 β (M.par β - algebraMap Ω F ξ) = 1 := by
    intro ξ h
    have h1 : M.v β.1 (algebraMap Ω F ξ) < 1 := (hV.ext _ _).trans_lt h.1
    have h2 : M.red β.1 (M.par β - algebraMap Ω F ξ) = M.red β.1 (M.par β) := by
      rw [hV.core_arithmetic_eq_lem_7778 (v1 β).le h1.le, (hV.core_arithmetic_eq_zero_lem_196 _ _ h1.le).mpr h1, sub_zero]
    have h3 := (hV.core_arithmetic_iff_lem_1046 (hV.core_arithmetic_le_lem_5036 (v1 β).le h1.le)).mpr (h2 ▸ (hV.core_arithmetic_iff_lem_1046 (v1 β).le).mp (v1 β))
    exact ⟨nz h3, by rw [card_le_of_mvpoly_poly_lem_20 β ξ 1 h.2 (by rwa [one_smul]), one_smul, h2, (hM.par β).2.1]⟩
  have first : ∀ x, M.Over x β → M.CoreArithmeticNs2922 b.1 β (x.val (M.par β)) ∧
      x.nat_deg_exists_lem (M.par β - algebraMap Ω F (x.val (M.par β))) = 1 := by
    intro x hx
    have hm : M.CoreArithmeticNs2922 b.1 β (x.val (M.par β)) := ⟨small β x hx, fun hβ => by
      obtain ⟨c, hc0, -, hxy⟩ := (hM.par β).2.2 hβ
      have hx' := M.core_arithmetic_iff_lem_572.mpr hx
      have h1 := x.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 ((hM.par β).1.1 x hx) ((hM.par _).1.1 x hx')
      rw [hxy, x.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816] at h1
      rw [v2 β c hxy, h1, map_mul]
      exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr (left_ne_zero_of_mul (h1 ▸ hc0))))
        (small _ x hx')⟩
    obtain ⟨a0, a1⟩ := one _ hm
    exact ⟨hm, le_antisymm (a1 ▸ M.core_arithmetic_le_lem_4054 hC a0 (reg β _) hx)
      ((x.core_arithmetic_eq_lem_11278 hC ((hM.par β).1.1 x hx)).resolve_left a0)⟩
  refine ⟨first, fun ξ hξ => ?_, v1 β, fun hβ => ?_⟩
  · obtain ⟨a0, a1⟩ := one ξ hξ
    obtain ⟨y, hy, hy0⟩ : ∃ y, M.Over y β ∧ y.nat_deg_exists_lem (M.par β - algebraMap Ω F ξ) ≠ 0 := by
      by_contra h
      have := (M.core_arithmetic_iff_lem_914 hC a0 (reg β ξ)).mpr fun x hx => not_not.mp fun h' => h ⟨x, hx, h'⟩
      omega
    have core_arithmetic_le_lem_1694 := (reg β ξ y hy).resolve_left a0
    refine ⟨y, ⟨hy, y.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (.inr (by omega))⟩, ?_⟩
    rintro x ⟨hx, rfl⟩
    by_contra coeff_ne_zero_of_val_lem
    have x1 := (first x hx).2
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (s := {x, y}) (t := (hC.val_fld_6160 Ω F _ a0).toFinset)
      (f := fun z => if M.Over z β then z.nat_deg_exists_lem (M.par β - algebraMap Ω F (x.val (M.par β))) else 0)
      (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · simp [x1]
        · simpa [Finset.mem_singleton.mp hz] using hy0)
      fun z _ _ => M.core_arithmetic_le_lem_5622 (reg β _) a0 z
    rw [← M.sum_mem_lem_364 hC β a0, Finset.sum_pair coeff_ne_zero_of_val_lem, if_pos hx, if_pos hy] at hs
    omega
  · obtain ⟨c, hc0, hc, hxy⟩ := (hM.par β).2.2 hβ
    have h1 := v2 (S.matrix_linear_eq_lem_3368 β) c (by rwa [S.prop_fld_1118, mul_comm])
    unfold ComplexAnalyticNs64.mvpolyPolySuppDef
    rw [h1, v2 β c hxy]
    exact ⟨(log_iff_lem_10 ((map_ne_zero _).mpr hc0)).mpr hc, rfl⟩

end Arithmetic2.CoreArithmeticNs3662.Local2
