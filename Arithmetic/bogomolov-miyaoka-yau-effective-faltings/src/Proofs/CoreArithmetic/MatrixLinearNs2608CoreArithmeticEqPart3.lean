import Proofs.MatrixLinear.CoreArithmeticNs3662CoreArithmeticNs3992
import Proofs.CombinatoricsGraph.CoreArithmeticNs3662DenseContAbsLe

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608

open scoped Classical NNReal

theorem core_arithmetic_eq_lem_20456 : IsMatrixLinearEqPred1418 := by
  intro PolynomialRingsNs712 K L Ω F _ _ _ _ _ _ t ht X b S M hP s G E hs hG
  have cl := PolynomialRingsNs712.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hM := K.fill L Ω F t ht X b S M hP
  choose pt matrix_linear_exists_lem_288 using hM.core_arithmetic_le_of_exp_norm_lem
  have v1 : ∀ β ∈ S.convexMeasureDef_14, M.v β.1 ((s β.1)⁻¹ • G β) = 1 := fun β hβ => by
    rw [hM.toCoreArithmeticNs1792.core_arithmetic_le_lem_834, (hG β hβ).2.1, map_inv₀, inv_mul_cancel₀ (by simpa using hs _)]
  have MatrixLinearNs1222 : ∀ β ∈ S.convexMeasureDef_14, G β ≠ 0 := fun β hβ h => by simpa [h] using v1 β hβ
  obtain ⟨D, hD⟩ : ∃ D : SchemesCurvesNs8 Ω F, ∀ x, D x = if M.sp x ∈ S.convexMeasureDef_14 then x.nat_deg_exists_lem (G (M.sp x)) else
      if x = pt (M.sp x) then E (M.sp x).1 (M.sp x).2 else 0 := by
    refine ⟨_, SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20 _ (((S.convexMeasureDef_14.finite_toSet.biUnion fun β hβ => cl.val_fld_6160 Ω F _ (MatrixLinearNs1222 β hβ)).union
      ((Finset.univ.sigma fun i => (E i).support).finite_toSet.image pt)).subset fun x hx => ?_)⟩
    rw [Function.mem_support] at hx
    split_ifs at hx with c1 c2
    exacts [Or.inl (Set.mem_biUnion (Finset.mem_coe.2 c1) hx), Or.inr ⟨M.sp x, by simpa using hx, c2.symm⟩,
      (hx rfl).elim]
  have matrix_linear_eq_lem_7754 : ∀ β ∈ S.convexMeasureDef_14, ∀ x, M.Over x β → D x = x.nat_deg_exists_lem (G β) := fun β hβ x hx => by
    rcases hx with h | h <;> rw [hD, h]
    exacts [if_pos hβ, by rw [if_pos (S.artin_galois_ne_zero_lem_92.2 hβ), (hG β hβ).1]]
  have has_deriv_deriv_eq_lem_10 : ∀ β ∉ S.convexMeasureDef_14, M.convex_measure_eq_lem_120 β D = E β.1 β.2 := fun β hβ => by
    have matrix_linear_eventually_lem_124 : ∀ x, M.Over x β → M.sp x = β := fun x h => h.elim id fun h => h.trans (S.core_arithmetic_iff_lem_156.1 hβ)
    have := M.sum_mem_lem_2022 D β
    rw [if_neg hβ, add_zero, finsum_eq_single (fun x => ∑ᶠ _ : M.Over x β, D x) (pt β) fun x hx =>
      finsum_eq_if.trans (ite_eq_right_iff.2 fun h => by rw [hD, matrix_linear_eventually_lem_124 x h, if_neg hβ, if_neg hx]),
      finsum_eq_if, if_pos (matrix_linear_exists_lem_288 β), hD, matrix_linear_eventually_lem_124 _ (matrix_linear_exists_lem_288 β), if_neg hβ,
      if_pos rfl] at this
    exact this.symm
  refine ⟨D, ?_, matrix_linear_eq_lem_7754, fun x h h' => by rw [hD, if_neg h, h', ite_self], fun a ha core_arithmetic_eq_lem_15176 => ?_⟩
  · have sub : S.convexMeasureDef_14 ⊆ S.convexMeasureDef_14 ∪ (D.support.image M.sp ∪ Finset.univ.sigma fun i => (E i).support) :=
      Finset.subset_union_left
    rw [M.sum_mem_of_supp_lem D _ fun x hx => Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ hx)), S.sum_mem_lem_520 E
      (S.convexMeasureDef_14 ∪ (D.support.image M.sp ∪ Finset.univ.sigma fun i => (E i).support)) fun i P h => by simp [h],
      ← Finset.sum_sdiff sub, ← Finset.sum_sdiff sub,
      Finset.sum_congr rfl fun β h => has_deriv_deriv_eq_lem_10 β (Finset.mem_sdiff.1 h).2, add_right_inj]
    have : ∑ β ∈ S.convexMeasureDef_14, (M.convex_measure_eq_lem_120 β D + M.convex_measure_eq_lem_120 (S.matrix_linear_eq_lem_3368 β) D) = ∑ β ∈ S.convexMeasureDef_14, (E β.1 β.2 + E (S.matrix_linear_eq_lem_3368 β).1 (S.matrix_linear_eq_lem_3368 β).2) :=
      Finset.sum_congr rfl fun β hβ => by
        have hβ' := S.artin_galois_ne_zero_lem_92.2 hβ
        have e1 := M.sum_mem_lem_2022 D β
        have e2 := hM.slope β (G β) _ _ (v1 β hβ) ((hG β hβ).1 ▸ v1 _ hβ')
        rw [if_pos hβ] at e1 e2
        rw [← e1, finsum_congr fun x => finsum_congr (matrix_linear_eq_lem_7754 β hβ x), e2, ← (hG β hβ).2.2, ← (hG _ hβ').2.2, ComplexAnalyticNs64.IsPolynomialRingsExistsPred102,
          ComplexAnalyticNs64.IsPolynomialRingsExistsPred102, (hG β hβ).1]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, S.sum_mem_lem_366 fun β => M.convex_measure_eq_lem_120 β D,
      S.sum_mem_lem_366 fun β => E β.1 β.2] at this
    omega
  · rw [cl.val_fld_2362] at ha
    have red : ∀ β ∈ S.convexMeasureDef_14, M.v β.1 (a * G β) ≤ 1 ∧
        M.red β.1 (a * G β) = M.red β.1 (s β.1 • a) * M.IsPolynomialRingsExistsPred102 s G β := fun β hβ => by
      rw [show a * G β = (s β.1 • a) * ((s β.1)⁻¹ • G β) by rw [smul_mul_smul_comm, mul_inv_cancel₀ (hs _), one_smul]]
      exact ⟨hM.toCoreArithmeticNs1792.core_arithmetic_le_lem_4136 (core_arithmetic_eq_lem_15176 _) (v1 β hβ).le, hM.zmod_le_lem_74 _ _ _ (core_arithmetic_eq_lem_15176 _) (v1 β hβ).le⟩
    have mem : ∀ β ∈ S.convexMeasureDef_14, a * G β ∈ M.CoreArithmeticNs16 β := fun β hβ =>
      ⟨fun x hx => by simpa using x.matrix_linear_le_lem_176 cl.val_eq_lem_308 (ha x) (Or.inr (matrix_linear_eq_lem_7754 β hβ x hx).le), (red β hβ).1,
        (hG β hβ).1 ▸ (red _ (S.artin_galois_ne_zero_lem_92.2 hβ)).1⟩
    refine ⟨fun i => (cl.val_fld_2362 _ _ _ _).2 fun P => (eq_or_ne _ 0).imp_right fun h0 => ?_, fun β hβ => ?_⟩
    · by_cases hβ : (⟨i, P⟩ : S.CoreArithmeticNs3758) ∈ S.convexMeasureDef_14
      · have matrix_linear_eq_lem_4104 : M.IsPolynomialRingsExistsPred102 s G ⟨i, P⟩ ≠ 0 := (hM.toCoreArithmeticNs1792.core_arithmetic_iff_lem_1046 (v1 _ hβ).le).1 (v1 _ hβ)
        have := (hM.value _ _ (mem _ hβ)).1
        rw [(red _ hβ).2, Place.matrix_linear_iff_lem_570 _ (mul_ne_zero h0 matrix_linear_eq_lem_4104), cl.val_eq_lem_308 _ _ _ _ _ h0 matrix_linear_eq_lem_4104, (hG _ hβ).2.2] at this
        exact neg_le_iff_add_nonneg.2 this
      · have u1 := (hM.toCoreArithmeticNs1792.core_arithmetic_iff_lem_1046 (core_arithmetic_eq_lem_15176 i)).2 h0
        have a0 : a ≠ 0 := fun h => by simp [h] at u1
        have e1 := hM.slope ⟨i, P⟩ a _ (s i) u1 (by rwa [S.core_arithmetic_iff_lem_156.1 hβ])
        have e2 := M.sum_mem_lem_2022 (core_arithmetic_eq_lem_300 Ω a) ⟨i, P⟩
        simp only [if_neg hβ, add_zero, supp_eq_lem cl.val_fld_6160 a0] at e1 e2
        have matrix_linear_eq_lem_9940 : M.convex_measure_eq_lem_120 ⟨i, P⟩ (core_arithmetic_eq_lem_300 Ω a + D) = M.convex_measure_eq_lem_120 ⟨i, P⟩ (core_arithmetic_eq_lem_300 Ω a) + M.convex_measure_eq_lem_120 ⟨i, P⟩ D :=
          Finsupp.sum_add_index' (by simp) fun _ _ _ => by split_ifs <;> simp
        rw [neg_le_iff_add_nonneg, ← e1, e2, ← has_deriv_deriv_eq_lem_10 _ hβ, ← matrix_linear_eq_lem_9940]
        refine Finset.sum_nonneg fun x _ => ?_
        have := (x.matrix_linear_iff_lem_570 a0).1 (ha x)
        simp only [Finsupp.add_apply, supp_eq_lem cl.val_fld_6160 a0]
        split_ifs <;> omega
    · rw [one_mul, ← (red β hβ).2, ← (red _ (S.artin_galois_ne_zero_lem_92.2 hβ)).2, (hG β hβ).1]
      exact hM.combinatorics_graph_eq_lem_5750 b.2.1 (mem β hβ)

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608
