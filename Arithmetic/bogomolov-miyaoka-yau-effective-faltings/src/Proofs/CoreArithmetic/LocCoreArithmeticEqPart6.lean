import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_17156 : IsMatrixLinearEqPred1924 := by
  intro T hD L Ω F _ _ _ _ _ _ t hB X b S M hM U μ core_arithmetic_ne_zero_lem_264 μ1 h
  obtain ⟨S', M', e, h', p1, -, p2, core_arithmetic_ne_zero_lem_70⟩ := T.drop L Ω F t hB X b S M hM U h.val_fld_3960
  have out : ∀ i, e.ι i ∉ U := fun i => (p1 _).mpr ⟨i, rfl⟩
  obtain ⟨nd, dg⟩ := hD L Ω F S S' M M' e U h.two p2 out
  have sk := T.loc.skel L S
  have h_eq_hyp_8926 := T.loc.skel L S'
  have ou : ∀ β, (e.up β).1 ∉ U := fun β => e.fst β ▸ out _
  have mvpoly_poly_det_exists_lem_2 : ∀ β : S'.CoreArithmeticNs3758, S'.d β.1 = S.d (e.up β).1 := fun β => by rw [e.fst, dg]
  have hS : S'.IsMatrixLinearIffPred42 := ⟨fun i => by rw [dg, ← e.genus]; exact h.mvpoly_poly_eq_lem_416 _, fun β hβ => by
    rw [mvpoly_poly_det_exists_lem_2, mvpoly_poly_det_exists_lem_2, p2]
    exact h.alt _ ((nd β).mp hβ) (ou β)⟩
  have matrix_linear_eq_lem_2540 : ∀ β ∈ S'.convexMeasureDef_14, (S.matrix_linear_eq_lem_3368 (e.up (S'.matrix_linear_eq_lem_3368 β))).1 ∈ U ↔ (S.matrix_linear_eq_lem_3368 (e.up β)).1 ∈ U := fun β hβ => by
    rw [p2, MatrixLinearNs2202.next]
    split_ifs with h1
    · obtain ⟨f1, -, -, linear_recurrence_eq_lem_836⟩ := sk.2.2.2.1 _ ((nd β).mp hβ) (h.two _ h1)
      rw [(linear_recurrence_eq_lem_836 _ (S.artin_galois_ne_zero_lem_92.mpr f1)).mpr (.inr rfl)]
    · rw [S.prop_fld_1118]
      exact iff_of_false (ou β) h1
  have en : ∀ β ∈ S'.coreArithmeticDef_324, e.up β ∈ S.coreArithmeticDef_324 := fun β hβ => by
    obtain ⟨a1, a2⟩ := Finset.mem_filter.mp hβ
    exact Finset.mem_filter.mpr ⟨(nd β).mp a1, mvpoly_poly_det_exists_lem_2 β ▸ a2⟩
  have ha : ∀ β ∈ S'.coreArithmeticDef_324, S'.log_eventually_lem_8 β ∈ S'.coreArithmeticDef_324 ∧
      ((S.matrix_linear_eq_lem_3368 (e.up β)).1 ∈ U ↔ (S.matrix_linear_eq_lem_3368 (e.up (S'.log_eventually_lem_8 β))).1 ∉ U) := fun β hβ => by
    obtain ⟨a1, a2⟩ := Finset.mem_filter.mp hβ
    obtain ⟨v2, e2⟩ := (h_eq_hyp_8926.2.2.2.2.1 hS β a1).2 hβ
    obtain ⟨f1, f2, -, linear_recurrence_eq_lem_836⟩ := h_eq_hyp_8926.2.2.2.1 β a1 v2
    have matrix_linear_le_lem_2040 := S'.artin_galois_ne_zero_lem_92.mpr a1
    have polynomial_rings_le_lem_1078 := S'.artin_galois_ne_zero_lem_92.mpr f1
    refine ⟨e2, ?_⟩
    rw [← matrix_linear_eq_lem_2540 β a1, ← matrix_linear_eq_lem_2540 _ f1]
    refine h.one _ ((nd _).mp matrix_linear_le_lem_2040) _ ((nd _).mp polynomial_rings_le_lem_1078) (fun h1 => f2 (S'.inj_bij_eq_lem_2 (e.up.injective h1)).symm)
      (by rw [e.fst, e.fst, (linear_recurrence_eq_lem_836 _ polynomial_rings_le_lem_1078).mpr (.inr rfl)]) (ou _) ?_
    rw [← mvpoly_poly_det_exists_lem_2]
    exact (hS.2 _ matrix_linear_le_lem_2040).mpr (by rwa [S'.prop_fld_1118])
  refine ⟨S', M', S'.coreArithmeticDef_324.filter fun β => (S.matrix_linear_eq_lem_3368 (e.up β)).1 ∈ U, h', hS, ⟨Finset.filter_subset _ _, fun β hβ => ?_⟩,
    ⟨core_arithmetic_ne_zero_lem_264, μ1⟩, fun β hβ => ?_⟩
  · simp only [Finset.mem_filter (s := S'.coreArithmeticDef_324), hβ, (ha β hβ).1, true_and]
    exact (ha β hβ).2
  · obtain ⟨a1, a2⟩ := Finset.mem_filter.mp hβ
    have a3 := (ha β a1).2.mp a2
    have l1 := h.len _ (en β a1)
    have sqrtNormIntegralDef := h.len _ (en _ (ha β a1).1)
    have n1 := (Finset.mem_filter.mp a1).1
    rw [if_pos a2] at l1
    rw [if_neg a3] at sqrtNormIntegralDef
    rw [core_arithmetic_ne_zero_lem_70 _ (Finset.mem_filter.mp (ha β a1).1).1, if_neg a3, core_arithmetic_ne_zero_lem_70 β n1, if_pos a2, ComplexAnalyticNs64.log_card_sum_le_lem]
    have := ((T.loc.coord L Ω F t hB X b S M hM _).2.2.2 (sk.2.2.2.1 _ ((nd β).mp n1) (h.two _ a2)).1).1
    exact ⟨sqrtNormIntegralDef, by linarith⟩

end Arithmetic2.Parshin.Loc
