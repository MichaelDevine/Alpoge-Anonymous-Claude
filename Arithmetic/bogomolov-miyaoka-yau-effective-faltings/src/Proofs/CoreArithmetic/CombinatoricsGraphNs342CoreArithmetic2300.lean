import Proofs.ArtinGalois.CombinatoricsGraphNs342SchemesCurvesEq
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticNePart4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open Module
open scoped NNReal Classical

theorem core_arithmetic_prop_lem_2300 {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S S' : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S}
    {M' : ComplexAnalyticNs64 Ω F S'} {e : S.CoreArithmeticNs3758 ≃ S'.CoreArithmeticNs3758} (h : M.ComplexAnalyticAnalysisNs M' e) : M'.ComplexAnalyticAnalysisNs M e.symm := by
  intro β'
  obtain ⟨β, rfl⟩ := e.surjective β'
  rw [e.symm_apply_apply]
  exact ⟨(h β).1.symm, fun f hf => ⟨((h β).2 f ((h β).1 ▸ hf)).1.symm, ((h β).2 f ((h β).1 ▸ hf)).2.symm⟩⟩

theorem artin_galois_eq_lem_3304 : IsCoreArithmeticEqPred48 := by
  intro G K hS h_exp_hyp_50 L Ω F _ _ _ _ _ _ t hB X b
  have hC := G.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hR := G.val_fld_1726.mean L Ω t hB
  have det_eq_lem_278 : ∀ (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S), CoreArithmeticNs2878 b.1 M → ∀ (S' : MatrixLinearNs2202 L) (M' : ComplexAnalyticNs64 Ω F S'), CoreArithmeticNs2878 b.1 M' →
      ∀ e, M.ComplexAnalyticAnalysisNs M' e → ∀ γ x, M'.Over x (e γ) → M.Over x γ := by
    intro S M hM S' M' hM' e he γ x hx
    by_contra hn
    obtain ⟨δ, hδ⟩ := e.surjective (S'.matrix_linear_eq_lem_3368 (e γ))
    obtain ⟨a, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := hS L Ω F t hB X b S M hM (M.sp x) γ {δ} (fun h => hn (h ▸ M.core_arithmetic_iff_lem_880 x))
      fun h => hn (h ▸ M.core_arithmetic_iff_lem_572.mpr (M.core_arithmetic_iff_lem_880 x))
    have coreArithmeticDef_1982 : a ∈ M'.CoreArithmeticNs16 (e γ) := by
      refine ⟨fun y hy => ?_, (he γ).1 ▸ a1 _, by rw [← hδ, (he δ).1]; exact a1 _⟩
      obtain ⟨ε, h1, h2⟩ := h_exp_hyp_50 L Ω F t hB X b S M hM S' M' hM' e he y
      refine (a2 ε ?_).1 y h1
      rcases M'.witt_subspace_eq_lem_1676 hy h2 with h | h
      · exact .inr (.inr (.inr (e.injective h)))
      · exact .inr (.inl (Finset.mem_singleton.mpr (e.injective (h.trans hδ.symm))))
    have v1 := ((K.fill L Ω F t hB X b S M hM).value _ a (a2 _ (.inr (.inr (.inl rfl))))).2 x (M.core_arithmetic_iff_lem_880 x)
    have v2 := ((K.fill L Ω F t hB X b S' M' hM').value _ a coreArithmeticDef_1982).2 x hx
    rw [((he γ).2 a (a1 _)).2, polynomial_rings_le_lem_1128, map_one] at v2
    rw [a3, map_zero, sub_zero, CombinatoricsGraphDenseNs.combinatorics_graph_eq_lem_4692 _ v2] at v1
    exact lt_irrefl _ v1
  intro S M hM S' M' hM' e he
  have matrix_linear_eventually_lem_124 : ∀ β x, M'.Over x (e β) ↔ M.Over x β := fun β x => ⟨det_eq_lem_278 S M hM S' M' hM' e he β x, fun h =>
    det_eq_lem_278 S' M' hM' S M hM e.symm (core_arithmetic_prop_lem_2300 he) (e β) x (by rwa [e.symm_apply_apply])⟩
  intro β
  have op : e (S.matrix_linear_eq_lem_3368 β) = S'.matrix_linear_eq_lem_3368 (e β) := by
    obtain ⟨x, hx⟩ := (K.fill L Ω F t hB X b S M hM).core_arithmetic_le_of_exp_norm_lem β
    have h1 := (matrix_linear_eventually_lem_124 β x).mpr hx
    rcases M'.witt_subspace_eq_lem_1676 h1 ((matrix_linear_eventually_lem_124 _ x).mpr (M.core_arithmetic_iff_lem_572.mpr hx)) with h | h
    · obtain ⟨δ, hδ⟩ := e.surjective (S'.matrix_linear_eq_lem_3368 (e β))
      rcases M.witt_subspace_eq_lem_1676 hx ((matrix_linear_eventually_lem_124 δ x).mp (hδ ▸ M'.core_arithmetic_iff_lem_572.mpr h1)) with h' | h'
      · rw [h, ← hδ, h']
      · rw [← hδ, h']
    · exact h
  refine ⟨matrix_linear_eventually_lem_124 β, op, ?_⟩
  have x1 := (K.coord L Ω F t hB X b S M hM β).2.2.1
  have core_arithmetic_le_lem_5742 := (K.coord L Ω F t hB X b S' M' hM' (e β)).2.2.1
  rw [(he β).1] at core_arithmetic_le_lem_5742
  unfold ComplexAnalyticNs64.mvpolyPolySuppDef
  rw [← op, (he (S.matrix_linear_eq_lem_3368 β)).1]
  by_cases hβ : β ∈ S.convexMeasureDef_14
  swap
  · rw [S.core_arithmetic_iff_lem_156.mp hβ, x1, core_arithmetic_le_lem_5742]
  have hβ' : e β ∈ S'.convexMeasureDef_14 := S'.inj_iff_lem_34.mpr fun h => S.inj_iff_lem_34.mp hβ (e.injective (op.trans h))
  have nz : ∀ {a}, M.v β.1 a = 1 → a ≠ 0 := fun h e => by simp [e] at h
  have hV := hM.toCoreArithmeticNs1792
  have u1 : M.v β.1 (M'.par (e β) / M.par β) = 1 := by rw [map_div₀, x1, core_arithmetic_le_lem_5742, div_one]
  have core_arithmetic_eq_lem_20322 := (hV.core_arithmetic_iff_lem_1046 u1.le).mp u1
  have wittMvpolyPolyDef_84 : β.2.nat_deg_exists_lem (M.red β.1 (M'.par (e β) / M.par β)) = 0 := by
    rw [hV.core_arithmetic_eq_lem_23342 core_arithmetic_le_lem_5742.le x1, β.2.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 ((hV.core_arithmetic_iff_lem_1046 core_arithmetic_le_lem_5742.le).mp core_arithmetic_le_lem_5742) ((hV.core_arithmetic_iff_lem_1046 x1.le).mp x1),
      ← ((he β).2 _ core_arithmetic_le_lem_5742.le).1, (hM'.par _).2.1, (hM.par β).2.1, sub_self]
  have convexMeasureDef_642 := (β.2.core_arithmetic_iff_lem_16 hC core_arithmetic_eq_lem_20322 (.inr wittMvpolyPolyDef_84.ge)).mpr wittMvpolyPolyDef_84
  have l1 := β.2.core_arithmetic_eq_lem_11278 hC (a := M.red β.1 (M'.par (e β) / M.par β)) (.inr wittMvpolyPolyDef_84.ge)
  generalize β.2.val (M.red β.1 (M'.par (e β) / M.par β)) = l at convexMeasureDef_642 l1
  have lb := b.core_arithmetic_le_lem_50 (inv_ne_zero convexMeasureDef_642)
  have one := K.unit L Ω F t hB X b S M hM β (algebraMap L Ω l⁻¹ • (M'.par (e β) / M.par β)) (fun x hx => by
    rw [Algebra.smul_def, x.matrix_linear_eq_lem_1704 hC.val_eq_lem_308 hC.val_fld_270 ((map_ne_zero _).mpr (inv_ne_zero convexMeasureDef_642)),
      x.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 (nz core_arithmetic_le_lem_5742) (nz x1), (K.clear L Ω F t hB X b S M hM β).2.1 hβ x hx,
      (K.clear L Ω F t hB X b S' M' hM' _).2.1 hβ' x ((matrix_linear_eventually_lem_124 β x).mpr hx), sub_self])
    (by rw [hV.core_arithmetic_le_lem_834, lb, u1, one_mul]) (by
      have := β.2.matrix_linear_le_lem_176 hC.val_eq_lem_308 (β.2.artin_galois_eq_lem_1500 hC.val_fld_270 l⁻¹) l1
      rwa [zero_add, mul_sub, ← map_mul, inv_mul_cancel₀ convexMeasureDef_642, map_one, ← hV.core_arithmetic_eq_lem_22518 lb.le u1.le] at this)
  have w := one.combinatorics_graph_mem_lem_92
  rw [hV.core_arithmetic_le_lem_834, lb, one_mul, map_div₀, div_eq_one_iff_eq ((map_ne_zero _).mpr (nz x1))] at w
  rw [w]

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
