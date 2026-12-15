import Proofs.ArtinGalois.ArtinGaloisNs238SumEq20
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.ArtinGaloisNs238
open IntermediateField GT Set MvPolynomial
theorem submoduleMvpolyPolyDef (matrix_linear_exists_lem_284 : UniformPoints2.IsCardEqPred4) : UniformPoints2.PolynomialRingsNs1370 := by
  rintro le ⟨G, cG, hG⟩ ⟨G', h_computable_hyp_64, hG'⟩
  obtain ⟨c, cc, lc, hc⟩ := sum_eq_lem_20 le
  obtain ⟨m, cm, hm⟩ := le
  refine ⟨⟨_, IsCoreArithmeticLePred4 cm, fun n w hw k K _ _ _ _ z D polynomial_rings_eq_lem_2166 gt tb du => ?_⟩, ⟨_, cG.comp cc, fun k L _ _ _ _ _ σ N X ξ l matrix_linear_le_lem_368 ge top => ?_⟩,
    ⟨_, h_computable_hyp_64.comp cc, fun k L _ _ _ _ _ σ N X ξ l matrix_linear_le_lem_368 ge top W _ _ gt => mvpolyPolySuppDef_10 fun j => ?_⟩⟩
  · have g := matrix_linear_exists_lem_284 k K gt.1 (Fin n) z D ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩ polynomial_rings_eq_lem_2166 (m n) (hm n).1
      ((hm n).2 k K polynomial_rings_eq_lem_2166 (tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin n)).le gt) w (by rwa [Fintype.card_fin])
    refine top_unique ((Eq.ge g).trans (adjoin.mono _ _ _ ?_))
    rintro _ ⟨a, p, b, q, rfl⟩
    exact ⟨a, b, UniformPoints2.ArtinGaloisNs2656.matrixDef_8 (UniformBounds.submodule_iff_lem_30.1 p), UniformPoints2.ArtinGaloisNs2656.matrixDef_8 (UniformBounds.submodule_iff_lem_30.1 q), rfl⟩
  · exact (encard_le_encard fun W gt => hc σ N l ξ W.val (fun _ => top.ge mem_top) gt).trans (hG k L (c σ) N X ξ (l.trans (lc σ)) (core_arithmetic_prop_lem_2 (lc σ) matrix_linear_le_lem_368) ge top)
  · exact hG' k L (c σ) N X ξ (l.trans (lc σ)) (core_arithmetic_prop_lem_2 (lc σ) matrix_linear_le_lem_368) ge top W (hc σ N l ξ j (fun _ => top.ge mem_top) gt)
end UniformPoints2.ArtinGaloisNs238
