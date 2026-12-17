import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHomLe
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs776
open IntermediateField GT Set MvPolynomial
theorem aux_decl_35 (aux_sym_2134 : AuxNs2186.auxDef_4428) : AuxNs2186.AuxNs3998 := by
  rintro le ⟨G, cG, hG⟩ ⟨G', h_step_37611, hG'⟩
  obtain ⟨c, cc, lc, hc⟩ := aux_sym_110 le
  obtain ⟨m, cm, hm⟩ := le
  refine ⟨⟨_, aux_decl_363 cm, fun n w hw k K _ _ _ _ z D aux_sym_3431 gt tb du => ?_⟩, ⟨_, cG.comp cc, fun k L _ _ _ _ _ σ N X ξ l aux_sym_1771 ge top => ?_⟩,
    ⟨_, h_step_37611.comp cc, fun k L _ _ _ _ _ σ N X ξ l aux_sym_1771 ge top W _ _ gt => aux_sym_1184 fun j => ?_⟩⟩
  · have g := aux_sym_2134 k K gt.1 (Fin n) z D ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩ aux_sym_3431 (m n) (hm n).1
      ((hm n).2 k K aux_sym_3431 (tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin n)).le gt) w (by rwa [Fintype.card_fin])
    refine top_unique ((Eq.ge g).trans (adjoin.mono _ _ _ ?_))
    rintro _ ⟨a, p, b, q, rfl⟩
    exact ⟨a, b, AuxNs2186.AuxNs5783.aux_decl_305 (aux_sym_9017.aux_iff_lem_279.1 p), AuxNs2186.AuxNs5783.aux_decl_305 (aux_sym_9017.aux_iff_lem_279.1 q), rfl⟩
  · exact (encard_le_encard fun W gt => hc σ N l ξ W.val (fun _ => top.ge mem_top) gt).trans (hG k L (c σ) N X ξ (l.trans (lc σ)) (aux_sym_23 (lc σ) aux_sym_1771) ge top)
  · exact hG' k L (c σ) N X ξ (l.trans (lc σ)) (aux_sym_23 (lc σ) aux_sym_1771) ge top W (hc σ N l ξ j (fun _ => top.ge mem_top) gt)
end AuxNs2186.AuxNs776
