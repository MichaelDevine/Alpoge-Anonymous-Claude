import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.MvPolynomial.MvpolyMatrixComplexMem

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.E
open MvPolynomial aux_sym_4970.AuxStruct245 aux_sym_4970.MvpolyComplexNs9 aux_sym_4033.aux_sym_7037 aux_sym_4033.aux_sym_7037.aux_sym_10384 aux_sym_8298

theorem aux_lem_11777 : LogStruct8 → mvpolyComplexCoeffDef_10 → mvpolyMatrixDetDef_26 → matrixComplexDef_20 → auxDef_1988 detCoeffDef := by
  intro f aux_sym_2417 _ pl Γ D k hs hN _ _ _ _ _ hT hk hG hy hg E _
  have K := f.toAuxStruct41
  have t := aux_sym_7006 K hN
  have hF := (pl Γ _ _ hs hN).1 _ hG
  have p := (pl Γ _ _ hs hN).2 _ hF
  have aux_sym_5944 := (aux_sym_2417.1 Γ _ (aux_sym_7006 K hT)).1 _ hy
  have c := (aux_sym_2417.1 Γ _ (aux_sym_10172 K (aux_sym_7006 K (aux_lem_11114 K hs (aux_sym_2745 1))) t)).2
  have a1 := aux_decl_457 K (f.more.2.2.2 Γ _ _ hN hg)
  have aux_sym_6135 : aux_sym_4950 Γ fun z => ∀ i j, aux_sym_9507 (k z) (D z).y ((D z).g i j) := by
    refine aux_sym_5436 K t fun Δ σ m i hi => aux_sym_5436 K (aux_sym_9633 K m t :) fun Θ τ m' j hj => ?_
    have M := aux_decl_406 K m m'
    exact ((f.fld_1182 Θ _ (aux_sym_9633 K M (aux_sym_7006 K hT) :) _ _ _ (aux_sym_4826 K M hk :) (aux_sym_1632 K M hy :)
      (e2 K M (g := fun z => (D z).g) hg (aux_sym_2382 K m' hi :) hj :)).2.2 :)
  exact (aux_decl_375 K a1 (aux_decl_375 K p.2.2 (aux_decl_375 K (c _ _ _ aux_sym_5944 hF hk).1 (aux_decl_375 K (c _ _ _ aux_sym_5944 (p.1 (fun z => (D z).g) hg).1 hk).1 aux_sym_6135))) :)

end aux_sym_7646.E
