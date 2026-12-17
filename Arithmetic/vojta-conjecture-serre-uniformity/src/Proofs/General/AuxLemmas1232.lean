module

public import Proofs.NumberField.NumberFieldPlaceMvpoly14
public import Proofs.NumberField.NumberFieldPlaceMvpoly28
public import Proofs.NumberField.NumberFieldPlaceLogLe
public import Proofs.MvPolynomial.MvpolyMatrixFinset
public import Proofs.NumberField.NumberFieldPlaceFinrankLe7
public import Proofs.NumberField.NumberFieldPlaceMvpolyLe11
public import Proofs.General.AuxLemmas63
public import Proofs.IntermediateField.IntermediateFieldDerivationPoly6

@[expose] public section

namespace aux_sym_5167.AuxNs105.AuxNs2938.aux_sym_8946
open aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.aux_sym_8946 aux_sym_5167.V.aux_sym_7037.Field

theorem aux_lem_4506 (aux_sym_8186 : auxDef_9374) (h_step_2144 : AuxNs510) (h_step_41866 : AuxNs3416)
    (h_step_36777 : AuxNs6760) (aux_sym_8184 : AuxNs6318) (frames : auxDef_4750)
    (aux_sym_8315 : auxDef_10179) (aux_sym_7738 : auxDef_1643) (aux_sym_7374 : auxDef_11156)
    (aux_sym_10641 : AuxNs971) (aux_sym_10934 : AuxNs1745) (aux_sym_3533 : AuxNs5556) (aux_sym_10853 : auxDef_838)
    (h_step_41084 : auxDef_12539) (aux_sym_9625 : auxDef_9880) (aux_sym_432 : auxDef_12287)
    (aux_sym_10294 : AuxNs5655) (aux_sym_8142 : AuxNs5156) (cover : auxDef_11587)
    (aux_sym_1833 : AuxNs900) (aux_sym_4057 : auxDef_12237) : auxDef_4969 := by
  intro G G' aux_sym_5952 h_step_4500 h_step_44478
  obtain ⟨good, hG'⟩ := aux_sym_5952
  have hL := aux_sym_8186 G good
  have lift : ∀ i j, i < j → Lift G^[99 ^ i] G^[99 ^ j] := hL.2.2.2.2.2.2.2.1
  have h_step_33786 : ∀ i ≤ 99, ∀ b, G^[99 ^ i] b ≤ aux_sym_1727 G b := hL.2.2.2.2.2.2.2.2.1
  have top : ∀ i < 99, Lift G^[99 ^ i] G' := fun i hi =>
    ⟨(lift i (i + 1) (by omega)).1, fun b =>
      ((lift i (i + 1) (by omega)).2 b).trans ((h_step_33786 (i + 1) (by omega) b).trans (by simpa using hG' b))⟩
  have above : ∀ i b, G b ≤ G^[99 ^ i] b := fun i b => by
    simpa using hL.2.2.2.1 1 (99 ^ i) b b (Nat.one_le_pow _ _ (by norm_num)) le_rfl
  have sz : ∀ i, AuxNs32.AuxNs263 G^[99 ^ i] := fun i => h_step_4500 _ (above i)
  have aux_sym_8261 : ∀ i, numberFieldMvpolyCardDef G^[99 ^ i] := fun i => h_step_44478 _ (above i)
  have aux_sym_5010 := h_step_2144 _ _ (lift 1 2 (by norm_num))
  have aux_sym_4050 := h_step_41866 _ _ (lift 1 2 (by norm_num))
  have h_step_39363 := frames AuxNs296.aux_lem_24686 _ _ (lift 2 3 (by norm_num)) aux_sym_5010 aux_sym_4050 (aux_sym_8261 2)
  have hq3 := h_step_2144 _ _ (lift 1 3 (by norm_num))
  have h_step_45214 := aux_sym_8315 _ _ (lift 3 4 (by norm_num)) hq3 h_step_39363
  have h_step_42187 := aux_sym_10641 AuxNs417.aux_lem_15452 _ _ (lift 4 5 (by norm_num)) h_step_45214
    (aux_sym_7738 _ _ (lift 1 4 (by norm_num))) (aux_sym_7374 _ _ (lift 1 4 (by norm_num)))
  have h_step_25071 := aux_sym_3533 aux_sym_10934 _ _ (lift 5 6 (by norm_num)) h_step_42187
  have h_step_16494 := aux_sym_432 _ _ (lift 5 6 (by norm_num)) (aux_sym_9625 _ _ (lift 4 5 (by norm_num)) (sz 4))
  have h_step_19514 := aux_sym_8184 _ _ (lift 2 3 (by norm_num)) (sz 2) aux_sym_5010
  have h_step_46614 := aux_sym_8142 _ _ (lift 3 4 (by norm_num)) (sz 3) h_step_19514 h_step_39363
  have h_step_35170 := aux_sym_1833 AuxNs6103.aux_lem_24285 AuxNs6103.aux_lem_6597 _ _ (top 4 (by norm_num)) (sz 4)
    (h_step_36777 _ _ (lift 3 4 (by norm_num)) (sz 3)) (cover _ _ (lift 3 4 (by norm_num)) (sz 3)) h_step_46614
  exact ⟨frames AuxNs296.aux_lem_24686 _ _ (top 2 (by norm_num)) aux_sym_5010 aux_sym_4050 (aux_sym_8261 2), aux_sym_3533 aux_sym_10934 _ _ (top 5 (by norm_num)) h_step_42187,
    aux_sym_10853 _ _ (top 4 (by norm_num)) h_step_45214, h_step_41084 _ _ (top 5 (by norm_num)) (aux_sym_10853 _ _ (lift 4 5 (by norm_num)) h_step_45214),
    aux_sym_10294 _ _ (top 6 (by norm_num)) h_step_16494 h_step_25071, aux_sym_4057 AuxNs5957.aux_sym_1777 AuxNs5957.aux_lem_4631 G' h_step_35170⟩

end aux_sym_5167.AuxNs105.AuxNs2938.aux_sym_8946
