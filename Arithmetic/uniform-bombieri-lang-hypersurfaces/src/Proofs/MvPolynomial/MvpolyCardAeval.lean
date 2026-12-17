module
public import Proofs.NumberField.NumberFieldPlaceMvpoly87
public import Proofs.NumberField.NumberFieldMvpolyLog6
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6159
open aux_sym_4157 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.AuxNs1934 aux_sym_5167.AuxNs890.aux_sym_7242

theorem aux_lem_7991 : auxDef_2680 := by
  classical
  intro G G' h_step_26368 h_step_4500 hC h_step_26073 g P T h_step_55255 F _ y hy
  have hG := h_step_26368.1
  let E : AuxNs1828 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := h_step_55255.2.1 }
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T (h_step_55255.2.1.injective.of_comp)
  have hM : P.M ≤ g := le_trans (Nat.le_add_right _ _) h_step_55255.1
  have hcard : Fintype.card E.τ ≤ g + 1 := by
    show Fintype.card (Fin P.n) ≤ g + 1
    rw [Fintype.card_fin]; omega
  obtain ⟨hfin, h_step_35042⟩ := hC E (g + 1) hcard
  have h1 : g + 1 ≤ G^[1] g := hG.aux_sym_117 g
  have h2 : G (g + 1) ≤ G^[2] g := hG.aux_le_lem_6 h1
  have h3 : G (G (g + 1)) ≤ G^[3] g := hG.aux_le_lem_6 h2
  have h4 : G (G (G (g + 1))) ≤ G^[4] g := hG.aux_le_lem_6 h3
  have hg1 : g + 1 ≤ G (g + 1) := (Nat.le_add_right _ 2).trans (hG.aux_le_lem_2123 _)
  have aux_sym_10797 : E.AuxStruct302 (G (g + 1)) P.x := by
    refine ⟨hcard.trans hg1, ?_, fun l => aux_sym_10705 (by omega) (h_step_55255.2.2.1 l)⟩
    rw [Fintype.card_fin]; omega
  have h_step_34634 : AuxNs1384 (G (g + 1)) E.y hfin.toFinset := by
    refine ⟨?_, fun x hx => aux_sym_10705 hg1 ((Set.Finite.mem_toFinset hfin).mp hx)⟩
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact h_step_35042
  obtain ⟨h, h_step_37174, aux_sym_8602, aux_sym_2202⟩ := h_step_26073 E _ (Fin (P.M + 1)) P.x hfin.toFinset aux_sym_10797 P.intermediate_field_fld_3 h_step_34634
  by_cases hyh : aeval y h = 0
  · obtain ⟨H, h_step_8519, h_step_14151, h_step_21811⟩ := h_step_4500.2.2.2.2.2.2.2.2.1 E (G (G (g + 1))) (Fin (P.M + 1)) P.x T h rfl
      (fun l => aux_sym_10705 ((by omega : g ≤ g + 1).trans (hg1.trans ((Nat.le_add_right _ 2).trans
        (hG.aux_le_lem_2123 _)))) (h_step_55255.2.2.1 l)) h_step_37174 aux_sym_8602
    exact Or.inl ⟨H, h_step_8519, aux_sym_6714 (h_step_26368.le h4 (by norm_num)) h_step_14151, h_step_21811 F y hy hyh⟩
  · obtain ⟨z, h_step_50332, hzx⟩ := aux_sym_2202 F y hy hyh
    refine Or.inr ⟨z, fun f hf => h_step_50332 f ((Set.Finite.mem_toFinset hfin).mpr ?_), funext fun b => (hzx b).2⟩
    exact aux_sym_10705 (Nat.le_succ g) hf

end aux_sym_5167.aux_sym_6159
