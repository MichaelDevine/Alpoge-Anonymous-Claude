import Statements.ShafarevichVarieties
import Proofs.General.AuxLemmas165

theorem AuxNs1792.aux_eq_lem_11606 :
    @ShafarevichVarieties.SmoothHypersurfaces.IsSmoothForm = @_root_.aux_sym_4033.mvpolyDef_82 ∧
    @ShafarevichVarieties.SmoothHypersurfaces.subst = @_root_.aux_sym_4033.subst ∧
    @ShafarevichVarieties.SmoothHypersurfaces.Quantitative.GoodReduction = @_root_.aux_sym_4033.AuxNs305.AuxNs919 ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.cond = @_root_.aux_sym_4033.AuxNs954.aux_decl_449 ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.Szpiro = @_root_.aux_sym_4033.AuxNs954.auxDef_4835 ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.Count = @_root_.aux_sym_4033.AuxNs954.AuxNs20 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem AuxNs1792.aux_sym_1626 : ShafarevichVarieties.Hypersurfaces = ((type_of% @HypersurfaceBounds.aux_decl_297) ∧ (type_of% @HypersurfaceBounds.aux_sym_4823)) :=
  rfl

theorem AuxNs1792.aux_sym_8590 : ShafarevichVarieties.Hypersurfaces :=
  AuxNs1792.aux_sym_1626.mpr ⟨HypersurfaceBounds.aux_decl_297, HypersurfaceBounds.aux_sym_4823⟩
