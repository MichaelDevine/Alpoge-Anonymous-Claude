import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly114
import Proofs.IntermediateField.IntermediateFieldDerivationMatrixNeZero4
import Proofs.IntermediateField.IntermediateFieldSubmoduleLinIndepEq3

set_option autoImplicit false
set_option linter.all false
namespace AuxNs2186.AuxNs5619.V
open IntermediateField Set Filter aux_sym_9017 aux_sym_9017.aux_sym_7871 AuxNs5267.aux_sym_2504.J AuxNs2028.AuxNs4716
open AuxNs5267.aux_sym_9203 (aux_sym_7723 aux_sym_7879 aux_sym_22)
open AuxNs5267.aux_sym_9203.aux_sym_10644
open AuxNs5946 (aux_sym_7787)

theorem aux_sym_4242 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (pow : aux_sym_9017.auxDef_12860) (aux_sym_7180 : aux_sym_9017.auxDef_12483) (aux_sym_8551 : aux_sym_9017.auxDef_13503) (aux_sym_2028 : AuxNs2186.V.auxDef_4074) : AuxNs2186.V.auxDef_4010 := by
  intro va Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_step_24963 tb hD aux_sym_3431 gt
  have : Algebra.IsAlgebraic ℚ aux_sym_7787 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨W, hW⟩ := AuxNs5267.aux_sym_9203.aux_lem_87 (k := aux_sym_7787)
  have := aux_sym_7755 aux_sym_7787 Ω
  have top := va (Fintype.card κ) Ω R (y ∘ (Fintype.equivFin κ).symm) (D ∘ (Fintype.equivFin κ).symm) hD.fg aux_sym_3431
    (hD.tb.comp_equiv _) (Matrix.ext fun a b => (hD.dual _ _).trans
      ((if_congr (Fintype.equivFin κ).symm.apply_eq_iff_eq rfl rfl).trans Matrix.one_apply.symm)) gt _ le_rfl
  have nm := aux_sym_373 (Fintype.card κ)
  have aux_sym_7933 : 0 < 2 ^ 2 ^ (Fintype.card κ + 12) := Nat.two_pow_pos _
  generalize 2 ^ 2 ^ (Fintype.card κ + 12) = l at top nm aux_sym_7933
  obtain ⟨g, z, aux_sym_6713, hz, aux_sym_3795, aux_sym_3994⟩ := aux_sym_6290 hD.fg hD.tb (aux_sym_4644 D l) (eq_top_iff.2 (top.ge.trans (adjoin.mono _ _ _ (by
    rintro _ ⟨a, b, ha, hb, rfl⟩
    exact ⟨a, aux_decl_305 _ ha, b, aux_decl_305 _ hb, rfl⟩)))) fun sj => aux_iff_lem_279.2 fun O o => (aux_sym_4826 o.1 sj o.2).elim
  obtain ⟨s, s1, F, ⟨hF, hM⟩, hh⟩ := aux_sym_2028 Ω R τ κ t y D h_step_24963 tb hD aux_sym_3431 gt W hW z l aux_sym_7933 g aux_sym_6713 (alg_hom_lem_93 tb aux_sym_3795) hz
  obtain ⟨r, ψ, h, li, hψ, h0, h1, H⟩ := aux_sym_216 aux_sym_7649 pow aux_sym_7180 h_step_24963 tb hD aux_sym_3431 hW (aux_sym_8551 Ω R hD.fg κ y D hD _).1 s1 hF hh hM
  refine ⟨_, Nat.succ_pos _, nm, r, ψ, aux_sym_5256 li aux_sym_3994 h0 (mul_one h ▸ h1 1 (Or.inl rfl)) fun i => h1 _ (Or.inr ⟨i, rfl⟩), hψ, ?_⟩
  rw [zero_add]
  exact H

end AuxNs2186.AuxNs5619.V
