import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly109
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq48
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly60
import Proofs.MvPolynomial.MvpolyIdealLocalizationNonempty2
import Proofs.MvPolynomial.MvpolyIdealFinsetEq8
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs3811.Y
open MvPolynomial IntermediateField Set
open AuxNs5946 (aux_sym_7787)

theorem aux_sym_1023 (aux_sym_4176 : AuxNs2186.Y.mvpolyCoeffOptionDef_4) (aux_sym_752 : AuxNs2186.Y.auxDef_8236) (pow : aux_sym_9017.auxDef_12860) (sub : aux_sym_9017.auxDef_6731) (down : aux_sym_9017.AuxNs5791) (aux_sym_5331 : AuxNs5378.auxDef_4762) (aux_sym_3597 : AuxNs5378.aux_sym_1728)
    (h_step_40174 : AuxNs5378.mvpolyIdealOptionDef) (ids : AuxNs5378.auxDef_7507) : AuxNs2186.Y.auxDef_5232 := by
  intro aux_sym_3308 wp
  obtain ⟨C₁, aux_sym_8407, aux_sym_4176⟩ := aux_sym_4176 aux_sym_3308
  obtain ⟨C₂, aux_sym_6691, aux_sym_752⟩ := aux_sym_752
  refine ⟨_, fun _ => le_rfl, fun s => ?_⟩
  intro K ι _ _ _ _ _ N T η n hT aux_sym_10448 hd
  obtain ⟨_, L, _, _, ξ, a', b', W, hξ, -, -, hW, nb, gt⟩ := hd
  have le : W ≤ adjoin K (range ξ) := hW.trans_le (aux_sym_10745 ξ a' b')
  clear hW
  obtain ⟨a, ha, a0, rfl⟩ := aux_sym_4176 s K ι N T η n hT L ξ hξ W le gt
  obtain ⟨B, g, G, hB, hg, hG, hC⟩ := aux_sym_4440 AuxNs5879.W.aux_sym_9453 (aux_sym_8407 s)
  obtain ⟨Ω, F, _, _, _, _, _, _, _, _, cl, al, _, e, aux_sym_7413, rfl⟩ := aux_sym_363 η
  obtain ⟨R, M, _, _, _, _, _, _, _, _, _, _, ρ, j, q, d, t, y, z, θ, ω, w, e', rfl, top, hX, aux_sym_3431, fr, tt, h_step_16665, c1, c2, tb, aux_sym_3939, h_step_13731,
    ⟨P, P0, aux_sym_2935, aux_sym_2418⟩, hw, eq, gt', h_step_654⟩ := pre aux_sym_5331 aux_sym_3597 h_step_40174 ids down F aux_sym_7413 aux_sym_10448 n hT hξ ha a0 gt nb hB hg hG
  obtain ⟨r, aux_sym_6612, h1, h2, -⟩ := AuxNs3107.V.lead tb.1 P0 aux_sym_2935 aux_sym_2418
  obtain ⟨D, d', u, θ', P', d0, aux_sym_10916, aux_sym_8463, hx, p0, aux_sym_2, l⟩ := aux_sym_752 (AuxNs5378.U 3 G + 2) aux_sym_7787 Ω R F M (Fin d) (Fin (N + 1) ⊕ ι) j q t y ω w e' cl al aux_sym_3431 fr
    tt h_step_16665 ⟨c1, tb, aux_sym_3939, θ, h_step_13731, r.1, fun z => aux_sym_6612 (Subtype.ext z), AuxNs3107.V.aux_iff_lem_501.2 ⟨h1, Fin.forall_fin_one.2 h2⟩⟩ c2 hw eq gt' h_step_654
  obtain ⟨ζ, h3, h4, h5⟩ := fin pow sub (fun E _ _ _ => AuxNs993.Y.aux_sym_240 Ω K E) aux_sym_7413 top aux_sym_3431 D d0 aux_sym_8463 (ack_pos 8 _)
    fun L _ _ _ _ => intermediate_field_exists_of_mvpoly_alg_hom_lem wp aux_sym_3431 tt aux_sym_10916 aux_sym_8463 hx p0 aux_sym_2 l L
  exact ⟨_, hC _ (aux_sym_6691 _), ζ, fun i => (hX _).1 (h3 i), fun x h => h4 x fun i => (hX _).2 (h i), h5⟩
end AuxNs2186.AuxNs3811.Y
