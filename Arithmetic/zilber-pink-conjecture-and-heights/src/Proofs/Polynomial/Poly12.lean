import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation92
import Proofs.MvPolynomial.MvpolyPolyMatrixLe36
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq38
import Proofs.MvPolynomial.MvpolyPolySubmoduleExists
import Proofs.MvPolynomial.MvpolyPolyRingHom90
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyIff6
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162
open aux_sym_2639.aux_sym_1633

theorem aux_sym_5542 : mvpolyTendstoNhdsDef_3 := MvpolyPolyNs53.nhds_dist_ne_of_mvpoly_lem

theorem aux_lem_18154 : auxDef_12685 := fun d J => AuxNs5620.mvpoly_complex_ne_zero_of_poly_lem_5 (fun _ _ _ aux_sym_849 z h => ⟨_, Polynomial.leadingCoeff_ne_zero.2 aux_sym_849,
  aux_le_lem_5283 aux_sym_849 z h _ (.inl rfl), aux_le_lem_5283 aux_sym_849 z h _ (.inr rfl)⟩) d J fun _ => card_le_of_mvpoly_lem_16 le_rfl

theorem aux_lem_1634 : intermediateFieldNumberFieldFinrankDef_30 := fun n => by
  obtain ⟨c, h⟩ := aux_sym_7598 n
  refine ⟨n * n + n + 4 + (2 * c + 3), fun k X b fd hX hb => ?_⟩
  obtain ⟨s, s0, s1, s2⟩ := h k b X fd (by linarith) fun i => ⟨(hb i).1, (hb i).2.imp fun d e => ⟨e.1, by
    rintro _ (rfl | rfl)
    exacts [e.2.1, e.2.2]⟩⟩
  obtain ⟨r, aux_sym_1319, aux_sym_6612, r1, r2, aux_sym_1252⟩ := AuxNs2621.aux_lem_18527 (fun L _ _ => ring_hom_complex_eq_lem_27) k b s fd hX (fun i => (hb i).1) s0 s1 s2
  exact ⟨r, aux_sym_1319, aux_sym_6612, r1, r2, fun p v => aux_sym_1252 p v.ν v.σ v.aux_sym_2268 v.hp.1 (v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 v.hp.1.one_lt)))
    fun a => (v.fr a).2⟩
end aux_sym_6671.aux_sym_5162
