import Proofs.ArtinGalois.CoreArithmeticNs1968MatrixLinearNs1736
import Proofs.MatrixLinear.PolynomialRingsNs402CardSuppLe
import Proofs.ArtinGalois.PolynomialRingsNs402ArtinGaloisEq
import Proofs.MatrixLinear.MatrixLinearNs1608PolynomialRingsEq
import Proofs.PolynomialRings.ArtinGaloisNs2568ArtinGaloisNs1780
import Proofs.ArtinGalois.ArtinGaloisNs1148TensorLiouvilleLe
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968
open PolynomialRingsNs606.PolynomialRingsNs402

theorem core_arithmetic_eq_lem_12542 : ArtinGaloisStruct616 := MatrixLinearNs1608.matrix_linear_prop_of_mvpoly_poly_lem_412

theorem core_arithmetic_eq_lem_14030 : IsMatrixLinearExistsPred574 := fun d J => ArtinGaloisNs2568.mvpoly_poly_coeff_ne_zero_lem_30 (fun _ _ _ artinGaloisDef_144 z h => ⟨_, Polynomial.leadingCoeff_ne_zero.2 artinGaloisDef_144,
  mvpoly_poly_card_le_lem_34 artinGaloisDef_144 z h _ (.inl rfl), mvpoly_poly_card_le_lem_34 artinGaloisDef_144 z h _ (.inr rfl)⟩) d J fun _ => card_supp_le_of_tot_deg_lem_6 le_rfl

theorem core_arithmetic_eq_lem_1130 : IsDiscrFinrankLogExistsPred18 := fun n => by
  obtain ⟨c, h⟩ := artin_galois_eq_lem_7136 n
  refine ⟨n * n + n + 4 + (2 * c + 3), fun k X b fd hX hb => ?_⟩
  obtain ⟨s, s0, s1, s2⟩ := h k b X fd (by linarith) fun i => ⟨(hb i).1, (hb i).2.imp fun d e => ⟨e.1, by
    rintro _ (rfl | rfl)
    exacts [e.2.1, e.2.2]⟩⟩
  obtain ⟨r, sum_exists_of_lin_indep_lem, abelianHeightsDef_526, r1, r2, matrix_linear_le_lem_238⟩ := ArtinGaloisNs1148.sum_eq_zero_lem_152 (fun L _ _ => artin_galois_eq_lem_8568) k b s fd hX (fun i => (hb i).1) s0 s1 s2
  exact ⟨r, sum_exists_of_lin_indep_lem, abelianHeightsDef_526, r1, r2, fun p v => matrix_linear_le_lem_238 p v.ν v.σ v.sum_le_lem_288 v.hp.1 (v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 v.hp.1.one_lt)))
    fun a => (v.fr a).2⟩
end PureShimura.CoreArithmeticNs1968
