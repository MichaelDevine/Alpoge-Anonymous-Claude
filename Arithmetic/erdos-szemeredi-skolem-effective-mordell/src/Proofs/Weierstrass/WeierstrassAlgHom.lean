import Proofs.Scheme.SchemeWeierstrassNumberField2
import Proofs.Weierstrass.WeierstrassIntermediateFieldMvpoly
import Proofs.Weierstrass.WeierstrassMvpolyPolyNeZero
import Proofs.Weierstrass.WeierstrassMvpolyPoly

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open Dual AuxNs1944

theorem aux_lem_12501 : weierstrassNumberFieldDef_18 := by
  intro K _ W _
  haveI : (W.baseChange aux_sym_4014).IsElliptic :=
    inferInstanceAs (WeierstrassCurve.map W (algebraMap K aux_sym_4014)).IsElliptic
  obtain ⟨hprime, h_step_17180, hsmooth, h_step_5414⟩ := aux_lem_8475 (W.baseChange aux_sym_4014)
  obtain ⟨A, c, θ, -, hθ, hA⟩ := (AuxNs5699.of_mvpoly_prime_lem_6 hprime h_step_17180 hsmooth).aux_decl_447
    (aux_lem_17192 (W.baseChange aux_sym_4014) (fun P => P.point.out) fun P => (Quotient.out_eq P.point).symm)
  exact ⟨A, c, θ, AuxNs5699.eq_of_card_lem_11 A θ h_step_5414,
    fun R _ e y hy => (hA R e y hy).trans (AuxNs5699.mvpoly_alg_hom_iff_of_ring_hom_lem hprime h_step_17180 hsmooth e y),
    fun P => ⟨(θ P).point.out, hθ P, (Quotient.out_eq _).symm⟩⟩

end aux_sym_5167.aux_sym_6953.AuxNs4104
