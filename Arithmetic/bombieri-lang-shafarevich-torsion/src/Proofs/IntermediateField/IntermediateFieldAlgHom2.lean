import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly30
import Proofs.IntermediateField.IntermediateFieldSubmoduleAlgHom
import Proofs.Computability.ComputableLe4
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs776
open IntermediateField GT Set aux_sym_9017 aux_sym_9017.AuxNs4671
open AuxNs5946 (aux_sym_7787)
theorem aux_lem_1162 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_9054 : aux_sym_9017.AuxNs5791) (aux_sym_8860 : aux_sym_9017.auxDef_14185) (aux_sym_8551 : aux_sym_9017.auxDef_13503) {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero k] [Algebra aux_sym_7787 k] {n m : ℕ} (h : AuxNs2186.aux_sym_10576 n m)
    (aux_sym_3431 : AuxNs360 k K) (t : Algebra.trdeg k K = n) (gt : auxDef_13048 k K) : AuxNs34 k K m := by
  obtain ⟨k₁, K₁, fr, f₁, f₂, h_step_45994⟩ := AuxNs5970.aux_decl_200 aux_sym_7787 gt.1 aux_sym_3431
  have := aux_sym_7755 aux_sym_7787 k₁
  exact AuxNs2186.AuxNs5783.of_alg_hom_lem_195 aux_sym_7649 aux_sym_8860 aux_sym_8551 K₁.val h_step_45994 fr (h k₁ K₁ f₁ h_step_45994 (fr.2.symm.trans t) (aux_sym_9054 k₁ k K K₁ K₁.val f₂ fr gt))
theorem aux_lem_24660 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (sub : aux_sym_9017.auxDef_6731) (aux_sym_9054 : aux_sym_9017.AuxNs5791) (aux_sym_4751 : aux_sym_9017.auxDef_5391) (aux_sym_8860 : aux_sym_9017.auxDef_14185) (aux_sym_8551 : aux_sym_9017.auxDef_13503) : AuxNs2186.aux_decl_899 := by
  rintro ⟨f, cf, hf⟩
  obtain ⟨c, cc, hc⟩ := aux_sym_9406 (H := AuxNs2186.aux_sym_10576) (fun d m j aux_sym_3336 h k K _ _ _ _ _ fg aux_sym_3431 t gt => by
    have l := h k K fg aux_sym_3431 t gt
    obtain ⟨σ, _, _, z, D, aux_sym_4243, -⟩ := id l
    exact ((aux_sym_8551 k K aux_sym_4243.fg σ z D aux_sym_4243 m).2.2.2.2.1 l).1 j aux_sym_3336) cf hf
  refine ⟨c, cc, fun n => ⟨(hc n).1, fun k K _ _ _ _ aux_sym_3431 le gt => ?_⟩⟩
  obtain ⟨d, z, -, -, -, tb, -⟩ := gt.2
  have t : Algebra.trdeg k K = d := tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin d)
  obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra aux_sym_7787 F) := by
    have : Algebra.IsAlgebraic ℚ aux_sym_7787 := AlgebraicClosure.isAlgebraic ℚ
    exact ⟨AlgebraicClosure k, inferInstance, inferInstance,
      ⟨(IsAlgClosed.lift : aux_sym_7787 →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
  have := aux_sym_7755 k F
  obtain ⟨L, _, _, _, _, j, fr⟩ := aux_sym_4751.2 k K gt.1 F
  exact AuxNs2186.AuxNs5783.of_alg_hom_lem_207 aux_sym_7649 aux_sym_8860 aux_sym_8551 j gt.1 aux_sym_3431 fr (aux_lem_1162 aux_sym_7649 aux_sym_9054 aux_sym_8860 aux_sym_8551 ((hc n).2 d (Nat.cast_le.1 (t.ge.trans le))) (aux_sym_4751.1 k F L K j gt.1 aux_sym_3431 fr).1 (fr.2.trans t)
    (sub k F L K j gt (AuxNs3543.aux_lem_3165 j fr.1 gt.1) (AuxNs3543.aux_lem_24894 _ fr.1)))
end AuxNs2186.AuxNs776
