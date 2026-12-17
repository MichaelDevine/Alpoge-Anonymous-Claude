import Proofs.MvPolynomial.MvpolyMatrixSubfield6
import Proofs.IntermediateField.IntermediateFieldMatrixIdeal
import Proofs.Derivation.DerivationPolyMatrixDefs
import Proofs.MvPolynomial.MvpolyPolyMatrix209
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyInjective4
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleIff4
import Proofs.MvPolynomial.MvpolyPolyMatrix214

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3000.aux_sym_9214
open aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 Matrix

theorem aux_sym_265 (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (cn : aux_sym_10665.auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_5355 : aux_sym_298.auxDef_229) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_6849 : F.aux_sym_11004) (aux_sym_1033 : F.auxDef_6035)
    (aux_sym_9575 : F.AuxNs4347) (aux_sym_2410 : aux_sym_6671.aux_sym_7922.auxDef_13982) (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (wo : aux_sym_298.complexDef_385) (wz : aux_sym_2902.auxDef_628) (aux_sym_8253 : aux_sym_2902.complexDef_375) (sl : aux_sym_10665.subalgebraComplexDef_3) (du : F.linIndepComplexCardDef)
    (aux_sym_9982 : AuxStruct23.auxDef_13616) (aux_sym_6886 : AuxStruct23.auxDef_11677) (pc : aux_sym_2902.aux_sym_5976) (hk : aux_sym_2902.aux_sym_7685) : aux_sym_67.G.aux_sym_10496 :=
  ⟨hc, ce, cn, aux_sym_1771, aux_sym_5355, aux_sym_10256, aux_sym_6849, aux_sym_1033, aux_sym_9575, aux_sym_2410, a2, wo, wz, aux_sym_8253, sl, du, aux_sym_9982, aux_sym_6886, pc, hk⟩
theorem aux_lem_13919 (c : aux_sym_2962.auxDef_12067) (h : ∀ S, AuxNs6498.auxDef_8567 S) : aux_sym_6570.auxDef_11807 := fun D C => by
  classical
  obtain ⟨S, rfl⟩ : ∃ S : aux_sym_10109, S.C D = C := ⟨⟨Function.update (fun D => (c D).some) D C⟩, by simp⟩
  obtain ⟨N, aux_sym_3759, a⟩ := h S D D
  exact ⟨N, aux_sym_3759, fun p hp nd V _ lt => (a p hp nd ⟨V, lt⟩).2.1⟩
theorem aux_lem_11733 (aux_sym_1524 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_1033 : F.auxDef_6035) (aux_sym_9575 : F.AuxNs4347) (S : aux_sym_10109) : AuxNs3532.auxDef_9461 S := fun D c 𝔱 T o m b is => by
  have le : D.aux_decl_364 c ≤ 𝔱 := sInf_le b.1.2
  have cm : D.aux_sym_3590 c := ⟨b.1.1, Submodule.span_eq_bot.2 (by
    rintro _ ⟨a, ha, a', hb, rfl⟩; exact (b.2.1 a).1 (le ha) a' (le hb))⟩
  obtain ⟨a, e, h, -⟩ := is.aux_sym_7313
  obtain ⟨s, h⟩ := h (o.sec c)
  have t : AuxNs6498.aux_sym_79 (D := D) (D' := D) 1 c = c := by rw [AuxNs6498.aux_sym_79, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
  rw [(o.sc c b.1.1).1, t] at h
  by_cases z : ∀ i, T.ev (o.sec c) (m.z i) = 0
  · exact ⟨_, (o.sc c b.1.1).1, fun i => z i ▸ zero_mem _⟩
  obtain ⟨i, n⟩ := not_forall.1 z
  refine ⟨(Units.mk0 _ n)⁻¹ • o.sec c, ((o.im.2 _ _).2 ⟨_, rfl⟩).symm.trans (o.sc c b.1.1).1, fun l => ?_⟩
  have := m.aux_sym_7014 l (Units.mk0 _ n)⁻¹ (o.sec c)
  simp only [pow_one, Units.val_inv_eq_inv_val, Units.val_mk0] at this
  rw [this, inv_mul_eq_div, h l, h i, mul_div_mul_left _ _ (left_ne_zero_of_mul (h i ▸ n)), ← Finset.prod_div_distrib]
  exact prod_mem fun j _ => aux_sym_6671.aux_sym_2902.AuxStruct26.aux_lem_6553 aux_sym_1524 aux_sym_1033 aux_sym_9575 _ three_pos dvd_rfl cm _ _

end aux_sym_6671.aux_sym_3000.aux_sym_9214
